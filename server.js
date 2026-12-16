const express = require('express');
const fs = require('fs');
const path = require('path');

const app = express();
app.use(express.json());

const PORT = process.env.PORT || 3080;
const STATE_FILE = path.join(__dirname, 'bot_state.json');

const SCAN_INTERVAL_MS = 6000;
const FETCH_TIMEOUT_MS = 9000;
const MAX_UNIVERSE_COINS = 200;
const MAX_PRICE_USD = 1.0;
const NOTIONAL_USD = 1000;
const MAX_OPEN_TRADES = 1; // لا يفتح صفقة أخرى حتى تُغلق الصفقة الحالية
const BATCH_SIZE = 25;

const BINANCE_BASES = [
    'https://data-api.binance.vision',
    'https://api.binance.com'
];

const EXCLUDED_SUFFIXES = ['UPUSDT', 'DOWNUSDT', 'BULLUSDT', 'BEARUSDT'];
const EXCLUDED_STABLES = new Set([
    'USDCUSDT', 'FDUSDUSDT', 'USD1USDT', 'BFUSDUSDT', 'USDPUSDT',
    'TUSDUSDT', 'DAIUSDT', 'EURUSDT', 'AEURUSDT', 'BUSDUSDT', 'PYUSDUSDT'
]);

const SEED_SYMBOLS = [
    'PEPEUSDT', 'SHIBUSDT', 'FLOKIUSDT', 'BONKUSDT', 'WIFUSDT',
    'SUIUSDT', 'SEIUSDT', 'APTUSDT', 'ARBUSDT', 'OPUSDT',
    'SANDUSDT', 'MANAUSDT', 'GALAUSDT', 'CHZUSDT', 'ENJUSDT',
    'VETUSDT', 'ALGOUSDT', 'XLMUSDT', 'HBARUSDT', 'JASMYUSDT',
    'DOGEUSDT', 'ADAUSDT', 'TRXUSDT', 'POLUSDT', 'CRVUSDT'
];

let activeBaseUrl = BINANCE_BASES[0];
let universeSymbols = [...SEED_SYMBOLS];
let tickerMapCache = {};
let isScanning = false;

let botConfig = {
    minBreakPct: -1.0,
    entryAboveOpenPct: 1.5,
    takeProfitUsd: 30,
    beTriggerPct: 1.5,
    lockFloorPct: 0.6,
    stopLossPct: -2.0
};

function getEffectiveConfig() {
    const takeProfitUsd = Number.isFinite(botConfig.takeProfitUsd) && botConfig.takeProfitUsd > 0
        ? botConfig.takeProfitUsd
        : 30;
    return {
        minBreakPct: Number.isFinite(botConfig.minBreakPct) && botConfig.minBreakPct < 0 ? botConfig.minBreakPct : -1.0,
        entryAboveOpenPct: Number.isFinite(botConfig.entryAboveOpenPct) && botConfig.entryAboveOpenPct > 0 ? botConfig.entryAboveOpenPct : 1.5,
        takeProfitUsd,
        takeProfitPct: (takeProfitUsd / NOTIONAL_USD) * 100,
        beTriggerPct: Number.isFinite(botConfig.beTriggerPct) && botConfig.beTriggerPct > 0 ? botConfig.beTriggerPct : 1.5,
        lockFloorPct: Number.isFinite(botConfig.lockFloorPct) && botConfig.lockFloorPct >= 0 ? botConfig.lockFloorPct : 0.6,
        stopLossPct: Number.isFinite(botConfig.stopLossPct) && botConfig.stopLossPct < 0 ? botConfig.stopLossPct : -2.0
    };
}

function getUtcDayKey() {
    return new Date().toISOString().slice(0, 10);
}

function getUtcDayStartMs() {
    const now = new Date();
    return Date.UTC(now.getUTCFullYear(), now.getUTCMonth(), now.getUTCDate(), 0, 0, 0, 0);
}

function createFreshDayState(dayKey = getUtcDayKey()) {
    return {
        dayKey,
        activeSymbol: null,
        tradeSequence: [],
        tradesLog: [],
        coins: {},
        rows: [],
        summary: {
            activeSymbol: null,
            enteredCount: 0,
            closedCount: 0,
            tpCount: 0,
            lockedProfitCount: 0,
            slCount: 0,
            lockedOrProfitClosedUsd: 0,
            totalNowUsd: 0,
            lastUpdatedAt: null
        }
    };
}

function loadStateFromDisk() {
    const today = getUtcDayKey();
    try {
        if (fs.existsSync(STATE_FILE)) {
            const raw = fs.readFileSync(STATE_FILE, 'utf8');
            const parsed = JSON.parse(raw);
            if (parsed && parsed.dayKey === today && parsed.coins && typeof parsed.coins === 'object') {
                return {
                    ...createFreshDayState(today),
                    ...parsed,
                    dayKey: today
                };
            }
        }
    } catch (e) {}
    const fresh = createFreshDayState(today);
    persistStateToDisk(fresh);
    return fresh;
}

function persistStateToDisk(stateObj) {
    try {
        fs.writeFileSync(STATE_FILE, JSON.stringify(stateObj, null, 2), 'utf8');
    } catch (e) {}
}

let dayState = loadStateFromDisk();

function ensureToday() {
    const today = getUtcDayKey();
    if (dayState.dayKey !== today) {
        dayState = createFreshDayState(today);
        persistStateToDisk(dayState);
    }
}

function createDefaultCoinState() {
    return {
        breakCount: 0,
        currentlyBelowOpen: false,
        firstBreakPct: null,
        qualifiedFirstBreak: false,
        disqualifiedByRebreak: false,
        entered: false,
        tradeNumber: null,
        entryPrice: null,
        entryTimeLabel: null,
        exitPrice: null,
        exitTimeLabel: null,
        profitProtected: false,
        closedReason: null, // 'TP_30' | 'LOCKED_PROFIT' | 'SL' | null
        closedPnlUsd: null,
        closedPnlPct: null,
        highestPriceSinceEntry: null,
        lockedMaxProfitUsd: 0,
        lockedMaxProfitPct: 0
    };
}

function isStableLikeCoin(sym, lastPrice, openPrice, highPrice, lowPrice) {
    if (EXCLUDED_STABLES.has(sym)) return true;
    const nearOneDollar = lastPrice >= 0.97 && lastPrice <= 1.03;
    const dayRangePct = openPrice > 0
        ? ((Math.max(highPrice, lastPrice) - Math.min(lowPrice, lastPrice)) / openPrice) * 100
        : 0;
    return nearOneDollar && dayRangePct < 0.5;
}

function calcExecutedVolumes(k) {
    const totalVol = Number(k[5]) || 0;
    const takerBuyVol = Number(k[9]);
    if (Number.isFinite(takerBuyVol) && takerBuyVol >= 0 && totalVol > 0) {
        const buyVol = Math.min(totalVol, takerBuyVol);
        const sellVol = Math.max(0, totalVol - buyVol);
        const buyPct = Math.round((buyVol / totalVol) * 100);
        const sellPct = 100 - buyPct;
        return { totalVol, buyVol, sellVol, buyPct, sellPct };
    }
    return { totalVol, buyVol: totalVol * 0.5, sellVol: totalVol * 0.5, buyPct: 50, sellPct: 50 };
}

async function fetchWithTimeout(url) {
    const ctrl = new AbortController();
    const timer = setTimeout(() => ctrl.abort(), FETCH_TIMEOUT_MS);
    try {
        return await fetch(url, { signal: ctrl.signal, cache: 'no-store' });
    } finally {
        clearTimeout(timer);
    }
}

async function fetchBinancePath(pathUrl) {
    const orderedBases = [activeBaseUrl, ...BINANCE_BASES.filter(b => b !== activeBaseUrl)];
    for (const base of orderedBases) {
        try {
            const res = await fetchWithTimeout(`${base}${pathUrl}`);
            if (res && res.ok) {
                activeBaseUrl = base;
                return await res.json();
            }
        } catch (e) {}
    }
    return null;
}

async function refreshTickersCache() {
    const tickers = await fetchBinancePath('/api/v3/ticker/24hr');
    if (!Array.isArray(tickers) || !tickers.length) {
        return universeSymbols;
    }

    const nextMap = {};
    tickers.forEach(t => {
        if (t && t.symbol) nextMap[t.symbol] = t;
    });
    tickerMapCache = nextMap;

    const filtered = tickers
        .filter(t => {
            const sym = String(t.symbol || '');
            if (!sym.endsWith('USDT')) return false;
            if (EXCLUDED_SUFFIXES.some(suf => sym.endsWith(suf))) return false;
            const lastPrice = parseFloat(t.lastPrice);
            const openPrice = parseFloat(t.openPrice);
            const highPrice = parseFloat(t.highPrice);
            const lowPrice = parseFloat(t.lowPrice);
            if (!Number.isFinite(lastPrice) || lastPrice <= 0 || lastPrice > MAX_PRICE_USD) return false;
            if (isStableLikeCoin(sym, lastPrice, openPrice, highPrice, lowPrice)) return false;
            return true;
        })
        .sort((a, b) => (parseFloat(b.quoteVolume) || 0) - (parseFloat(a.quoteVolume) || 0))
        .slice(0, MAX_UNIVERSE_COINS)
        .map(t => t.symbol);

    if (filtered.length > 0) {
        universeSymbols = filtered;
    }
    return universeSymbols;
}

function simulateDayAcrossAllCoins(coinSnapshots) {
    ensureToday();
    const cfg = getEffectiveConfig();
    const dayStartMs = getUtcDayStartMs();

    const perCoin = new Map();

    for (const snap of coinSnapshots) {
        const st = createDefaultCoinState();
        const hours = Array.isArray(snap.hourlyCandles)
            ? snap.hourlyCandles.filter(k => Number(k[0]) >= dayStartMs)
            : [];

        const candles = [];
        for (let i = 0; i < hours.length; i++) {
            const k = hours[i];
            candles.push({
                ts: Number(k[0]),
                high: parseFloat(k[2]),
                low: parseFloat(k[3]),
                close: parseFloat(k[4]),
                label: new Date(Number(k[0])).toISOString().slice(11, 16) + ' UTC'
            });
        }

        candles.push({
            ts: Date.now(),
            high: Math.max(snap.dayHighPrice, snap.currPrice),
            low: Math.min(snap.dayLowPrice, snap.currPrice),
            close: snap.currPrice,
            label: new Date().toISOString().slice(11, 16) + ' UTC'
        });

        for (const c of candles) {
            if (!Number.isFinite(snap.dayOpenPrice) || snap.dayOpenPrice <= 0) continue;
            const lPct = ((c.low - snap.dayOpenPrice) / snap.dayOpenPrice) * 100;
            const cPct = ((c.close - snap.dayOpenPrice) / snap.dayOpenPrice) * 100;

            if (!st.entered) {
                if (c.low < snap.dayOpenPrice || c.close < snap.dayOpenPrice) {
                    const dipPct = Math.min(lPct, cPct);
                    if (!st.currentlyBelowOpen) {
                        st.currentlyBelowOpen = true;
                        st.breakCount += 1;
                        if (st.breakCount === 1) {
                            st.firstBreakPct = Number(dipPct.toFixed(2));
                        } else if (st.breakCount >= 2) {
                            st.disqualifiedByRebreak = true;
                        }
                    } else if (st.breakCount === 1 && dipPct < (st.firstBreakPct ?? 0)) {
                        st.firstBreakPct = Number(dipPct.toFixed(2));
                    }
                }

                st.qualifiedFirstBreak =
                    st.breakCount === 1 &&
                    !st.disqualifiedByRebreak &&
                    st.firstBreakPct !== null &&
                    st.firstBreakPct <= cfg.minBreakPct;

                if (st.currentlyBelowOpen && (c.close >= snap.dayOpenPrice || c.high >= snap.dayOpenPrice)) {
                    st.currentlyBelowOpen = false;
                }
            }
        }

        perCoin.set(snap.sym, { snap, st, candles });
    }

    let activeSymbol = null;
    let tradeCounter = 0;
    const tradeSequence = [];
    const tradeEntriesMap = new Map();

    const advancePositionOnCandle = (sym, c) => {
        const entryObj = perCoin.get(sym);
        if (!entryObj) return;
        const { st } = entryObj;
        if (!st.entered || st.closedReason) return;

        st.highestPriceSinceEntry = Math.max(st.highestPriceSinceEntry || st.entryPrice, c.high);

        const maxGainSoFarPct = ((st.highestPriceSinceEntry - st.entryPrice) / st.entryPrice) * 100;
        if (maxGainSoFarPct >= cfg.beTriggerPct) {
            st.profitProtected = true;
        }

        const tpPrice = st.entryPrice * (1 + cfg.takeProfitPct / 100);
        const activeFloorPct = st.profitProtected ? cfg.lockFloorPct : cfg.stopLossPct;
        const activeStopPrice = st.entryPrice * (1 + activeFloorPct / 100);

        const logItem = tradeEntriesMap.get(st.tradeNumber);

        if (c.high >= tpPrice) {
            st.closedReason = 'TP_30';
            st.closedPnlUsd = Number(cfg.takeProfitUsd.toFixed(2));
            st.closedPnlPct = Number(cfg.takeProfitPct.toFixed(2));
            st.exitPrice = Number(tpPrice.toFixed(8));
            st.exitTimeLabel = c.label;
            st.highestPriceSinceEntry = Math.max(st.highestPriceSinceEntry, tpPrice);
            if (logItem) {
                logItem.status = 'CLOSED';
                logItem.closedReason = 'TP_30';
                logItem.exitPrice = st.exitPrice;
                logItem.exitTimeLabel = st.exitTimeLabel;
                logItem.pnlUsd = st.closedPnlUsd;
                logItem.pnlPct = st.closedPnlPct;
            }
            if (activeSymbol === sym) activeSymbol = null;
        } else if (c.low <= activeStopPrice) {
            st.closedReason = st.profitProtected ? 'LOCKED_PROFIT' : 'SL';
            st.closedPnlPct = Number(activeFloorPct.toFixed(2));
            st.closedPnlUsd = Number(((activeFloorPct / 100) * NOTIONAL_USD).toFixed(2));
            st.exitPrice = Number(activeStopPrice.toFixed(8));
            st.exitTimeLabel = c.label;
            if (logItem) {
                logItem.status = 'CLOSED';
                logItem.closedReason = st.closedReason;
                logItem.exitPrice = st.exitPrice;
                logItem.exitTimeLabel = st.exitTimeLabel;
                logItem.pnlUsd = st.closedPnlUsd;
                logItem.pnlPct = st.closedPnlPct;
            }
            if (activeSymbol === sym) activeSymbol = null;
        }
    };

    const allTimestamps = Array.from(
        new Set(
            Array.from(perCoin.values()).flatMap(v => v.candles.map(c => c.ts))
        )
    ).sort((a, b) => a - b);

    for (const ts of allTimestamps) {
        if (activeSymbol) {
            const activeObj = perCoin.get(activeSymbol);
            const c = activeObj?.candles.find(item => item.ts === ts);
            if (c) {
                advancePositionOnCandle(activeSymbol, c);
            }
        }

        if (!activeSymbol) {
            const candidates = [];
            for (const [sym, obj] of perCoin.entries()) {
                const { snap, st, candles } = obj;
                if (st.entered || st.closedReason || !st.qualifiedFirstBreak) continue;
                const c = candles.find(item => item.ts === ts);
                if (!c) continue;
                const hPct = ((c.high - snap.dayOpenPrice) / snap.dayOpenPrice) * 100;
                const quoteVol = parseFloat(tickerMapCache[sym]?.quoteVolume) || 0;
                if (hPct >= cfg.entryAboveOpenPct) {
                    candidates.push({ sym, c, quoteVol });
                }
            }

            candidates.sort((a, b) => b.quoteVol - a.quoteVol);
            if (candidates.length > 0 && MAX_OPEN_TRADES >= 1) {
                const chosen = candidates[0];
                const { snap, st } = perCoin.get(chosen.sym);
                tradeCounter += 1;
                const entryPx = snap.dayOpenPrice * (1 + cfg.entryAboveOpenPct / 100);
                st.entered = true;
                st.tradeNumber = tradeCounter;
                st.entryPrice = entryPx;
                st.entryTimeLabel = chosen.c.label;
                st.highestPriceSinceEntry = Math.max(entryPx, chosen.c.high);
                activeSymbol = chosen.sym;

                const entryRecord = {
                    tradeNumber: tradeCounter,
                    sym: chosen.sym,
                    label: chosen.sym.replace(/USDT$/, ''),
                    notionalUsd: NOTIONAL_USD,
                    entryPrice: Number(entryPx.toFixed(8)),
                    entryTimeLabel: st.entryTimeLabel,
                    exitPrice: null,
                    exitTimeLabel: null,
                    status: 'OPEN',
                    closedReason: null,
                    profitProtected: false,
                    pnlUsd: 0,
                    pnlPct: 0
                };
                tradeEntriesMap.set(tradeCounter, entryRecord);
                tradeSequence.push({
                    tradeNumber: tradeCounter,
                    sym: chosen.sym,
                    entryPrice: st.entryPrice,
                    entryTimeLabel: st.entryTimeLabel
                });

                advancePositionOnCandle(chosen.sym, chosen.c);
            }
        }
    }

    const rows = [];
    let enteredCount = 0;
    let closedCount = 0;
    let tpCount = 0;
    let lockedProfitCount = 0;
    let slCount = 0;
    let lockedOrProfitClosedUsd = 0;
    let totalNowUsd = 0;

    for (const [sym, obj] of perCoin.entries()) {
        const { snap, st } = obj;

        if (st.entered && st.entryPrice > 0) {
            const peakCalc = st.closedReason === 'TP_30'
                ? Math.max(st.highestPriceSinceEntry || st.entryPrice, st.entryPrice * (1 + cfg.takeProfitPct / 100))
                : Math.max(st.highestPriceSinceEntry || st.entryPrice, snap.currPrice);
            const rawPeakPct = Math.max(0, ((peakCalc - st.entryPrice) / st.entryPrice) * 100);
            const cappedPeakPct = st.closedReason === 'TP_30'
                ? Math.min(rawPeakPct, cfg.takeProfitPct)
                : rawPeakPct;
            st.lockedMaxProfitPct = Number(cappedPeakPct.toFixed(2));
            st.lockedMaxProfitUsd = Number(((cappedPeakPct / 100) * NOTIONAL_USD).toFixed(2));
        }

        let nowPct = 0;
        let nowUsd = 0;
        if (st.entered && st.entryPrice > 0) {
            if (st.closedReason) {
                nowPct = st.closedPnlPct;
                nowUsd = st.closedPnlUsd;
            } else {
                nowPct = ((snap.currPrice - st.entryPrice) / st.entryPrice) * 100;
                nowUsd = Number(((nowPct / 100) * NOTIONAL_USD).toFixed(2));
            }
        }

        if (st.entered) {
            enteredCount += 1;
            totalNowUsd += nowUsd;

            const logItem = tradeEntriesMap.get(st.tradeNumber);
            if (st.closedReason) {
                closedCount += 1;
                if (st.closedReason === 'TP_30') {
                    tpCount += 1;
                    lockedOrProfitClosedUsd += Number(st.closedPnlUsd || 0);
                } else if (st.closedReason === 'LOCKED_PROFIT') {
                    lockedProfitCount += 1;
                    lockedOrProfitClosedUsd += Number(st.closedPnlUsd || 0);
                } else if (st.closedReason === 'SL') {
                    slCount += 1;
                }
            } else {
                if (st.profitProtected) {
                    lockedOrProfitClosedUsd += Number(((cfg.lockFloorPct / 100) * NOTIONAL_USD).toFixed(2));
                }
                if (logItem) {
                    logItem.status = 'OPEN';
                    logItem.profitProtected = st.profitProtected;
                    logItem.pnlUsd = Number(nowUsd.toFixed(2));
                    logItem.pnlPct = Number(nowPct.toFixed(2));
                }
            }
        }

        const highPctFromOpen = snap.dayOpenPrice > 0
            ? ((Math.max(snap.dayHighPrice, snap.currPrice) - snap.dayOpenPrice) / snap.dayOpenPrice) * 100
            : 0;
        const currPctFromOpen = snap.dayOpenPrice > 0
            ? ((snap.currPrice - snap.dayOpenPrice) / snap.dayOpenPrice) * 100
            : 0;

        dayState.coins[sym] = st;

        rows.push({
            sym,
            label: sym.replace(/USDT$/, ''),
            openPrice: snap.dayOpenPrice,
            highPrice: Math.max(snap.dayHighPrice, snap.currPrice),
            lowPrice: Math.min(snap.dayLowPrice, snap.currPrice),
            currPrice: snap.currPrice,
            highPctFromOpen: Number(highPctFromOpen.toFixed(2)),
            currPctFromOpen: Number(currPctFromOpen.toFixed(2)),
            vols: snap.vols,
            state: st,
            nowUsd: Number(nowUsd.toFixed(2)),
            nowPct: Number(nowPct.toFixed(2)),
            cfg
        });
    }

    rows.sort((a, b) => {
        const rank = (x) => {
            if (x.state.entered && !x.state.closedReason) return 5;
            if (x.state.closedReason === 'TP_30') return 4;
            if (x.state.closedReason === 'LOCKED_PROFIT') return 3;
            if (x.state.entered) return 2;
            if (x.state.qualifiedFirstBreak) return 1;
            return 0;
        };
        const diff = rank(b) - rank(a);
        if (diff !== 0) return diff;
        return Number(b.state.lockedMaxProfitUsd || 0) - Number(a.state.lockedMaxProfitUsd || 0);
    });

    const tradesLog = Array.from(tradeEntriesMap.values()).sort((a, b) => a.tradeNumber - b.tradeNumber);

    dayState.activeSymbol = activeSymbol;
    dayState.tradeSequence = tradeSequence;
    dayState.tradesLog = tradesLog;
    dayState.rows = rows;
    dayState.summary = {
        activeSymbol,
        enteredCount,
        closedCount,
        tpCount,
        lockedProfitCount,
        slCount,
        lockedOrProfitClosedUsd: Number(lockedOrProfitClosedUsd.toFixed(2)),
        totalNowUsd: Number(totalNowUsd.toFixed(2)),
        lastUpdatedAt: new Date().toISOString()
    };

    persistStateToDisk(dayState);
    return dayState;
}

async function fetchCoinSnapshot(sym, requireSmallCap = true) {
    const dArr = await fetchBinancePath(`/api/v3/klines?symbol=${sym}&interval=1d&limit=1`);
    if (Array.isArray(dArr) && dArr.length > 0) {
        const k = dArr[0];
        const dayOpenPrice = parseFloat(k[1]);
        const dayHighPrice = parseFloat(k[2]);
        const dayLowPrice = parseFloat(k[3]);
        const currPrice = parseFloat(k[4]);
        if (!Number.isFinite(dayOpenPrice) || !Number.isFinite(currPrice) || dayOpenPrice <= 0 || currPrice <= 0) {
            return null;
        }
        if (requireSmallCap && currPrice > MAX_PRICE_USD) return null;

        const vols = calcExecutedVolumes(k);
        const hArr = await fetchBinancePath(`/api/v3/klines?symbol=${sym}&interval=1h&limit=25`);
        return {
            sym,
            dayOpenPrice,
            dayHighPrice,
            dayLowPrice,
            currPrice,
            vols,
            hourlyCandles: Array.isArray(hArr) ? hArr : []
        };
    }

    const t = tickerMapCache[sym];
    if (!t) return null;
    const dayOpenPrice = parseFloat(t.openPrice);
    const dayHighPrice = parseFloat(t.highPrice);
    const dayLowPrice = parseFloat(t.lowPrice);
    const currPrice = parseFloat(t.lastPrice);
    if (!Number.isFinite(dayOpenPrice) || !Number.isFinite(currPrice) || dayOpenPrice <= 0 || currPrice <= 0) {
        return null;
    }
    if (requireSmallCap && currPrice > MAX_PRICE_USD) return null;

    const totalVol = parseFloat(t.volume) || 0;
    const buyPct = currPrice >= dayOpenPrice ? 55 : 45;
    return {
        sym,
        dayOpenPrice,
        dayHighPrice,
        dayLowPrice: Number.isFinite(dayLowPrice) ? dayLowPrice : currPrice,
        currPrice,
        vols: {
            totalVol,
            buyVol: totalVol * (buyPct / 100),
            sellVol: totalVol * ((100 - buyPct) / 100),
            buyPct,
            sellPct: 100 - buyPct
        },
        hourlyCandles: []
    };
}

async function runServerScan() {
    if (isScanning) return;
    isScanning = true;
    try {
        const syms = await refreshTickersCache();
        const snapshots = [];
        for (let i = 0; i < syms.length; i += BATCH_SIZE) {
            const batch = syms.slice(i, i + BATCH_SIZE);
            const res = await Promise.all(batch.map(s => fetchCoinSnapshot(s, true).catch(() => null)));
            res.forEach(item => {
                if (item) snapshots.push(item);
            });
        }
        simulateDayAcrossAllCoins(snapshots);
    } finally {
        isScanning = false;
    }
}

app.get('/api/status', async (req, res) => {
    ensureToday();
    if (!dayState.rows.length) {
        await runServerScan();
    }
    res.json({
        ok: true,
        notionalUsd: NOTIONAL_USD,
        maxOpenTrades: MAX_OPEN_TRADES,
        maxUniverseCoins: MAX_UNIVERSE_COINS,
        config: getEffectiveConfig(),
        dayKey: dayState.dayKey,
        activeSymbol: dayState.activeSymbol,
        tradeSequence: dayState.tradeSequence,
        tradesLog: dayState.tradesLog,
        summary: dayState.summary,
        rows: dayState.rows
    });
});

app.get('/api/coin/:symbol', async (req, res) => {
    ensureToday();
    const raw = String(req.params.symbol || '').toUpperCase().replace(/[^A-Z0-9]/g, '') || 'PEPE';
    const sym = raw.endsWith('USDT') ? raw : `${raw}USDT`;

    let existing = dayState.rows.find(r => r.sym === sym);
    if (!existing) {
        const snap = await fetchCoinSnapshot(sym, false);
        if (snap) {
            const baseSnaps = dayState.rows.map(r => ({
                sym: r.sym,
                dayOpenPrice: r.openPrice,
                dayHighPrice: r.highPrice,
                dayLowPrice: r.lowPrice,
                currPrice: r.currPrice,
                vols: r.vols,
                hourlyCandles: []
            }));
            baseSnaps.push(snap);
            simulateDayAcrossAllCoins(baseSnaps);
            existing = dayState.rows.find(r => r.sym === sym);
        }
    }

    if (!existing) {
        return res.status(404).json({ ok: false, error: `تعذر العثور على بيانات ${sym}` });
    }
    return res.json({ ok: true, coin: existing });
});

app.post('/api/config', async (req, res) => {
    const { minBreakPct, entryAboveOpenPct, takeProfitUsd, beTriggerPct, lockFloorPct, stopLossPct } = req.body || {};
    if (minBreakPct !== undefined) botConfig.minBreakPct = Number(minBreakPct);
    if (entryAboveOpenPct !== undefined) botConfig.entryAboveOpenPct = Number(entryAboveOpenPct);
    if (takeProfitUsd !== undefined) botConfig.takeProfitUsd = Number(takeProfitUsd);
    if (beTriggerPct !== undefined) botConfig.beTriggerPct = Number(beTriggerPct);
    if (lockFloorPct !== undefined) botConfig.lockFloorPct = Number(lockFloorPct);
    if (stopLossPct !== undefined) botConfig.stopLossPct = Number(stopLossPct);

    await runServerScan();
    res.json({ ok: true, config: getEffectiveConfig(), summary: dayState.summary, tradesLog: dayState.tradesLog });
});

app.post('/api/scan', async (req, res) => {
    await runServerScan();
    res.json({ ok: true, summary: dayState.summary, tradesLog: dayState.tradesLog, rows: dayState.rows });
});

app.post('/api/reset', async (req, res) => {
    dayState = createFreshDayState(getUtcDayKey());
    persistStateToDisk(dayState);
    await runServerScan();
    res.json({ ok: true, summary: dayState.summary, tradesLog: dayState.tradesLog });
});

app.get('/', (req, res) => {
    res.type('html').send(`<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>سيرفر البوت (200 عملة) • سجل الصفقات والربح ($1,000)</title>
    <script src="https://cdn.tailwindcss.com"></script>
    <link href="https://fonts.googleapis.com/css2?family=Tajawal:wght@400;700;900&display=swap" rel="stylesheet">
    <style>body { font-family: 'Tajawal', sans-serif; background: #0b0e11; color: #eaecef; }</style>
</head>
<body class="min-h-screen p-3 sm:p-6">
    <div class="max-w-5xl mx-auto bg-[#181a20] border border-[#2b313a] rounded-2xl p-4 sm:p-6 shadow-xl">
        <div class="flex items-start justify-between gap-2 mb-4">
            <div>
                <h1 class="text-base sm:text-lg font-black text-white">🖥️ سيرفر البوت (200 عملة) • متابعة الدخول والخروج والربح</h1>
                <p id="server-meta" class="text-[11px] text-gray-400 mt-0.5">صفقة واحدة نشطة فقط ($1,000) ولا يفتح صفقة أخرى حتى تُغلق الأولى</p>
            </div>
            <div class="flex gap-2">
                <button onclick="forceScan()" class="bg-yellow-500 hover:bg-yellow-400 text-gray-950 font-black px-3 py-1.5 rounded-xl text-xs cursor-pointer">تحديث الآن</button>
                <button onclick="resetDay()" class="bg-[#0b0e11] hover:bg-[#232730] text-rose-400 border border-rose-500/30 font-bold px-3 py-1.5 rounded-xl text-xs cursor-pointer">تصفير اليوم</button>
            </div>
        </div>

        <div id="active-slot-banner" class="bg-[#0b0e11] border border-sky-500/30 rounded-xl p-3 mb-4 text-xs font-bold text-sky-300">
            حالة الخانة النشطة: جاري التحميل من السيرفر...
        </div>

        <div class="grid grid-cols-2 sm:grid-cols-4 gap-2 text-center mb-5">
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl p-2.5">
                <div class="text-[10px] text-gray-400">إجمالي صفقات اليوم</div>
                <div id="m-entered" class="text-sm font-mono font-black text-white mt-1">0</div>
            </div>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl p-2.5">
                <div class="text-[10px] text-gray-400">أغلقت على هدف +$30</div>
                <div id="m-tp" class="text-sm font-mono font-black text-emerald-400 mt-1">0</div>
            </div>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl p-2.5">
                <div class="text-[10px] text-gray-400">مؤمّنة / مغلقة بربح</div>
                <div id="m-locked" class="text-sm font-mono font-black text-sky-400 mt-1">$0.00</div>
            </div>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl p-2.5">
                <div class="text-[10px] text-gray-400">صافي المحفظة الآن</div>
                <div id="m-now" class="text-sm font-mono font-black text-yellow-400 mt-1">$0.00</div>
            </div>
        </div>

        <!-- سجل الصفقات: متى دخل وخرج وكم ربح -->
        <div class="mb-6">
            <h2 class="text-sm font-black text-yellow-400 mb-2">📜 سجل الصفقات المنفذة اليوم (دخول • خروج • ربح/خسارة)</h2>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl overflow-hidden">
                <div class="overflow-x-auto max-h-[280px] overflow-y-auto">
                    <table class="w-full text-[11px] text-right border-collapse">
                        <thead class="bg-[#181a20] text-gray-300 sticky top-0 border-b border-[#2b313a]">
                            <tr>
                                <th class="py-2 px-2">الصفقة</th>
                                <th class="py-2 px-2">العملة</th>
                                <th class="py-2 px-2">الدخول</th>
                                <th class="py-2 px-2">الخروج</th>
                                <th class="py-2 px-2">الحالة / السبب</th>
                                <th class="py-2 px-2">الربح / الخسارة</th>
                            </tr>
                        </thead>
                        <tbody id="trades-log-body" class="divide-y divide-[#2b313a]/60 font-mono">
                            <tr><td colspan="6" class="py-4 text-center text-gray-500">لا توجد صفقات منفذة اليوم حتى الآن.</td></tr>
                        </tbody>
                    </table>
                </div>
            </div>
        </div>

        <!-- رادار العملات -->
        <div>
            <h2 class="text-sm font-black text-white mb-2">📡 رادار 200 عملة (≤ $1)</h2>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl overflow-hidden">
                <div class="overflow-x-auto max-h-[460px] overflow-y-auto">
                    <table class="w-full text-[11px] text-right border-collapse">
                        <thead class="bg-[#181a20] text-gray-300 sticky top-0 border-b border-[#2b313a]">
                            <tr>
                                <th class="py-2.5 px-2">العملة</th>
                                <th class="py-2.5 px-2">الكسر الأول</th>
                                <th class="py-2.5 px-2">الحركة</th>
                                <th class="py-2.5 px-2">حالة البوت</th>
                                <th class="py-2.5 px-2">المثبت / الهدف</th>
                                <th class="py-2.5 px-2">النتيجة الآن</th>
                            </tr>
                        </thead>
                        <tbody id="tbl-body" class="divide-y divide-[#2b313a]/60 font-mono"></tbody>
                    </table>
                </div>
            </div>
        </div>
    </div>

    <script>
        const fmtUsd = (v) => {
            const n = Number(v) || 0;
            return (n >= 0 ? '+' : '-') + '$' + Math.abs(n).toFixed(2);
        };
        const fmtPct = (p) => {
            const n = Number(p);
            if (!Number.isFinite(n)) return '--';
            return (n >= 0 ? '+' : '') + n.toFixed(2) + '%';
        };
        const fmtPrice = (p) => {
            const n = Number(p);
            if (!Number.isFinite(n)) return '--';
            if (n >= 1) return '$' + n.toFixed(4);
            if (n >= 0.01) return '$' + n.toFixed(5);
            return '$' + n.toFixed(8);
        };

        function renderTradesLog(tradesLog) {
            const tbody = document.getElementById('trades-log-body');
            if (!Array.isArray(tradesLog) || !tradesLog.length) {
                tbody.innerHTML = '<tr><td colspan="6" class="py-4 text-center text-gray-500">لا توجد صفقات منفذة اليوم حتى الآن.</td></tr>';
                return;
            }

            tbody.innerHTML = tradesLog.map(t => {
                const entryInfo = '<div>' + fmtPrice(t.entryPrice) + '</div><div class="text-[10px] text-gray-400">' + (t.entryTimeLabel || '--') + '</div>';
                const exitInfo = t.status === 'CLOSED'
                    ? '<div>' + fmtPrice(t.exitPrice) + '</div><div class="text-[10px] text-gray-400">' + (t.exitTimeLabel || '--') + '</div>'
                    : '<span class="text-amber-400">لم تُغلق بعد</span>';

                let reasonBadge = '<span class="bg-amber-500/15 text-amber-300 border border-amber-500/40 px-1.5 py-0.5 rounded font-bold">⚡ مفتوحة الآن</span>';
                if (t.closedReason === 'TP_30') {
                    reasonBadge = '<span class="bg-emerald-500/15 text-emerald-300 border border-emerald-500/40 px-1.5 py-0.5 rounded font-bold">🏆 أغلقت على الهدف</span>';
                } else if (t.closedReason === 'LOCKED_PROFIT') {
                    reasonBadge = '<span class="bg-sky-500/15 text-sky-300 border border-sky-500/40 px-1.5 py-0.5 rounded font-bold">🛡️ أغلقت بربح مؤمّن</span>';
                } else if (t.closedReason === 'SL') {
                    reasonBadge = '<span class="bg-rose-500/15 text-rose-300 border border-rose-500/40 px-1.5 py-0.5 rounded font-bold">🛑 أغلقت وقف خسارة</span>';
                }

                const pnlColor = Number(t.pnlUsd || 0) >= 0 ? 'text-emerald-400' : 'text-rose-400';

                return '<tr class="hover:bg-[#181a20]/60">' +
                    '<td class="py-2 px-2 font-bold text-white">#' + t.tradeNumber + '</td>' +
                    '<td class="py-2 px-2 font-bold text-yellow-300">' + t.label + '</td>' +
                    '<td class="py-2 px-2 whitespace-nowrap">' + entryInfo + '</td>' +
                    '<td class="py-2 px-2 whitespace-nowrap">' + exitInfo + '</td>' +
                    '<td class="py-2 px-2 whitespace-nowrap">' + reasonBadge + '</td>' +
                    '<td class="py-2 px-2 whitespace-nowrap font-bold ' + pnlColor + '">' + fmtUsd(t.pnlUsd || 0) + ' <span class="text-[10px] text-gray-400">(' + fmtPct(t.pnlPct || 0) + ')</span></td>' +
                '</tr>';
            }).join('');
        }

        async function loadStatus() {
            const r = await fetch('/api/status');
            const data = await r.json();
            if (!data.ok) return;

            const s = data.summary || {};
            document.getElementById('active-slot-banner').innerText = s.activeSymbol
                ? '🔒 الخانة مشغولة حالياً بالعملة: ' + s.activeSymbol + ' (لن تُفتح صفقة ثانية حتى تُغلق)'
                : '🟢 الخانة متاحة لفتح صفقة جديدة ($1,000) عند تحقق الشرط';

            document.getElementById('m-entered').innerText = String(s.enteredCount || 0);
            document.getElementById('m-tp').innerText = String(s.tpCount || 0);
            document.getElementById('m-locked').innerText = fmtUsd(s.lockedOrProfitClosedUsd || 0);
            document.getElementById('m-now').innerText = fmtUsd(s.totalNowUsd || 0);

            renderTradesLog(data.tradesLog || []);

            const tbody = document.getElementById('tbl-body');
            const rows = data.rows || [];
            tbody.innerHTML = rows.map(row => {
                const st = row.state || {};
                const brk = st.firstBreakPct !== null
                    ? '<div class="' + (st.qualifiedFirstBreak ? 'text-rose-400 font-bold' : 'text-amber-300') + '">' + fmtPct(st.firstBreakPct) + '</div><div class="text-[10px] text-gray-400">كسور: ' + st.breakCount + '</div>'
                    : '<span class="text-gray-500">لم يكسر</span>';

                let badge = '<span class="text-gray-500">بانتظار الكسر الأول</span>';
                if (st.closedReason === 'TP_30') {
                    badge = '<span class="bg-emerald-500/15 text-emerald-300 border border-emerald-500/40 px-1.5 py-0.5 rounded font-bold">🏆 صفقة #' + st.tradeNumber + ' أغلقت +$' + row.cfg.takeProfitUsd + '</span>';
                } else if (st.closedReason === 'LOCKED_PROFIT') {
                    badge = '<span class="bg-sky-500/15 text-sky-300 border border-sky-500/40 px-1.5 py-0.5 rounded font-bold">🛡️ صفقة #' + st.tradeNumber + ' بربح مؤمّن</span>';
                } else if (st.closedReason === 'SL') {
                    badge = '<span class="bg-rose-500/15 text-rose-300 border border-rose-500/40 px-1.5 py-0.5 rounded font-bold">🛑 صفقة #' + st.tradeNumber + ' وقف خسارة</span>';
                } else if (st.entered) {
                    badge = '<span class="bg-amber-500/15 text-amber-300 border border-amber-500/40 px-1.5 py-0.5 rounded font-bold">⚡ صفقة #' + st.tradeNumber + ' نشطة @ ' + fmtPrice(st.entryPrice) + '</span>';
                } else if (st.disqualifiedByRebreak) {
                    badge = '<span class="bg-gray-700/40 text-gray-400 px-1.5 py-0.5 rounded">⛔ كسر متكرر</span>';
                } else if (st.qualifiedFirstBreak) {
                    badge = '<span class="bg-sky-500/15 text-sky-300 border border-sky-500/40 px-1.5 py-0.5 rounded font-bold">🎯 مؤهلة</span>';
                }

                return '<tr class="hover:bg-[#181a20]/60">' +
                    '<td class="py-2 px-2"><div class="font-bold text-white">' + row.label + '</div><div class="text-[10px] text-gray-400">' + fmtPrice(row.currPrice) + '</div></td>' +
                    '<td class="py-2 px-2 whitespace-nowrap">' + brk + '</td>' +
                    '<td class="py-2 px-2 whitespace-nowrap"><div class="text-emerald-400">أعلى: ' + fmtPct(row.highPctFromOpen) + '</div><div class="text-[10px] text-gray-400">الآن: ' + fmtPct(row.currPctFromOpen) + '</div></td>' +
                    '<td class="py-2 px-2 whitespace-nowrap">' + badge + '</td>' +
                    '<td class="py-2 px-2 whitespace-nowrap text-emerald-400 font-bold">' + fmtUsd(st.lockedMaxProfitUsd || 0) + '</td>' +
                    '<td class="py-2 px-2 whitespace-nowrap font-bold ' + (row.nowUsd >= 0 ? 'text-emerald-400' : 'text-rose-400') + '">' + fmtUsd(row.nowUsd || 0) + '</td>' +
                '</tr>';
            }).join('');
        }

        async function forceScan() {
            await fetch('/api/scan', { method: 'POST' });
            await loadStatus();
        }

        async function resetDay() {
            await fetch('/api/reset', { method: 'POST' });
            await loadStatus();
        }

        loadStatus();
        setInterval(loadStatus, 6000);
    </script>
</body>
</html>`);
});

app.listen(PORT, () => {
    console.log(`Bot server running on http://localhost:${PORT}`);
    runServerScan();
    setInterval(runServerScan, SCAN_INTERVAL_MS);
});
