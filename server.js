const express = require('express');
const fs = require('fs');
const path = require('path');

const app = express();
app.use(express.json());

const PORT = process.env.PORT || 3080;
const STATE_FILE = path.join(__dirname, 'bot_state.json');

const SCAN_INTERVAL_MS = 10000;
const FETCH_TIMEOUT_MS = 12000;
const MAX_UNIVERSE_COINS = 200;
const CANDIDATE_POOL_LIMIT = 400;
const MAX_PRICE_USD = 1.0;
const NOTIONAL_USD = 1000;
const MAX_OPEN_TRADES = 1;
const BATCH_SIZE = 25;

// معاملات واقعية للمحاكاة (بالنقاط المئوية bps: 100 bps = 1%)
const ENTRY_FEE_BPS = 10;      // 0.10% رسوم دخول
const EXIT_FEE_BPS = 10;       // 0.10% رسوم خروج
const ENTRY_SLIPPAGE_BPS = 15; // 0.15% انزلاق سعري عند الشراء
const EXIT_SLIPPAGE_BPS = 15;  // 0.15% انزلاق سعري عند البيع

const OKX_BASE = 'https://www.okx.com';

const EXCLUDED_SUFFIXES = ['UPUSDT', 'DOWNUSDT', 'BULLUSDT', 'BEARUSDT', '3LUSDT', '3SUSDT', '5LUSDT', '5SUSDT'];
const EXCLUDED_STABLES = new Set([
    'USDCUSDT', 'FDUSDUSDT', 'USD1USDT', 'BFUSDUSDT', 'USDPUSDT',
    'TUSDUSDT', 'DAIUSDT', 'EURUSDT', 'AEURUSDT', 'BUSDUSDT', 'PYUSDUSDT', 'USDEUSDT'
]);

let universeSymbols = [];
let tickerMapCache = {};
let isScanning = false;
let lastDiagnostics = {
    exchange: 'OKX Spot',
    activeBaseUrl: OKX_BASE,
    tickerFetchOk: false,
    tickerHttpStatus: null,
    universeCount: 0,
    snapshotsCount: 0,
    lastError: null
};

let botConfig = {
    minBreakPct: -1.0,
    entryAboveOpenPct: 1.5,
    takeProfitUsd: 30,
    beTriggerPct: 1.2,
    lockFloorPct: 0.6,
    noLossFloorPct: 0.0
};

function getEffectiveConfig() {
    const takeProfitUsd = Number.isFinite(botConfig.takeProfitUsd) && botConfig.takeProfitUsd >= 30
        ? botConfig.takeProfitUsd
        : 30;
    return {
        minBreakPct: Number.isFinite(botConfig.minBreakPct) && botConfig.minBreakPct < 0 ? botConfig.minBreakPct : -1.0,
        entryAboveOpenPct: Number.isFinite(botConfig.entryAboveOpenPct) && botConfig.entryAboveOpenPct > 0 ? botConfig.entryAboveOpenPct : 1.5,
        takeProfitUsd,
        takeProfitPct: (takeProfitUsd / NOTIONAL_USD) * 100,
        beTriggerPct: Number.isFinite(botConfig.beTriggerPct) && botConfig.beTriggerPct > 0 ? botConfig.beTriggerPct : 1.2,
        lockFloorPct: Number.isFinite(botConfig.lockFloorPct) && botConfig.lockFloorPct >= 0 ? botConfig.lockFloorPct : 0.6,
        noLossFloorPct: 0.0
    };
}

function calcRealisticFillEntry(rawEntryPrice) {
    const slipMult = 1 + (ENTRY_SLIPPAGE_BPS / 10000);
    const feeMult = 1 + (ENTRY_FEE_BPS / 10000);
    return rawEntryPrice * slipMult * feeMult;
}

function calcRealisticNetPnlUsd(effectiveEntryPrice, rawExitPrice) {
    if (!Number.isFinite(effectiveEntryPrice) || effectiveEntryPrice <= 0) return 0;
    const exitSlipMult = Math.max(0, 1 - (EXIT_SLIPPAGE_BPS / 10000));
    const exitFeeMult = Math.max(0, 1 - (EXIT_FEE_BPS / 10000));
    const effectiveExitPrice = rawExitPrice * exitSlipMult * exitFeeMult;
    const netPct = ((effectiveExitPrice - effectiveEntryPrice) / effectiveEntryPrice) * 100;
    return (netPct / 100) * NOTIONAL_USD;
}

function getUtcDayKey() {
    return new Date().toISOString().slice(0, 10);
}

function getUtcDayStartMs() {
    const now = new Date();
    return Date.UTC(now.getUTCFullYear(), now.getUTCMonth(), now.getUTCDate(), 0, 0, 0, 0);
}

function makeTradeKey(sym, entryTimeLabel) {
    return `${String(sym || '').toUpperCase()}_${String(entryTimeLabel || 'NOW')}`;
}

function createFreshDayState(dayKey = getUtcDayKey()) {
    return {
        dayKey,
        activeSymbol: null,
        lockedActivePosition: null,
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
                    dayKey: today,
                    lockedActivePosition: parsed.lockedActivePosition || null,
                    tradesLog: Array.isArray(parsed.tradesLog) ? parsed.tradesLog : [],
                    tradeSequence: Array.isArray(parsed.tradeSequence) ? parsed.tradeSequence : []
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
        tradeKey: null,
        entryPrice: null,
        entryTimeLabel: null,
        exitPrice: null,
        exitTimeLabel: null,
        profitProtected: false,
        closedReason: null,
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

async function fetchWithTimeout(url) {
    const ctrl = new AbortController();
    const timer = setTimeout(() => ctrl.abort(), FETCH_TIMEOUT_MS);
    try {
        return await fetch(url, {
            signal: ctrl.signal,
            cache: 'no-store',
            headers: {
                'User-Agent': 'Mozilla/5.0',
                'Accept': 'application/json'
            }
        });
    } finally {
        clearTimeout(timer);
    }
}

async function fetchOkxJson(pathUrl) {
    try {
        const res = await fetchWithTimeout(`${OKX_BASE}${pathUrl}`);
        lastDiagnostics.tickerHttpStatus = res ? res.status : null;
        if (!res || !res.ok) {
            lastDiagnostics.lastError = `HTTP ${res ? res.status : 'error'} from OKX`;
            return null;
        }
        const json = await res.json();
        if (json && String(json.code) === '0' && Array.isArray(json.data)) {
            lastDiagnostics.lastError = null;
            return json.data;
        }
        lastDiagnostics.lastError = json?.msg || 'OKX API returned error code';
        return null;
    } catch (e) {
        lastDiagnostics.lastError = `OKX fetch error: ${e.message || 'unknown'}`;
        return null;
    }
}

async function discoverLiveUniverse200() {
    const list = await fetchOkxJson('/api/v5/market/tickers?instType=SPOT');
    if (!Array.isArray(list) || !list.length) {
        lastDiagnostics.tickerFetchOk = false;
        universeSymbols = [];
        lastDiagnostics.universeCount = 0;
        return [];
    }

    lastDiagnostics.tickerFetchOk = true;
    const nextMap = {};
    list.forEach(t => {
        if (!t || !t.instId || !t.instId.endsWith('-USDT')) return;
        const sym = t.instId.replace('-', '');
        nextMap[sym] = t;
    });
    tickerMapCache = nextMap;

    const discovered = Object.entries(nextMap)
        .filter(([sym, t]) => {
            if (EXCLUDED_SUFFIXES.some(suf => sym.endsWith(suf))) return false;
            const lastPrice = parseFloat(t.last);
            const openPrice = parseFloat(t.open24h);
            const highPrice = parseFloat(t.high24h);
            const lowPrice = parseFloat(t.low24h);
            if (!Number.isFinite(lastPrice) || lastPrice <= 0 || lastPrice > MAX_PRICE_USD) return false;
            if (isStableLikeCoin(sym, lastPrice, openPrice, highPrice, lowPrice)) return false;
            return true;
        })
        .sort((a, b) => (parseFloat(b[1].volCcy24h) || 0) - (parseFloat(a[1].volCcy24h) || 0))
        .slice(0, CANDIDATE_POOL_LIMIT)
        .slice(0, MAX_UNIVERSE_COINS)
        .map(([sym]) => sym);

    universeSymbols = discovered;
    lastDiagnostics.universeCount = discovered.length;
    return discovered;
}

function mergePermanentTradesLog(currentTradesLog, persistedTradesLog) {
    const mapByKey = new Map();

    for (const item of (Array.isArray(persistedTradesLog) ? persistedTradesLog : [])) {
        if (!item || !item.sym) continue;
        const key = item.tradeKey || makeTradeKey(item.sym, item.entryTimeLabel);
        const cleanUsd = Math.max(0, Number(item.pnlUsd) || 0);
        const isTp = item.closedReason === 'TP_30' || cleanUsd >= 30;
        mapByKey.set(key, {
            ...item,
            tradeKey: key,
            status: isTp ? 'CLOSED' : (item.status || 'OPEN'),
            closedReason: isTp ? 'TP_30' : (item.closedReason || null),
            pnlUsd: isTp ? Math.max(30, cleanUsd) : cleanUsd
        });
    }

    for (const item of (Array.isArray(currentTradesLog) ? currentTradesLog : [])) {
        if (!item || !item.sym) continue;
        const key = item.tradeKey || makeTradeKey(item.sym, item.entryTimeLabel);
        const incomingUsd = Math.max(0, Number(item.pnlUsd) || 0);
        const prev = mapByKey.get(key);

        if (prev && prev.status === 'CLOSED') {
            const bestUsd = Math.max(prev.pnlUsd || 0, incomingUsd);
            const isTp = prev.closedReason === 'TP_30' || item.closedReason === 'TP_30' || bestUsd >= 30;
            mapByKey.set(key, {
                ...prev,
                status: 'CLOSED',
                closedReason: isTp ? 'TP_30' : (prev.closedReason || item.closedReason || 'LOCKED_PROFIT'),
                exitPrice: item.exitPrice || prev.exitPrice,
                exitTimeLabel: item.exitTimeLabel || prev.exitTimeLabel,
                pnlUsd: isTp ? Math.max(30, bestUsd) : bestUsd,
                pnlPct: Math.max(prev.pnlPct || 0, Number(item.pnlPct) || 0)
            });
        } else if (prev) {
            const mergedUsd = Math.max(prev.pnlUsd || 0, incomingUsd);
            const reachedTp = item.status === 'CLOSED' || item.closedReason === 'TP_30' || mergedUsd >= 30;
            mapByKey.set(key, {
                ...prev,
                ...item,
                tradeKey: key,
                status: reachedTp ? 'CLOSED' : (item.status || 'OPEN'),
                closedReason: item.closedReason === 'TP_30' || mergedUsd >= 30
                    ? 'TP_30'
                    : (item.closedReason || prev.closedReason || null),
                pnlUsd: item.closedReason === 'TP_30' || mergedUsd >= 30
                    ? Math.max(30, mergedUsd)
                    : mergedUsd,
                pnlPct: Math.max(prev.pnlPct || 0, Number(item.pnlPct) || 0)
            });
        } else {
            const reachedTp = item.status === 'CLOSED' || item.closedReason === 'TP_30' || incomingUsd >= 30;
            mapByKey.set(key, {
                ...item,
                tradeKey: key,
                status: reachedTp ? 'CLOSED' : (item.status || 'OPEN'),
                closedReason: item.closedReason === 'TP_30' || incomingUsd >= 30
                    ? 'TP_30'
                    : (item.closedReason || null),
                pnlUsd: item.closedReason === 'TP_30' || incomingUsd >= 30
                    ? Math.max(30, incomingUsd)
                    : incomingUsd
            });
        }
    }

    return Array.from(mapByKey.values())
        .sort((a, b) => (a.tradeNumber || 0) - (b.tradeNumber || 0))
        .map((item, idx) => ({ ...item, tradeNumber: idx + 1 }));
}

function simulateDayAcrossAllCoins(coinSnapshots) {
    ensureToday();
    const cfg = getEffectiveConfig();
    const dayStartMs = getUtcDayStartMs();
    const persistedTrades = Array.isArray(dayState.tradesLog) ? dayState.tradesLog : [];
    const savedLockedPos = dayState.lockedActivePosition && !dayState.lockedActivePosition.closedReason
        ? { ...dayState.lockedActivePosition }
        : null;

    const perCoin = new Map();

    for (const snap of coinSnapshots) {
        const st = createDefaultCoinState();
        const sortedHours = Array.isArray(snap.hourlyCandles)
            ? [...snap.hourlyCandles]
                .map(k => ({
                    ts: Number(k[0]),
                    high: parseFloat(k[2]),
                    low: parseFloat(k[3]),
                    close: parseFloat(k[4])
                }))
                .filter(c => Number.isFinite(c.ts) && c.ts >= dayStartMs)
                .sort((a, b) => a.ts - b.ts)
            : [];

        const candles = sortedHours.map(c => ({
            ts: c.ts,
            high: c.high,
            low: c.low,
            close: c.close,
            label: new Date(c.ts).toISOString().slice(11, 16) + ' UTC'
        }));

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
    let lockedActivePosition = null;
    const maxPrevTradeNum = persistedTrades.reduce((m, t) => Math.max(m, Number(t.tradeNumber) || 0), 0);
    let tradeCounter = maxPrevTradeNum;
    const tradeSequence = [];
    const tradeEntriesMap = new Map();

    for (const prev of persistedTrades) {
        if (!prev || !prev.sym) continue;
        const tKey = prev.tradeKey || makeTradeKey(prev.sym, prev.entryTimeLabel);
        if (prev.status === 'CLOSED') {
            tradeEntriesMap.set(tKey, { ...prev, tradeKey: tKey });
            const obj = perCoin.get(prev.sym);
            if (obj) {
                obj.st.entered = true;
                obj.st.tradeNumber = prev.tradeNumber;
                obj.st.tradeKey = tKey;
                obj.st.entryPrice = Number(prev.entryPrice) || obj.snap.currPrice;
                obj.st.entryTimeLabel = prev.entryTimeLabel;
                obj.st.exitPrice = Number(prev.exitPrice) || obj.snap.currPrice;
                obj.st.exitTimeLabel = prev.exitTimeLabel;
                obj.st.closedReason = prev.closedReason || 'LOCKED_PROFIT';
                obj.st.closedPnlUsd = Math.max(0, Number(prev.pnlUsd) || 0);
                obj.st.closedPnlPct = Math.max(0, Number(prev.pnlPct) || 0);
                obj.st.profitProtected = Boolean(prev.profitProtected) || obj.st.closedPnlUsd > 0;
                obj.st.highestPriceSinceEntry = Math.max(
                    obj.st.entryPrice,
                    obj.st.exitPrice,
                    Number(prev.highestPriceSinceEntry) || 0
                );
                obj.st.lockedMaxProfitUsd = Math.max(obj.st.closedPnlUsd, Number(prev.lockedMaxProfitUsd) || 0);
                obj.st.lockedMaxProfitPct = Math.max(obj.st.closedPnlPct, Number(prev.lockedMaxProfitPct) || 0);
            }
        }
    }

    if (savedLockedPos && savedLockedPos.sym) {
        const lockedSym = savedLockedPos.sym;
        const lockedObj = perCoin.get(lockedSym);
        const livePriceNow = lockedObj?.snap?.currPrice ?? Number(savedLockedPos.entryPrice);
        const nowLabel = new Date().toISOString().slice(11, 16) + ' UTC';

        const st = lockedObj ? lockedObj.st : createDefaultCoinState();
        const tNum = Number(savedLockedPos.tradeNumber) || (tradeCounter + 1);
        if (tNum > tradeCounter) tradeCounter = tNum;
        const tKey = savedLockedPos.tradeKey || makeTradeKey(lockedSym, savedLockedPos.entryTimeLabel);

        const prevEntry = tradeEntriesMap.get(tKey);
        if (!prevEntry || prevEntry.status !== 'CLOSED') {
            st.entered = true;
            st.tradeNumber = tNum;
            st.tradeKey = tKey;
            st.entryPrice = Number(savedLockedPos.entryPrice);
            st.entryTimeLabel = savedLockedPos.entryTimeLabel || nowLabel;
            st.highestPriceSinceEntry = Math.max(
                Number(savedLockedPos.highestPriceSinceEntry) || st.entryPrice,
                livePriceNow
            );

            const peakNetUsd = calcRealisticNetPnlUsd(st.entryPrice, st.highestPriceSinceEntry);
            const currentNetUsd = calcRealisticNetPnlUsd(st.entryPrice, livePriceNow);
            const currentNetPct = (currentNetUsd / NOTIONAL_USD) * 100;

            st.profitProtected = Boolean(savedLockedPos.profitProtected) || (peakNetUsd / NOTIONAL_USD) * 100 >= cfg.beTriggerPct;

            const activeFloorPct = st.profitProtected
                ? Math.max(cfg.lockFloorPct, cfg.noLossFloorPct)
                : cfg.noLossFloorPct;
            const activeFloorUsd = (activeFloorPct / 100) * NOTIONAL_USD;

            const entryRecord = {
                tradeNumber: tNum,
                tradeKey: tKey,
                sym: lockedSym,
                label: lockedSym.replace(/USDT$/, ''),
                notionalUsd: NOTIONAL_USD,
                entryPrice: Number(st.entryPrice.toFixed(8)),
                entryTimeLabel: st.entryTimeLabel,
                exitPrice: null,
                exitTimeLabel: null,
                status: 'OPEN',
                closedReason: null,
                profitProtected: st.profitProtected,
                pnlUsd: 0,
                pnlPct: 0
            };

            const bestNetUsd = Math.max(peakNetUsd, currentNetUsd);
            if (bestNetUsd >= cfg.takeProfitUsd) {
                const achievedUsd = Math.max(cfg.takeProfitUsd, bestNetUsd);
                const achievedPct = (achievedUsd / NOTIONAL_USD) * 100;
                st.closedReason = 'TP_30';
                st.closedPnlUsd = Number(achievedUsd.toFixed(2));
                st.closedPnlPct = Number(achievedPct.toFixed(2));
                st.exitPrice = Number(livePriceNow.toFixed(8));
                st.exitTimeLabel = nowLabel;
                st.lockedMaxProfitUsd = Math.max(Number(st.lockedMaxProfitUsd) || 0, st.closedPnlUsd);
                st.lockedMaxProfitPct = Math.max(Number(st.lockedMaxProfitPct) || 0, st.closedPnlPct);

                entryRecord.status = 'CLOSED';
                entryRecord.closedReason = 'TP_30';
                entryRecord.exitPrice = st.exitPrice;
                entryRecord.exitTimeLabel = st.exitTimeLabel;
                entryRecord.pnlUsd = st.closedPnlUsd;
                entryRecord.pnlPct = st.closedPnlPct;

                activeSymbol = null;
                lockedActivePosition = null;
            } else if (st.profitProtected && currentNetUsd <= activeFloorUsd) {
                const protectedUsd = Math.max(0, Number(activeFloorUsd.toFixed(2)));
                st.closedReason = 'LOCKED_PROFIT';
                st.closedPnlPct = Number(activeFloorPct.toFixed(2));
                st.closedPnlUsd = protectedUsd;
                st.exitPrice = Number(livePriceNow.toFixed(8));
                st.exitTimeLabel = nowLabel;

                entryRecord.status = 'CLOSED';
                entryRecord.closedReason = 'LOCKED_PROFIT';
                entryRecord.exitPrice = st.exitPrice;
                entryRecord.exitTimeLabel = st.exitTimeLabel;
                entryRecord.pnlUsd = st.closedPnlUsd;
                entryRecord.pnlPct = st.closedPnlPct;

                activeSymbol = null;
                lockedActivePosition = null;
            } else {
                const nowUsd = Math.max(0, currentNetUsd, activeFloorUsd);
                const nowPct = Math.max(currentNetPct, activeFloorPct);
                entryRecord.pnlUsd = Number(nowUsd.toFixed(2));
                entryRecord.pnlPct = Number(nowPct.toFixed(2));

                activeSymbol = lockedSym;
                lockedActivePosition = {
                    tradeNumber: tNum,
                    tradeKey: tKey,
                    sym: lockedSym,
                    entryPrice: st.entryPrice,
                    entryTimeLabel: st.entryTimeLabel,
                    highestPriceSinceEntry: st.highestPriceSinceEntry,
                    profitProtected: st.profitProtected,
                    closedReason: null
                };
            }

            tradeEntriesMap.set(tKey, entryRecord);
            tradeSequence.push({
                tradeNumber: tNum,
                tradeKey: tKey,
                sym: lockedSym,
                entryPrice: st.entryPrice,
                entryTimeLabel: st.entryTimeLabel
            });
        }
    }

    if (!activeSymbol && !lockedActivePosition && MAX_OPEN_TRADES >= 1) {
        const allTimestamps = Array.from(
            new Set(
                Array.from(perCoin.values()).flatMap(v => v.candles.map(c => c.ts))
            )
        ).sort((a, b) => a - b);

        for (const ts of allTimestamps) {
            if (activeSymbol || lockedActivePosition) break;

            const candidates = [];
            for (const [sym, obj] of perCoin.entries()) {
                const { snap, st, candles } = obj;
                if (st.entered || st.closedReason || !st.qualifiedFirstBreak) continue;
                const c = candles.find(item => item.ts === ts);
                if (!c) continue;
                const hPct = ((c.high - snap.dayOpenPrice) / snap.dayOpenPrice) * 100;
                const turnover = parseFloat(tickerMapCache[sym]?.volCcy24h) || 0;
                if (hPct >= cfg.entryAboveOpenPct && turnover >= 250000) {
                    candidates.push({ sym, c, turnover });
                }
            }

            candidates.sort((a, b) => b.turnover - a.turnover);
            if (candidates.length > 0) {
                const chosen = candidates[0];
                const { snap, st } = perCoin.get(chosen.sym);
                tradeCounter += 1;
                const rawEntryPx = snap.dayOpenPrice * (1 + cfg.entryAboveOpenPct / 100);
                const entryPx = calcRealisticFillEntry(rawEntryPx);
                const tKey = makeTradeKey(chosen.sym, chosen.c.label);

                st.entered = true;
                st.tradeNumber = tradeCounter;
                st.tradeKey = tKey;
                st.entryPrice = entryPx;
                st.entryTimeLabel = chosen.c.label;
                st.highestPriceSinceEntry = Math.max(entryPx, chosen.c.high, snap.currPrice);

                const peakNetUsd = calcRealisticNetPnlUsd(st.entryPrice, st.highestPriceSinceEntry);
                const currentNetUsd = calcRealisticNetPnlUsd(st.entryPrice, snap.currPrice);
                const currentNetPct = (currentNetUsd / NOTIONAL_USD) * 100;

                st.profitProtected = (peakNetUsd / NOTIONAL_USD) * 100 >= cfg.beTriggerPct;

                const activeFloorPct = st.profitProtected
                    ? Math.max(cfg.lockFloorPct, cfg.noLossFloorPct)
                    : cfg.noLossFloorPct;
                const activeFloorUsd = (activeFloorPct / 100) * NOTIONAL_USD;

                const entryRecord = {
                    tradeNumber: tradeCounter,
                    tradeKey: tKey,
                    sym: chosen.sym,
                    label: chosen.sym.replace(/USDT$/, ''),
                    notionalUsd: NOTIONAL_USD,
                    entryPrice: Number(entryPx.toFixed(8)),
                    entryTimeLabel: st.entryTimeLabel,
                    exitPrice: null,
                    exitTimeLabel: null,
                    status: 'OPEN',
                    closedReason: null,
                    profitProtected: st.profitProtected,
                    pnlUsd: 0,
                    pnlPct: 0
                };

                const bestNetUsd = Math.max(peakNetUsd, currentNetUsd);
                if (bestNetUsd >= cfg.takeProfitUsd) {
                    const achievedUsd = Math.max(cfg.takeProfitUsd, bestNetUsd);
                    const achievedPct = (achievedUsd / NOTIONAL_USD) * 100;
                    st.closedReason = 'TP_30';
                    st.closedPnlUsd = Number(achievedUsd.toFixed(2));
                    st.closedPnlPct = Number(achievedPct.toFixed(2));
                    st.exitPrice = Number(snap.currPrice.toFixed(8));
                    st.exitTimeLabel = chosen.c.label;

                    entryRecord.status = 'CLOSED';
                    entryRecord.closedReason = 'TP_30';
                    entryRecord.exitPrice = st.exitPrice;
                    entryRecord.exitTimeLabel = st.exitTimeLabel;
                    entryRecord.pnlUsd = st.closedPnlUsd;
                    entryRecord.pnlPct = st.closedPnlPct;
                } else if (st.profitProtected && currentNetUsd <= activeFloorUsd) {
                    const protectedUsd = Math.max(0, Number(activeFloorUsd.toFixed(2)));
                    st.closedReason = 'LOCKED_PROFIT';
                    st.closedPnlPct = Number(activeFloorPct.toFixed(2));
                    st.closedPnlUsd = protectedUsd;
                    st.exitPrice = Number(snap.currPrice.toFixed(8));
                    st.exitTimeLabel = chosen.c.label;

                    entryRecord.status = 'CLOSED';
                    entryRecord.closedReason = 'LOCKED_PROFIT';
                    entryRecord.exitPrice = st.exitPrice;
                    entryRecord.exitTimeLabel = st.exitTimeLabel;
                    entryRecord.pnlUsd = st.closedPnlUsd;
                    entryRecord.pnlPct = st.closedPnlPct;
                } else {
                    const nowUsd = Math.max(0, currentNetUsd, activeFloorUsd);
                    const nowPct = Math.max(currentNetPct, activeFloorPct);
                    entryRecord.pnlUsd = Number(nowUsd.toFixed(2));
                    entryRecord.pnlPct = Number(nowPct.toFixed(2));

                    activeSymbol = chosen.sym;
                    lockedActivePosition = {
                        tradeNumber: tradeCounter,
                        tradeKey: tKey,
                        sym: chosen.sym,
                        entryPrice: st.entryPrice,
                        entryTimeLabel: st.entryTimeLabel,
                        highestPriceSinceEntry: st.highestPriceSinceEntry,
                        profitProtected: st.profitProtected,
                        closedReason: null
                    };
                }

                tradeEntriesMap.set(tKey, entryRecord);
                tradeSequence.push({
                    tradeNumber: tradeCounter,
                    tradeKey: tKey,
                    sym: chosen.sym,
                    entryPrice: st.entryPrice,
                    entryTimeLabel: st.entryTimeLabel
                });
            }
        }
    }

    const rows = [];
    for (const [sym, obj] of perCoin.entries()) {
        const { snap, st } = obj;

        if (st.entered && st.entryPrice > 0) {
            const peakCalc = Math.max(st.highestPriceSinceEntry || st.entryPrice, snap.currPrice);
            const rawPeakNetUsd = Math.max(0, calcRealisticNetPnlUsd(st.entryPrice, peakCalc));
            const rawPeakNetPct = (rawPeakNetUsd / NOTIONAL_USD) * 100;
            const prevPeakUsd = Number(st.lockedMaxProfitUsd) || 0;
            const prevPeakPct = Number(st.lockedMaxProfitPct) || 0;
            const nextPeakPct = Math.max(prevPeakPct, rawPeakNetPct);
            const nextPeakUsd = Math.max(prevPeakUsd, rawPeakNetUsd);

            st.lockedMaxProfitPct = Number(nextPeakPct.toFixed(2));
            st.lockedMaxProfitUsd = Number(nextPeakUsd.toFixed(2));

            if (!st.closedReason && nextPeakPct >= cfg.beTriggerPct) {
                st.profitProtected = true;
            }
        }

        let nowPct = 0;
        let nowUsd = 0;
        if (st.entered && st.entryPrice > 0) {
            if (st.closedReason) {
                nowPct = Math.max(0, Number(st.closedPnlPct) || 0);
                nowUsd = Math.max(0, Number(st.closedPnlUsd) || 0);
            } else {
                const rawNowNetUsd = calcRealisticNetPnlUsd(st.entryPrice, snap.currPrice);
                const rawNowNetPct = (rawNowNetUsd / NOTIONAL_USD) * 100;
                const floorPct = st.profitProtected
                    ? Math.max(cfg.lockFloorPct, cfg.noLossFloorPct)
                    : cfg.noLossFloorPct;
                nowPct = Math.max(rawNowNetPct, floorPct);
                nowUsd = Math.max(0, Number(((nowPct / 100) * NOTIONAL_USD).toFixed(2)));
            }
        }

        if (st.entered && st.tradeKey) {
            const logItem = tradeEntriesMap.get(st.tradeKey);
            if (!st.closedReason && logItem) {
                logItem.status = 'OPEN';
                logItem.profitProtected = st.profitProtected;
                logItem.pnlUsd = Math.max(Number(logItem.pnlUsd) || 0, Number(nowUsd.toFixed(2)));
                logItem.pnlPct = Math.max(Number(logItem.pnlPct) || 0, Number(nowPct.toFixed(2)));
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
            state: st,
            nowUsd: Number(nowUsd.toFixed(2)),
            nowPct: Number(nowPct.toFixed(2)),
            cfg
        });
    }

    const mergedTradesLog = mergePermanentTradesLog(
        Array.from(tradeEntriesMap.values()),
        persistedTrades
    );

    let enteredCount = mergedTradesLog.length;
    let closedCount = 0;
    let tpCount = 0;
    let lockedProfitCount = 0;
    let slCount = 0;
    let lockedOrProfitClosedUsd = 0;
    let totalNowUsd = 0;

    for (const item of mergedTradesLog) {
        const pnlUsd = Math.max(0, Number(item.pnlUsd || 0));
        totalNowUsd += pnlUsd;
        if (item.status === 'CLOSED') {
            closedCount += 1;
            if (item.closedReason === 'TP_30' || pnlUsd >= cfg.takeProfitUsd) {
                tpCount += 1;
                lockedOrProfitClosedUsd += pnlUsd;
            } else if (item.closedReason === 'LOCKED_PROFIT') {
                lockedProfitCount += 1;
                lockedOrProfitClosedUsd += pnlUsd;
            }
        } else if (item.profitProtected) {
            lockedOrProfitClosedUsd += Number(((Math.max(cfg.lockFloorPct, cfg.noLossFloorPct) / 100) * NOTIONAL_USD).toFixed(2));
        }
    }

    rows.sort((a, b) => {
        const rank = (x) => {
            if (x.sym === activeSymbol) return 6;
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

    dayState.activeSymbol = activeSymbol;
    dayState.lockedActivePosition = lockedActivePosition;
    dayState.tradeSequence = tradeSequence;
    dayState.tradesLog = mergedTradesLog;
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
    const t = tickerMapCache[sym];
    if (!t) return null;

    const currPrice = parseFloat(t.last);
    if (!Number.isFinite(currPrice) || currPrice <= 0) return null;
    if (requireSmallCap && currPrice > MAX_PRICE_USD) return null;

    const instId = sym.replace(/USDT$/, '-USDT');
    const dayStartMs = getUtcDayStartMs();
    const dList = await fetchOkxJson(`/api/v5/market/candles?instId=${instId}&bar=1D&limit=2`);
    const todayDKline = Array.isArray(dList)
        ? (dList.find(k => Number(k[0]) >= dayStartMs) || dList[0])
        : null;

    const dayOpenPrice = todayDKline ? parseFloat(todayDKline[1]) : parseFloat(t.open24h);
    const dayHighPrice = todayDKline ? parseFloat(todayDKline[2]) : parseFloat(t.high24h);
    const dayLowPrice = todayDKline ? parseFloat(todayDKline[3]) : parseFloat(t.low24h);

    if (!Number.isFinite(dayOpenPrice) || dayOpenPrice <= 0) return null;

    const hList = await fetchOkxJson(`/api/v5/market/candles?instId=${instId}&bar=1H&limit=25`);

    return {
        sym,
        dayOpenPrice,
        dayHighPrice: Number.isFinite(dayHighPrice) ? dayHighPrice : currPrice,
        dayLowPrice: Number.isFinite(dayLowPrice) ? dayLowPrice : currPrice,
        currPrice,
        hourlyCandles: Array.isArray(hList) ? hList : []
    };
}

async function runServerScan() {
    if (isScanning) return;
    isScanning = true;
    try {
        const syms = await discoverLiveUniverse200();
        const snapshots = [];
        for (let i = 0; i < syms.length; i += BATCH_SIZE) {
            const batch = syms.slice(i, i + BATCH_SIZE);
            const res = await Promise.all(batch.map(s => fetchCoinSnapshot(s, true).catch(() => null)));
            res.forEach(item => {
                if (item) snapshots.push(item);
            });
        }
        lastDiagnostics.snapshotsCount = snapshots.length;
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
        diagnostics: lastDiagnostics,
        config: getEffectiveConfig(),
        dayKey: dayState.dayKey,
        activeSymbol: dayState.activeSymbol,
        lockedActivePosition: dayState.lockedActivePosition,
        tradeSequence: dayState.tradeSequence,
        tradesLog: dayState.tradesLog,
        summary: dayState.summary,
        rows: dayState.rows
    });
});

app.post('/api/scan', async (req, res) => {
    await runServerScan();
    res.json({ ok: true, diagnostics: lastDiagnostics, summary: dayState.summary, tradesLog: dayState.tradesLog, rows: dayState.rows });
});

app.post('/api/reset', async (req, res) => {
    dayState = createFreshDayState(getUtcDayKey());
    persistStateToDisk(dayState);
    await runServerScan();
    res.json({ ok: true, diagnostics: lastDiagnostics, summary: dayState.summary, tradesLog: dayState.tradesLog });
});

app.get('/', (req, res) => {
    res.type('html').send(`<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>سيرفر البوت (200 عملة) • محاكاة واقعية بالرسوم والانزلاق</title>
    <script src="https://cdn.tailwindcss.com"></script>
    <link href="https://fonts.googleapis.com/css2?family=Tajawal:wght@400;700;900&display=swap" rel="stylesheet">
    <style>body { font-family: 'Tajawal', sans-serif; background: #0b0e11; color: #eaecef; }</style>
</head>
<body class="min-h-screen p-2.5 sm:p-6">
    <div class="max-w-5xl mx-auto bg-[#181a20] border border-[#2b313a] rounded-2xl p-3.5 sm:p-6 shadow-xl">
        <div class="flex items-start justify-between gap-2 mb-4">
            <div>
                <h1 class="text-sm sm:text-lg font-black text-white">🖥️ سيرفر البوت (200 عملة تلقائياً) • محاكاة أقرب للواقع</h1>
                <p id="server-meta" class="text-[11px] text-gray-400 mt-0.5">يحسب الرسوم (0.10% دخول/خروج) والانزلاق السعري (0.15%) ويقفل المتابعة حتى +$30 فأعلى أو تأمين الربح</p>
            </div>
            <div class="flex gap-1.5 shrink-0">
                <button onclick="forceScan()" class="bg-yellow-500 hover:bg-yellow-400 text-gray-950 font-black px-2.5 py-1.5 rounded-xl text-[11px] cursor-pointer">تحديث</button>
                <button onclick="resetDay()" class="bg-[#0b0e11] hover:bg-[#232730] text-rose-400 border border-rose-500/30 font-bold px-2.5 py-1.5 rounded-xl text-[11px] cursor-pointer">تصفير</button>
            </div>
        </div>

        <div id="active-slot-banner" class="bg-[#0b0e11] border border-sky-500/30 rounded-xl p-3 mb-4 text-xs font-bold text-sky-300">
            حالة الخانة النشطة: جاري التحميل...
        </div>

        <div class="grid grid-cols-2 sm:grid-cols-4 gap-2 text-center mb-5">
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl p-2.5">
                <div class="text-[10px] text-gray-400">إجمالي صفقات اليوم</div>
                <div id="m-entered" class="text-sm font-mono font-black text-white mt-1">0</div>
            </div>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl p-2.5">
                <div class="text-[10px] text-gray-400">أغلقت عند +$30 فأعلى</div>
                <div id="m-tp" class="text-sm font-mono font-black text-emerald-400 mt-1">0</div>
            </div>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl p-2.5">
                <div class="text-[10px] text-gray-400">الربح المؤمّن / المغلق</div>
                <div id="m-locked" class="text-sm font-mono font-black text-sky-400 mt-1">+$0.00</div>
            </div>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl p-2.5">
                <div class="text-[10px] text-gray-400">صافي المحفظة الآن</div>
                <div id="m-now" class="text-sm font-mono font-black text-yellow-400 mt-1">+$0.00</div>
            </div>
        </div>

        <div class="mb-6">
            <h2 class="text-xs sm:text-sm font-black text-yellow-400 mb-2">📜 سجل الصفقات المنفذة (بعد الرسوم والانزلاق السعري)</h2>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl overflow-hidden">
                <div class="overflow-x-auto max-h-[300px] overflow-y-auto">
                    <table class="w-full text-[10px] sm:text-[11px] text-right border-collapse">
                        <thead class="bg-[#181a20] text-gray-300 sticky top-0 border-b border-[#2b313a]">
                            <tr>
                                <th class="py-2 px-1.5 sm:px-2">#</th>
                                <th class="py-2 px-1.5 sm:px-2">العملة</th>
                                <th class="py-2 px-1.5 sm:px-2">الدخول</th>
                                <th class="py-2 px-1.5 sm:px-2">الخروج</th>
                                <th class="py-2 px-1.5 sm:px-2">السبب</th>
                                <th class="py-2 px-1.5 sm:px-2">النتيجة</th>
                            </tr>
                        </thead>
                        <tbody id="trades-log-body" class="divide-y divide-[#2b313a]/60 font-mono">
                            <tr><td colspan="6" class="py-4 text-center text-gray-500">لا توجد صفقات منفذة اليوم حتى الآن.</td></tr>
                        </tbody>
                    </table>
                </div>
            </div>
        </div>

        <div>
            <h2 class="text-xs sm:text-sm font-black text-white mb-2">📡 رادار 200 عملة المكتشفة تلقائياً (≤ $1)</h2>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl overflow-hidden">
                <div class="overflow-x-auto max-h-[460px] overflow-y-auto">
                    <table class="w-full text-[10px] sm:text-[11px] text-right border-collapse">
                        <thead class="bg-[#181a20] text-gray-300 sticky top-0 border-b border-[#2b313a]">
                            <tr>
                                <th class="py-2 px-1.5 sm:px-2">العملة</th>
                                <th class="py-2 px-1.5 sm:px-2">الكسر الأول</th>
                                <th class="py-2 px-1.5 sm:px-2">الحركة</th>
                                <th class="py-2 px-1.5 sm:px-2">حالة البوت</th>
                                <th class="py-2 px-1.5 sm:px-2">المثبت</th>
                                <th class="py-2 px-1.5 sm:px-2">الربح المحمي</th>
                            </tr>
                        </thead>
                        <tbody id="tbl-body" class="divide-y divide-[#2b313a]/60 font-mono"></tbody>
                    </table>
                </div>
            </div>
        </div>
    </div>

    <script>
        const LOCAL_LOG_KEY = 'bitsami_local_trades_log_v6';

        const getTodayUtcKey = () => new Date().toISOString().slice(0, 10);

        const makeLocalTradeKey = (t) => {
            if (t && t.tradeKey) return String(t.tradeKey);
            return String((t && t.sym) || 'SYM') + '_' + String((t && t.entryTimeLabel) || 'NOW');
        };

        function readLocalLogForToday(dayKey) {
            try {
                const raw = localStorage.getItem(LOCAL_LOG_KEY);
                if (!raw) return [];
                const parsed = JSON.parse(raw);
                if (parsed && parsed.dayKey === dayKey && Array.isArray(parsed.tradesLog)) {
                    return parsed.tradesLog;
                }
            } catch (e) {}
            return [];
        }

        function writeLocalLogForToday(dayKey, tradesLog) {
            try {
                localStorage.setItem(LOCAL_LOG_KEY, JSON.stringify({
                    dayKey,
                    tradesLog: Array.isArray(tradesLog) ? tradesLog : []
                }));
            } catch (e) {}
        }

        function mergeLocalAndServerLog(dayKey, serverLog) {
            const localLog = readLocalLogForToday(dayKey);
            const map = new Map();

            for (const item of localLog) {
                if (!item || !item.sym) continue;
                const key = makeLocalTradeKey(item);
                const cleanUsd = Math.max(0, Number(item.pnlUsd) || 0);
                const isTp = item.closedReason === 'TP_30' || cleanUsd >= 30;
                map.set(key, {
                    ...item,
                    tradeKey: key,
                    status: isTp ? 'CLOSED' : (item.status || 'OPEN'),
                    closedReason: isTp ? 'TP_30' : (item.closedReason || null),
                    pnlUsd: isTp ? Math.max(30, cleanUsd) : cleanUsd
                });
            }

            for (const item of (Array.isArray(serverLog) ? serverLog : [])) {
                if (!item || !item.sym) continue;
                const key = makeLocalTradeKey(item);
                const cleanUsd = Math.max(0, Number(item.pnlUsd) || 0);
                const prev = map.get(key);

                if (prev && prev.status === 'CLOSED') {
                    const bestUsd = Math.max(prev.pnlUsd || 0, cleanUsd);
                    const isTp = prev.closedReason === 'TP_30' || item.closedReason === 'TP_30' || bestUsd >= 30;
                    map.set(key, {
                        ...prev,
                        status: 'CLOSED',
                        closedReason: isTp ? 'TP_30' : (prev.closedReason || item.closedReason || 'LOCKED_PROFIT'),
                        exitPrice: item.exitPrice || prev.exitPrice,
                        exitTimeLabel: item.exitTimeLabel || prev.exitTimeLabel,
                        pnlUsd: isTp ? Math.max(30, bestUsd) : bestUsd
                    });
                } else if (prev) {
                    const mergedUsd = Math.max(prev.pnlUsd || 0, cleanUsd);
                    const reachedTp = item.status === 'CLOSED' || item.closedReason === 'TP_30' || mergedUsd >= 30;
                    map.set(key, {
                        ...prev,
                        ...item,
                        tradeKey: key,
                        status: reachedTp ? 'CLOSED' : (item.status || 'OPEN'),
                        closedReason: item.closedReason === 'TP_30' || mergedUsd >= 30
                            ? 'TP_30'
                            : (item.closedReason || prev.closedReason || null),
                        pnlUsd: item.closedReason === 'TP_30' || mergedUsd >= 30
                            ? Math.max(30, mergedUsd)
                            : mergedUsd
                    });
                } else {
                    const reachedTp = item.status === 'CLOSED' || item.closedReason === 'TP_30' || cleanUsd >= 30;
                    map.set(key, {
                        ...item,
                        tradeKey: key,
                        status: reachedTp ? 'CLOSED' : (item.status || 'OPEN'),
                        closedReason: item.closedReason === 'TP_30' || cleanUsd >= 30
                            ? 'TP_30'
                            : (item.closedReason || null),
                        pnlUsd: item.closedReason === 'TP_30' || cleanUsd >= 30
                            ? Math.max(30, cleanUsd)
                            : cleanUsd
                    });
                }
            }

            const merged = Array.from(map.values())
                .sort((a, b) => (a.tradeNumber || 0) - (b.tradeNumber || 0))
                .map((item, idx) => ({ ...item, tradeNumber: idx + 1 }));

            writeLocalLogForToday(dayKey, merged);
            return merged;
        }

        const fmtUsd = (v) => {
            const n = Math.max(0, Number(v) || 0);
            return '+$' + n.toFixed(2);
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
                const cleanPnlUsd = Math.max(0, Number(t.pnlUsd || 0));
                const isClosed = t.status === 'CLOSED' || t.closedReason === 'TP_30' || cleanPnlUsd >= 30;
                const entryInfo = '<div>' + fmtPrice(t.entryPrice) + '</div><div class="text-[9px] text-gray-400">' + (t.entryTimeLabel || '--') + '</div>';
                const exitInfo = isClosed
                    ? '<div>' + fmtPrice(t.exitPrice || t.entryPrice) + '</div><div class="text-[9px] text-gray-400">' + (t.exitTimeLabel || 'مغلقة') + '</div>'
                    : '<span class="text-amber-400">مقفلة للمتابعة</span>';

                let reasonBadge = '<span class="bg-amber-500/15 text-amber-300 border border-amber-500/40 px-1.5 py-0.5 rounded font-bold">🔒 متابعة مقفلة</span>';
                if (t.closedReason === 'TP_30' || cleanPnlUsd >= 30) {
                    reasonBadge = '<span class="bg-emerald-500/15 text-emerald-300 border border-emerald-500/40 px-1.5 py-0.5 rounded font-bold">🏆 هدف +$30 فأعلى</span>';
                } else if (t.closedReason === 'LOCKED_PROFIT' || isClosed) {
                    reasonBadge = '<span class="bg-sky-500/15 text-sky-300 border border-sky-500/40 px-1.5 py-0.5 rounded font-bold">🛡️ تأمين الربح</span>';
                }

                return '<tr class="hover:bg-[#181a20]/60">' +
                    '<td class="py-2 px-1.5 sm:px-2 font-bold text-white">#' + t.tradeNumber + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 font-bold text-yellow-300">' + t.label + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap">' + entryInfo + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap">' + exitInfo + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap">' + reasonBadge + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap font-bold text-emerald-400">' + fmtUsd(cleanPnlUsd) + '</td>' +
                '</tr>';
            }).join('');
        }

        async function loadStatus() {
            const todayKey = getTodayUtcKey();
            let data = null;
            try {
                const r = await fetch('/api/status');
                data = await r.json();
            } catch (e) {
                data = null;
            }

            const dayKey = (data && data.dayKey) ? data.dayKey : todayKey;
            const mergedLog = mergeLocalAndServerLog(dayKey, data ? data.tradesLog : []);

            const closedList = mergedLog.filter(t => t.status === 'CLOSED' || t.closedReason === 'TP_30' || Number(t.pnlUsd || 0) >= 30);
            const tpList = closedList.filter(t => t.closedReason === 'TP_30' || Number(t.pnlUsd || 0) >= 30);
            const lockedClosedSum = closedList.reduce((acc, t) => acc + Math.max(0, Number(t.pnlUsd) || 0), 0);
            const totalNowSum = mergedLog.reduce((acc, t) => acc + Math.max(0, Number(t.pnlUsd) || 0), 0);

            const s = (data && data.summary) ? data.summary : {};
            const d = (data && data.diagnostics) ? data.diagnostics : {};

            document.getElementById('active-slot-banner').innerText = s.activeSymbol
                ? '🔒 مقفل تماماً على العملة: ' + s.activeSymbol + ' — متابعة حتى صافي +$30 فأعلى أو تأمين الربح'
                : '🟢 لا توجد صفقة مقفلة حالياً — يراقب ' + (d.snapshotsCount || 0) + ' عملة مكتشفة (سيولة ≥ $250k)';

            document.getElementById('m-entered').innerText = String(Math.max(Number(s.enteredCount || 0), mergedLog.length));
            document.getElementById('m-tp').innerText = String(Math.max(Number(s.tpCount || 0), tpList.length));
            document.getElementById('m-locked').innerText = fmtUsd(Math.max(Number(s.lockedOrProfitClosedUsd || 0), lockedClosedSum));
            document.getElementById('m-now').innerText = fmtUsd(mergedLog.length ? totalNowSum : Math.max(0, Number(s.totalNowUsd || 0)));

            renderTradesLog(mergedLog);

            if (!data || !data.ok) return;

            const tbody = document.getElementById('tbl-body');
            const rows = data.rows || [];
            tbody.innerHTML = rows.map(row => {
                const st = row.state || {};
                const brk = st.firstBreakPct !== null
                    ? '<div class="' + (st.qualifiedFirstBreak ? 'text-rose-400 font-bold' : 'text-amber-300') + '">' + fmtPct(st.firstBreakPct) + '</div><div class="text-[9px] text-gray-400">كسور: ' + st.breakCount + '</div>'
                    : '<span class="text-gray-500">لم يكسر</span>';

                let badge = '<span class="text-gray-500">بانتظار الكسر</span>';
                if (st.closedReason === 'TP_30' || Number(row.nowUsd || 0) >= 30) {
                    badge = '<span class="bg-emerald-500/15 text-emerald-300 border border-emerald-500/40 px-1.5 py-0.5 rounded font-bold">🏆 #' + st.tradeNumber + ' +$' + Math.max(30, Number(row.nowUsd || 0)).toFixed(2) + '</span>';
                } else if (st.closedReason === 'LOCKED_PROFIT') {
                    badge = '<span class="bg-sky-500/15 text-sky-300 border border-sky-500/40 px-1.5 py-0.5 rounded font-bold">🛡️ #' + st.tradeNumber + ' مؤمّن</span>';
                } else if (st.entered) {
                    badge = '<span class="bg-amber-500/15 text-amber-300 border border-amber-500/40 px-1.5 py-0.5 rounded font-bold">🔒 #' + st.tradeNumber + ' مقفلة</span>';
                } else if (st.disqualifiedByRebreak) {
                    badge = '<span class="bg-gray-700/40 text-gray-400 px-1.5 py-0.5 rounded">⛔ مكرر</span>';
                } else if (st.qualifiedFirstBreak) {
                    badge = '<span class="bg-sky-500/15 text-sky-300 border border-sky-500/40 px-1.5 py-0.5 rounded font-bold">🎯 مؤهلة</span>';
                }

                const protectedNowUsd = Math.max(0, Number(row.nowUsd || 0));

                return '<tr class="hover:bg-[#181a20]/60">' +
                    '<td class="py-2 px-1.5 sm:px-2"><div class="font-bold text-white">' + row.label + '</div><div class="text-[9px] text-gray-400">' + fmtPrice(row.currPrice) + '</div></td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap">' + brk + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap"><div class="text-emerald-400">أعلى: ' + fmtPct(row.highPctFromOpen) + '</div><div class="text-[9px] text-gray-400">الآن: ' + fmtPct(row.currPctFromOpen) + '</div></td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap">' + badge + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap text-emerald-400 font-bold">' + fmtUsd(st.lockedMaxProfitUsd || 0) + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap font-bold text-emerald-400">' + fmtUsd(protectedNowUsd) + '</td>' +
                '</tr>';
            }).join('');
        }

        async function forceScan() {
            await fetch('/api/scan', { method: 'POST' });
            await loadStatus();
        }

        async function resetDay() {
            const todayKey = getTodayUtcKey();
            writeLocalLogForToday(todayKey, []);
            await fetch('/api/reset', { method: 'POST' });
            await loadStatus();
        }

        loadStatus();
        setInterval(loadStatus, 10000);
    </script>
</body>
</html>`);
});

app.listen(PORT, () => {
    console.log(`Bot server running on http://localhost:${PORT}`);
    runServerScan();
    setInterval(runServerScan, SCAN_INTERVAL_MS);
});
