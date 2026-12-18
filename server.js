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
const BATCH_SIZE = 20;

// معاملات واقعية للمحاكاة المباشرة (bps)
const ENTRY_FEE_BPS = 10;      // 0.10%
const EXIT_FEE_BPS = 10;       // 0.10%
const ENTRY_SLIPPAGE_BPS = 15; // 0.15%
const EXIT_SLIPPAGE_BPS = 15;  // 0.15%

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
    maxBreakDepthPct: 6.0,         // استبعاد إذا كسر قاع أمس بأكثر من 6%
    maxHoursBelowPrevLow: 3.0,     // استبعاد إذا استمر تحت قاع أمس 3 ساعات دون ارتداد
    minBuyDominanceRatio: 1.15,    // تفوق حجم الشراء على البيع بعد إغلاق 15m
    takeProfitUsd: 30,
    stopLossUsd: 10,
    ladderTiers: [
        { triggerUsd: 28, floorUsd: 20, reason: 'LADDER_28_TO_20' },
        { triggerUsd: 20, floorUsd: 15, reason: 'LADDER_20_TO_15' },
        { triggerUsd: 15, floorUsd: 10, reason: 'LADDER_15_TO_10' },
        { triggerUsd: 10, floorUsd: 2,  reason: 'LADDER_10_TO_2' }
    ]
};

function getEffectiveConfig() {
    return {
        maxBreakDepthPct: Number(botConfig.maxBreakDepthPct) || 6.0,
        maxHoursBelowPrevLow: Number(botConfig.maxHoursBelowPrevLow) || 3.0,
        minBuyDominanceRatio: Number(botConfig.minBuyDominanceRatio) || 1.15,
        takeProfitUsd: Math.max(30, Number(botConfig.takeProfitUsd) || 30),
        stopLossUsd: Math.max(1, Number(botConfig.stopLossUsd) || 10),
        ladderTiers: Array.isArray(botConfig.ladderTiers) ? botConfig.ladderTiers : []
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

function getNowUtcTimeLabel() {
    return new Date().toISOString().slice(11, 19) + ' UTC';
}

function makeTradeKey(sym, entryTimeLabel) {
    return `${String(sym || '').toUpperCase()}_${String(entryTimeLabel || 'LIVE')}`;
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
            manualCloseCount: 0,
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
        prevDayLowPrice: null,
        brokePrevDayLow: false,
        firstBreakAtMs: null,
        maxBreakDepthPct: 0,
        disqualifiedByDeepBreak: false,
        disqualifiedByLongStay: false,
        reclaimedOn15mClose: false,
        buyDominant: false,
        buySellRatio: 0,
        lastClosed15mTs: null,
        lastClosed15mClose: null,
        entered: false,
        tradeNumber: null,
        tradeKey: null,
        entryPrice: null,
        entryTimeLabel: null,
        openedAtMs: null,
        exitPrice: null,
        exitTimeLabel: null,
        closedReason: null,
        closedPnlUsd: null,
        closedPnlPct: null,
        highestPnlUsdSinceEntry: 0,
        ladderFloorUsd: null,
        ladderReason: null,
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

function computeLadderFloor(peakPnlUsd, prevFloorUsd, cfg) {
    let floorUsd = prevFloorUsd !== null && Number.isFinite(prevFloorUsd) ? prevFloorUsd : null;
    let ladderReason = null;

    // ترتيب الدرجات من الأعلى للأسفل
    const tiers = [
        { trigger: 28, floor: 20, reason: 'LADDER_28_TO_20' },
        { trigger: 20, floor: 15, reason: 'LADDER_20_TO_15' },
        { trigger: 15, floor: 10, reason: 'LADDER_15_TO_10' },
        { trigger: 10, floor: 2,  reason: 'LADDER_10_TO_2' }
    ];

    for (const t of tiers) {
        if (peakPnlUsd >= t.trigger) {
            if (floorUsd === null || t.floor > floorUsd) {
                floorUsd = t.floor;
                ladderReason = t.reason;
            }
            break;
        }
    }

    // إذا كان هناك أرضية مفعلة مسبقاً وحصل هبوط للأسفل لتفعيل درجة أدنى:
    // "إذا أغلقت تحت 20 يغلق 15 وإذا ارتدت من 15 يغلق 10 وإذا ارتدت من 10 يغلق عند 2 دولار"
    if (floorUsd !== null && !ladderReason) {
        if (floorUsd === 20) ladderReason = 'LADDER_28_TO_20';
        else if (floorUsd === 15) ladderReason = 'LADDER_20_TO_15';
        else if (floorUsd === 10) ladderReason = 'LADDER_15_TO_10';
        else if (floorUsd === 2)  ladderReason = 'LADDER_10_TO_2';
    }

    return { floorUsd, ladderReason };
}

function mergePermanentTradesLog(currentTradesLog, persistedTradesLog) {
    const mapByKey = new Map();

    for (const item of (Array.isArray(persistedTradesLog) ? persistedTradesLog : [])) {
        if (!item || !item.sym) continue;
        const key = item.tradeKey || makeTradeKey(item.sym, item.entryTimeLabel);
        const rawUsd = Number(item.pnlUsd) || 0;
        const isTp = item.closedReason === 'TP_30' || rawUsd >= 30;
        mapByKey.set(key, {
            ...item,
            tradeKey: key,
            status: item.status === 'CLOSED' || isTp ? 'CLOSED' : 'OPEN',
            closedReason: isTp ? 'TP_30' : (item.closedReason || null),
            pnlUsd: isTp ? Math.max(30, rawUsd) : rawUsd
        });
    }

    for (const item of (Array.isArray(currentTradesLog) ? currentTradesLog : [])) {
        if (!item || !item.sym) continue;
        const key = item.tradeKey || makeTradeKey(item.sym, item.entryTimeLabel);
        const incomingUsd = Number(item.pnlUsd) || 0;
        const prev = mapByKey.get(key);

        if (prev && prev.status === 'CLOSED') {
            const isFixedExit =
                prev.closedReason === 'MANUAL_CLOSE' || item.closedReason === 'MANUAL_CLOSE' ||
                prev.closedReason === 'STOP_LOSS_10' || item.closedReason === 'STOP_LOSS_10' ||
                String(prev.closedReason || '').startsWith('LADDER_') ||
                String(item.closedReason || '').startsWith('LADDER_');
            const mergedUsd = isFixedExit ? incomingUsd : Math.max(prev.pnlUsd || 0, incomingUsd);
            const isTp = prev.closedReason === 'TP_30' || item.closedReason === 'TP_30' || mergedUsd >= 30;
            mapByKey.set(key, {
                ...prev,
                status: 'CLOSED',
                closedReason: item.closedReason || prev.closedReason || (isTp ? 'TP_30' : 'LOCKED_PROFIT'),
                exitPrice: item.exitPrice || prev.exitPrice,
                exitTimeLabel: item.exitTimeLabel || prev.exitTimeLabel,
                pnlUsd: isTp ? Math.max(30, mergedUsd) : mergedUsd
            });
        } else {
            const isClosedNow = item.status === 'CLOSED' || item.closedReason === 'TP_30' || incomingUsd >= 30;
            const isTp = item.closedReason === 'TP_30' || incomingUsd >= 30;
            mapByKey.set(key, {
                ...item,
                tradeKey: key,
                status: isClosedNow ? 'CLOSED' : 'OPEN',
                closedReason: isTp ? 'TP_30' : (item.closedReason || null),
                pnlUsd: isTp ? Math.max(30, incomingUsd) : incomingUsd
            });
        }
    }

    return Array.from(mapByKey.values())
        .sort((a, b) => (a.tradeNumber || 0) - (b.tradeNumber || 0))
        .map((item, idx) => ({ ...item, tradeNumber: idx + 1 }));
}

function evaluateStrategy(coinSnapshots) {
    ensureToday();
    const cfg = getEffectiveConfig();
    const persistedTrades = Array.isArray(dayState.tradesLog) ? dayState.tradesLog : [];
    const prevCoins = dayState.coins && typeof dayState.coins === 'object' ? dayState.coins : {};
    const savedLockedPos = dayState.lockedActivePosition && !dayState.lockedActivePosition.closedReason
        ? { ...dayState.lockedActivePosition }
        : null;

    const nowMs = Date.now();
    const nowLabel = getNowUtcTimeLabel();
    const perCoin = new Map();

    for (const snap of coinSnapshots) {
        const prevCoin = prevCoins[snap.sym] || {};
        const prevLow = Number.isFinite(snap.prevDayLowPrice) && snap.prevDayLowPrice > 0
            ? snap.prevDayLowPrice
            : (Number(prevCoin.prevDayLowPrice) || null);

        const prevDayChanged = prevCoin.prevDayLowPrice !== null && prevLow !== null &&
            Math.abs(Number(prevCoin.prevDayLowPrice) - prevLow) > 1e-12;

        let brokePrevDayLow = prevDayChanged ? false : Boolean(prevCoin.brokePrevDayLow);
        let firstBreakAtMs = prevDayChanged ? null : (prevCoin.firstBreakAtMs || null);
        let maxBreakDepthPct = prevDayChanged ? 0 : (Number(prevCoin.maxBreakDepthPct) || 0);
        let disqualifiedByDeepBreak = prevDayChanged ? false : Boolean(prevCoin.disqualifiedByDeepBreak);
        let disqualifiedByLongStay = prevDayChanged ? false : Boolean(prevCoin.disqualifiedByLongStay);
        let reclaimedOn15mClose = prevDayChanged ? false : Boolean(prevCoin.reclaimedOn15mClose);

        const lastClosed15m = snap.lastClosed15m || null;
        const lastClosed15mTs = lastClosed15m ? Number(lastClosed15m.ts) : (prevCoin.lastClosed15mTs || null);
        const lastClosed15mClose = lastClosed15m ? Number(lastClosed15m.close) : (prevCoin.lastClosed15mClose || null);

        if (!prevCoin.entered && prevLow !== null) {
            const minLowObserved = Math.min(
                snap.currPrice,
                lastClosed15m && Number.isFinite(lastClosed15m.low) ? Number(lastClosed15m.low) : snap.currPrice
            );

            if (minLowObserved < prevLow) {
                brokePrevDayLow = true;
                if (!firstBreakAtMs) firstBreakAtMs = nowMs;

                const depthPct = ((prevLow - minLowObserved) / prevLow) * 100;
                if (depthPct > maxBreakDepthPct) {
                    maxBreakDepthPct = Number(depthPct.toFixed(2));
                }
                if (maxBreakDepthPct >= cfg.maxBreakDepthPct) {
                    disqualifiedByDeepBreak = true;
                }
            }

            if (brokePrevDayLow && firstBreakAtMs) {
                const hoursBelow = (nowMs - firstBreakAtMs) / (1000 * 60 * 60);
                if (hoursBelow >= cfg.maxHoursBelowPrevLow && snap.currPrice <= prevLow) {
                    disqualifiedByLongStay = true;
                }
            }

            if (
                brokePrevDayLow &&
                !disqualifiedByDeepBreak &&
                !disqualifiedByLongStay &&
                lastClosed15m &&
                Number.isFinite(lastClosed15mClose) &&
                lastClosed15mClose > prevLow
            ) {
                reclaimedOn15mClose = true;
            }
        }

        const buyQuote = Number(snap.buyQuoteVol) || 0;
        const sellQuote = Number(snap.sellQuoteVol) || 0;
        const buySellRatio = sellQuote > 0 ? Number((buyQuote / sellQuote).toFixed(2)) : (buyQuote > 0 ? 9.99 : 0);
        const buyDominant = buySellRatio >= cfg.minBuyDominanceRatio;

        const st = {
            ...createDefaultCoinState(),
            prevDayLowPrice: prevLow,
            brokePrevDayLow,
            firstBreakAtMs,
            maxBreakDepthPct,
            disqualifiedByDeepBreak,
            disqualifiedByLongStay,
            reclaimedOn15mClose,
            buyDominant,
            buySellRatio,
            lastClosed15mTs,
            lastClosed15mClose,
            entered: Boolean(prevCoin.entered),
            tradeNumber: prevCoin.tradeNumber || null,
            tradeKey: prevCoin.tradeKey || null,
            entryPrice: prevCoin.entryPrice || null,
            entryTimeLabel: prevCoin.entryTimeLabel || null,
            openedAtMs: prevCoin.openedAtMs || null,
            exitPrice: prevCoin.exitPrice || null,
            exitTimeLabel: prevCoin.exitTimeLabel || null,
            closedReason: prevCoin.closedReason || null,
            closedPnlUsd: prevCoin.closedPnlUsd !== undefined ? prevCoin.closedPnlUsd : null,
            closedPnlPct: prevCoin.closedPnlPct !== undefined ? prevCoin.closedPnlPct : null,
            highestPnlUsdSinceEntry: Number(prevCoin.highestPnlUsdSinceEntry) || 0,
            ladderFloorUsd: prevCoin.ladderFloorUsd !== undefined ? prevCoin.ladderFloorUsd : null,
            ladderReason: prevCoin.ladderReason || null,
            lockedMaxProfitUsd: Number(prevCoin.lockedMaxProfitUsd) || 0,
            lockedMaxProfitPct: Number(prevCoin.lockedMaxProfitPct) || 0
        };

        perCoin.set(snap.sym, { snap, st });
    }

    let activeSymbol = null;
    let lockedActivePosition = null;
    const maxPrevTradeNum = persistedTrades.reduce((m, t) => Math.max(m, Number(t.tradeNumber) || 0), 0);
    let tradeCounter = maxPrevTradeNum;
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
                obj.st.openedAtMs = prev.openedAtMs || null;
                obj.st.exitPrice = Number(prev.exitPrice) || obj.snap.currPrice;
                obj.st.exitTimeLabel = prev.exitTimeLabel;
                obj.st.closedReason = prev.closedReason || 'LOCKED_PROFIT';
                obj.st.closedPnlUsd = Number(prev.pnlUsd) || 0;
                obj.st.closedPnlPct = Number(prev.pnlPct) || 0;
                obj.st.highestPnlUsdSinceEntry = Math.max(
                    Number(prev.highestPnlUsdSinceEntry) || 0,
                    obj.st.closedPnlUsd
                );
                obj.st.lockedMaxProfitUsd = Math.max(0, obj.st.highestPnlUsdSinceEntry);
                obj.st.lockedMaxProfitPct = Number(((obj.st.lockedMaxProfitUsd / NOTIONAL_USD) * 100).toFixed(2));
            }
        }
    }

    if (savedLockedPos && savedLockedPos.sym) {
        const lockedSym = savedLockedPos.sym;
        const lockedObj = perCoin.get(lockedSym);
        const livePriceNow = lockedObj?.snap?.currPrice ?? Number(savedLockedPos.entryPrice);

        const st = lockedObj ? lockedObj.st : createDefaultCoinState();
        const tNum = Number(savedLockedPos.tradeNumber) || (tradeCounter + 1);
        if (tNum > tradeCounter) tradeCounter = tNum;
        const tKey = savedLockedPos.tradeKey || makeTradeKey(lockedSym, savedLockedPos.entryTimeLabel);
        const openedAtMs = Number(savedLockedPos.openedAtMs) || nowMs;

        const prevEntry = tradeEntriesMap.get(tKey);
        if (!prevEntry || prevEntry.status !== 'CLOSED') {
            st.entered = true;
            st.tradeNumber = tNum;
            st.tradeKey = tKey;
            st.entryPrice = Number(savedLockedPos.entryPrice);
            st.entryTimeLabel = savedLockedPos.entryTimeLabel || nowLabel;
            st.openedAtMs = openedAtMs;

            const currentNetUsd = calcRealisticNetPnlUsd(st.entryPrice, livePriceNow);
            const currentNetPct = (currentNetUsd / NOTIONAL_USD) * 100;

            st.highestPnlUsdSinceEntry = Math.max(
                Number(savedLockedPos.highestPnlUsdSinceEntry) || 0,
                Number(st.highestPnlUsdSinceEntry) || 0,
                currentNetUsd
            );

            const ladder = computeLadderFloor(
                st.highestPnlUsdSinceEntry,
                savedLockedPos.ladderFloorUsd !== undefined ? savedLockedPos.ladderFloorUsd : st.ladderFloorUsd,
                cfg
            );
            st.ladderFloorUsd = ladder.floorUsd;
            st.ladderReason = ladder.ladderReason;

            // إذا هبط السعر تحت 20 بعد تفعيل مستوى أعلى، أنزل الأرضية إلى 15 ثم 10 ثم 2
            if (currentNetUsd < 20 && st.ladderFloorUsd !== null && st.ladderFloorUsd > 15) {
                st.ladderFloorUsd = 15;
                st.ladderReason = 'LADDER_20_TO_15';
            }
            if (currentNetUsd < 15 && st.ladderFloorUsd !== null && st.ladderFloorUsd > 10) {
                st.ladderFloorUsd = 10;
                st.ladderReason = 'LADDER_15_TO_10';
            }
            if (currentNetUsd < 10 && st.ladderFloorUsd !== null && st.ladderFloorUsd > 2) {
                st.ladderFloorUsd = 2;
                st.ladderReason = 'LADDER_10_TO_2';
            }

            const entryRecord = {
                tradeNumber: tNum,
                tradeKey: tKey,
                sym: lockedSym,
                label: lockedSym.replace(/USDT$/, ''),
                notionalUsd: NOTIONAL_USD,
                entryPrice: Number(st.entryPrice.toFixed(8)),
                entryTimeLabel: st.entryTimeLabel,
                openedAtMs,
                exitPrice: null,
                exitTimeLabel: null,
                status: 'OPEN',
                closedReason: null,
                highestPnlUsdSinceEntry: Number(st.highestPnlUsdSinceEntry.toFixed(2)),
                ladderFloorUsd: st.ladderFloorUsd,
                pnlUsd: Number(currentNetUsd.toFixed(2)),
                pnlPct: Number(currentNetPct.toFixed(2))
            };

            if (currentNetUsd >= cfg.takeProfitUsd) {
                st.closedReason = 'TP_30';
                st.closedPnlUsd = Number(currentNetUsd.toFixed(2));
                st.closedPnlPct = Number(currentNetPct.toFixed(2));
                st.exitPrice = Number(livePriceNow.toFixed(8));
                st.exitTimeLabel = nowLabel;

                entryRecord.status = 'CLOSED';
                entryRecord.closedReason = 'TP_30';
                entryRecord.exitPrice = st.exitPrice;
                entryRecord.exitTimeLabel = st.exitTimeLabel;
                entryRecord.pnlUsd = st.closedPnlUsd;
                entryRecord.pnlPct = st.closedPnlPct;

                activeSymbol = null;
                lockedActivePosition = null;
            } else if (st.ladderFloorUsd !== null && currentNetUsd <= st.ladderFloorUsd) {
                const reason = st.ladderReason || 'LOCKED_PROFIT';
                const floorUsd = Number(st.ladderFloorUsd.toFixed(2));
                st.closedReason = reason;
                st.closedPnlUsd = floorUsd;
                st.closedPnlPct = Number(((floorUsd / NOTIONAL_USD) * 100).toFixed(2));
                st.exitPrice = Number(livePriceNow.toFixed(8));
                st.exitTimeLabel = nowLabel;

                entryRecord.status = 'CLOSED';
                entryRecord.closedReason = reason;
                entryRecord.exitPrice = st.exitPrice;
                entryRecord.exitTimeLabel = st.exitTimeLabel;
                entryRecord.pnlUsd = st.closedPnlUsd;
                entryRecord.pnlPct = st.closedPnlPct;

                activeSymbol = null;
                lockedActivePosition = null;
            } else if (currentNetUsd <= -cfg.stopLossUsd) {
                const lossUsd = Number((-cfg.stopLossUsd).toFixed(2));
                st.closedReason = 'STOP_LOSS_10';
                st.closedPnlUsd = lossUsd;
                st.closedPnlPct = Number(((-cfg.stopLossUsd / NOTIONAL_USD) * 100).toFixed(2));
                st.exitPrice = Number(livePriceNow.toFixed(8));
                st.exitTimeLabel = nowLabel;

                entryRecord.status = 'CLOSED';
                entryRecord.closedReason = 'STOP_LOSS_10';
                entryRecord.exitPrice = st.exitPrice;
                entryRecord.exitTimeLabel = st.exitTimeLabel;
                entryRecord.pnlUsd = st.closedPnlUsd;
                entryRecord.pnlPct = st.closedPnlPct;

                activeSymbol = null;
                lockedActivePosition = null;
            } else {
                activeSymbol = lockedSym;
                lockedActivePosition = {
                    tradeNumber: tNum,
                    tradeKey: tKey,
                    sym: lockedSym,
                    entryPrice: st.entryPrice,
                    entryTimeLabel: st.entryTimeLabel,
                    openedAtMs,
                    highestPnlUsdSinceEntry: st.highestPnlUsdSinceEntry,
                    ladderFloorUsd: st.ladderFloorUsd,
                    ladderReason: st.ladderReason,
                    closedReason: null
                };
            }

            tradeEntriesMap.set(tKey, entryRecord);
        }
    }

    if (!activeSymbol && !lockedActivePosition && MAX_OPEN_TRADES >= 1) {
        const liveCandidates = [];
        for (const [sym, obj] of perCoin.entries()) {
            const { snap, st } = obj;
            if (
                st.entered ||
                st.closedReason ||
                !st.brokePrevDayLow ||
                st.disqualifiedByDeepBreak ||
                st.disqualifiedByLongStay ||
                !st.reclaimedOn15mClose ||
                !st.buyDominant
            ) continue;
            if (!Number.isFinite(st.prevDayLowPrice) || st.prevDayLowPrice <= 0) continue;

            const turnover = parseFloat(tickerMapCache[sym]?.volCcy24h) || 0;
            if (snap.currPrice > st.prevDayLowPrice && turnover >= 250000) {
                liveCandidates.push({ sym, snap, st, turnover });
            }
        }

        liveCandidates.sort((a, b) => (b.st.buySellRatio - a.st.buySellRatio) || (b.turnover - a.turnover));
        if (liveCandidates.length > 0) {
            const chosen = liveCandidates[0];
            const { snap, st } = chosen;
            tradeCounter += 1;

            const entryPx = calcRealisticFillEntry(snap.currPrice);
            const tKey = makeTradeKey(chosen.sym, nowLabel);

            st.entered = true;
            st.tradeNumber = tradeCounter;
            st.tradeKey = tKey;
            st.entryPrice = entryPx;
            st.entryTimeLabel = nowLabel;
            st.openedAtMs = nowMs;

            const currentNetUsd = calcRealisticNetPnlUsd(st.entryPrice, snap.currPrice);
            const currentNetPct = (currentNetUsd / NOTIONAL_USD) * 100;
            st.highestPnlUsdSinceEntry = Math.max(0, currentNetUsd);

            const entryRecord = {
                tradeNumber: tradeCounter,
                tradeKey: tKey,
                sym: chosen.sym,
                label: chosen.sym.replace(/USDT$/, ''),
                notionalUsd: NOTIONAL_USD,
                entryPrice: Number(entryPx.toFixed(8)),
                entryTimeLabel: st.entryTimeLabel,
                openedAtMs: st.openedAtMs,
                exitPrice: null,
                exitTimeLabel: null,
                status: 'OPEN',
                closedReason: null,
                highestPnlUsdSinceEntry: Number(st.highestPnlUsdSinceEntry.toFixed(2)),
                ladderFloorUsd: null,
                pnlUsd: Number(currentNetUsd.toFixed(2)),
                pnlPct: Number(currentNetPct.toFixed(2))
            };

            if (currentNetUsd >= cfg.takeProfitUsd) {
                st.closedReason = 'TP_30';
                st.closedPnlUsd = Number(currentNetUsd.toFixed(2));
                st.closedPnlPct = Number(currentNetPct.toFixed(2));
                st.exitPrice = Number(snap.currPrice.toFixed(8));
                st.exitTimeLabel = nowLabel;
                entryRecord.status = 'CLOSED';
                entryRecord.closedReason = 'TP_30';
                entryRecord.exitPrice = st.exitPrice;
                entryRecord.exitTimeLabel = st.exitTimeLabel;
            } else {
                activeSymbol = chosen.sym;
                lockedActivePosition = {
                    tradeNumber: tradeCounter,
                    tradeKey: tKey,
                    sym: chosen.sym,
                    entryPrice: st.entryPrice,
                    entryTimeLabel: st.entryTimeLabel,
                    openedAtMs: st.openedAtMs,
                    highestPnlUsdSinceEntry: st.highestPnlUsdSinceEntry,
                    ladderFloorUsd: null,
                    ladderReason: null,
                    closedReason: null
                };
            }

            tradeEntriesMap.set(tKey, entryRecord);
        }
    }

    const rows = [];
    for (const [sym, obj] of perCoin.entries()) {
        const { snap, st } = obj;

        let nowUsd = 0;
        let nowPct = 0;
        if (st.entered && st.entryPrice > 0) {
            if (st.closedReason) {
                nowUsd = Number(st.closedPnlUsd) || 0;
                nowPct = Number(st.closedPnlPct) || 0;
            } else {
                nowUsd = Number(calcRealisticNetPnlUsd(st.entryPrice, snap.currPrice).toFixed(2));
                nowPct = Number(((nowUsd / NOTIONAL_USD) * 100).toFixed(2));
            }
            st.lockedMaxProfitUsd = Math.max(0, Number(st.highestPnlUsdSinceEntry) || 0);
            st.lockedMaxProfitPct = Number(((st.lockedMaxProfitUsd / NOTIONAL_USD) * 100).toFixed(2));
        }

        const vsPrevLowPct = st.prevDayLowPrice && st.prevDayLowPrice > 0
            ? ((snap.currPrice - st.prevDayLowPrice) / st.prevDayLowPrice) * 100
            : 0;

        dayState.coins[sym] = st;

        rows.push({
            sym,
            label: sym.replace(/USDT$/, ''),
            prevDayLowPrice: st.prevDayLowPrice,
            currPrice: snap.currPrice,
            vsPrevLowPct: Number(vsPrevLowPct.toFixed(2)),
            buySellRatio: st.buySellRatio,
            state: st,
            nowUsd,
            nowPct,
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
    let manualCloseCount = 0;
    let slCount = 0;
    let lockedOrProfitClosedUsd = 0;
    let totalNowUsd = 0;

    for (const item of mergedTradesLog) {
        const pnlUsd = Number(item.pnlUsd || 0);
        totalNowUsd += pnlUsd;
        if (item.status === 'CLOSED') {
            closedCount += 1;
            if (item.closedReason === 'TP_30' || pnlUsd >= cfg.takeProfitUsd) {
                tpCount += 1;
                lockedOrProfitClosedUsd += pnlUsd;
            } else if (String(item.closedReason || '').startsWith('LADDER_') || item.closedReason === 'LOCKED_PROFIT') {
                lockedProfitCount += 1;
                lockedOrProfitClosedUsd += pnlUsd;
            } else if (item.closedReason === 'MANUAL_CLOSE') {
                manualCloseCount += 1;
                if (pnlUsd > 0) lockedOrProfitClosedUsd += pnlUsd;
            } else if (item.closedReason === 'STOP_LOSS_10') {
                slCount += 1;
            }
        }
    }

    rows.sort((a, b) => {
        const rank = (x) => {
            if (x.sym === activeSymbol) return 7;
            if (x.state.entered && !x.state.closedReason) return 6;
            if (x.state.closedReason === 'TP_30') return 5;
            if (String(x.state.closedReason || '').startsWith('LADDER_')) return 4;
            if (x.state.brokePrevDayLow && x.state.reclaimedOn15mClose && x.state.buyDominant) return 3;
            if (x.state.brokePrevDayLow && !x.state.disqualifiedByDeepBreak && !x.state.disqualifiedByLongStay) return 2;
            return 0;
        };
        return rank(b) - rank(a);
    });

    dayState.activeSymbol = activeSymbol;
    dayState.lockedActivePosition = lockedActivePosition;
    dayState.tradeSequence = mergedTradesLog.map(t => ({
        tradeNumber: t.tradeNumber,
        tradeKey: t.tradeKey,
        sym: t.sym,
        entryPrice: t.entryPrice,
        entryTimeLabel: t.entryTimeLabel
    }));
    dayState.tradesLog = mergedTradesLog;
    dayState.rows = rows;
    dayState.summary = {
        activeSymbol,
        enteredCount,
        closedCount,
        tpCount,
        lockedProfitCount,
        manualCloseCount,
        slCount,
        lockedOrProfitClosedUsd: Number(lockedOrProfitClosedUsd.toFixed(2)),
        totalNowUsd: Number(totalNowUsd.toFixed(2)),
        lastUpdatedAt: new Date().toISOString()
    };

    persistStateToDisk(dayState);
    return dayState;
}

function closeActivePositionManually() {
    ensureToday();
    const lockedPos = dayState.lockedActivePosition;
    if (!lockedPos || !lockedPos.sym) {
        return { ok: false, message: 'لا توجد صفقة نشطة مقفلة للإغلاق اليدوي.' };
    }

    const sym = lockedPos.sym;
    const nowLabel = getNowUtcTimeLabel();
    const rowMatch = Array.isArray(dayState.rows) ? dayState.rows.find(r => r.sym === sym) : null;
    const livePrice = Number(rowMatch?.currPrice) || Number(tickerMapCache[sym]?.last) || Number(lockedPos.entryPrice);
    const entryPrice = Number(lockedPos.entryPrice) || livePrice;

    const netUsd = Number(calcRealisticNetPnlUsd(entryPrice, livePrice).toFixed(2));
    const netPct = Number(((netUsd / NOTIONAL_USD) * 100).toFixed(2));
    const tKey = lockedPos.tradeKey || makeTradeKey(sym, lockedPos.entryTimeLabel);

    dayState.tradesLog = (Array.isArray(dayState.tradesLog) ? dayState.tradesLog : []).map(t => {
        const k = t.tradeKey || makeTradeKey(t.sym, t.entryTimeLabel);
        if (k === tKey || (t.sym === sym && t.status === 'OPEN')) {
            return {
                ...t,
                tradeKey: tKey,
                status: 'CLOSED',
                closedReason: 'MANUAL_CLOSE',
                exitPrice: Number(livePrice.toFixed(8)),
                exitTimeLabel: nowLabel,
                pnlUsd: netUsd,
                pnlPct: netPct
            };
        }
        return t;
    });

    if (dayState.coins[sym]) {
        dayState.coins[sym].closedReason = 'MANUAL_CLOSE';
        dayState.coins[sym].closedPnlUsd = netUsd;
        dayState.coins[sym].closedPnlPct = netPct;
        dayState.coins[sym].exitPrice = Number(livePrice.toFixed(8));
        dayState.coins[sym].exitTimeLabel = nowLabel;
    }

    dayState.activeSymbol = null;
    dayState.lockedActivePosition = null;
    persistStateToDisk(dayState);
    return { ok: true, closedSymbol: sym, pnlUsd: netUsd };
}

async function fetchCoinSnapshot(sym, requireSmallCap = true) {
    const t = tickerMapCache[sym];
    if (!t) return null;

    const currPrice = parseFloat(t.last);
    if (!Number.isFinite(currPrice) || currPrice <= 0) return null;
    if (requireSmallCap && currPrice > MAX_PRICE_USD) return null;

    const instId = sym.replace(/USDT$/, '-USDT');
    const dayStartMs = getUtcDayStartMs();

    const [dList, m15List, tradesList] = await Promise.all([
        fetchOkxJson(`/api/v5/market/candles?instId=${instId}&bar=1D&limit=3`),
        fetchOkxJson(`/api/v5/market/candles?instId=${instId}&bar=15m&limit=4`),
        fetchOkxJson(`/api/v5/market/trades?instId=${instId}&limit=60`)
    ]);

    const prevDKline = Array.isArray(dList)
        ? (dList.find(k => Number(k[0]) < dayStartMs) || (dList.length > 1 ? dList[1] : null))
        : null;

    const prevDayLowPrice = prevDKline ? parseFloat(prevDKline[3]) : parseFloat(t.low24h);
    if (!Number.isFinite(prevDayLowPrice) || prevDayLowPrice <= 0) return null;

    const fifteenMinMs = 15 * 60 * 1000;
    const nowMs = Date.now();
    let lastClosed15m = null;
    if (Array.isArray(m15List)) {
        for (const k of m15List) {
            const ts = Number(k[0]);
            if (Number.isFinite(ts) && (ts + fifteenMinMs) <= nowMs) {
                lastClosed15m = {
                    ts,
                    open: parseFloat(k[1]),
                    high: parseFloat(k[2]),
                    low: parseFloat(k[3]),
                    close: parseFloat(k[4])
                };
                break;
            }
        }
    }

    let buyQuoteVol = 0;
    let sellQuoteVol = 0;
    if (Array.isArray(tradesList)) {
        for (const tr of tradesList) {
            const px = parseFloat(tr.px);
            const sz = parseFloat(tr.sz);
            if (!Number.isFinite(px) || !Number.isFinite(sz)) continue;
            const quote = px * sz;
            if (tr.side === 'buy') buyQuoteVol += quote;
            else if (tr.side === 'sell') sellQuoteVol += quote;
        }
    }

    return {
        sym,
        prevDayLowPrice,
        currPrice,
        lastClosed15m,
        buyQuoteVol,
        sellQuoteVol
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
        evaluateStrategy(snapshots);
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
        strategy: 'PREV_LOW_15M_BUY_DOMINANCE_LADDER',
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

app.post('/api/close-manual', async (req, res) => {
    const result = closeActivePositionManually();
    if (!result.ok) return res.status(400).json(result);
    await runServerScan();
    res.json({ ok: true, closedSymbol: result.closedSymbol, pnlUsd: result.pnlUsd, summary: dayState.summary, tradesLog: dayState.tradesLog, rows: dayState.rows });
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
    <title>سيرفر البوت • فلاتر الكسر + تفوق الشراء + سلم الإغلاق</title>
    <script src="https://cdn.tailwindcss.com"></script>
    <link href="https://fonts.googleapis.com/css2?family=Tajawal:wght@400;700;900&display=swap" rel="stylesheet">
    <style>body { font-family: 'Tajawal', sans-serif; background: #0b0e11; color: #eaecef; }</style>
</head>
<body class="min-h-screen p-2.5 sm:p-6">
    <div class="max-w-5xl mx-auto bg-[#181a20] border border-[#2b313a] rounded-2xl p-3.5 sm:p-6 shadow-xl">
        <div class="flex items-start justify-between gap-2 mb-4">
            <div>
                <h1 class="text-sm sm:text-lg font-black text-white">🖥️ سيرفر البوت • كسر قاع أمس + تفوق الشراء + سلم التأمين</h1>
                <p class="text-[11px] text-gray-400 mt-0.5">استبعاد كسر ≥ 6% أو بقاء ≥ 3س • شراء/بيع 15m • سلم إغلاق (28→20→15→10→2) • هدف +$30 • وقف -$10</p>
            </div>
            <div class="flex gap-1.5 shrink-0">
                <button onclick="forceScan()" class="bg-yellow-500 hover:bg-yellow-400 text-gray-950 font-black px-2.5 py-1.5 rounded-xl text-[11px] cursor-pointer">تحديث</button>
                <button onclick="resetDay()" class="bg-[#0b0e11] hover:bg-[#232730] text-rose-400 border border-rose-500/30 font-bold px-2.5 py-1.5 rounded-xl text-[11px] cursor-pointer">تصفير</button>
            </div>
        </div>

        <div id="active-slot-banner" class="bg-[#0b0e11] border border-sky-500/30 rounded-xl p-3 mb-4 flex flex-wrap items-center justify-between gap-2 text-xs font-bold text-sky-300">
            <span id="active-slot-text">حالة الخانة النشطة: جاري التحميل...</span>
            <button id="manual-close-btn" onclick="closeManual()" class="hidden bg-amber-500 hover:bg-amber-400 text-gray-950 font-black px-3 py-1 rounded-lg text-[11px] cursor-pointer">✋ إغلاق يدوي</button>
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
                <div id="m-now" class="text-sm font-mono font-black text-yellow-400 mt-1">$0.00</div>
            </div>
        </div>

        <div class="mb-6">
            <h2 class="text-xs sm:text-sm font-black text-yellow-400 mb-2">📜 سجل الصفقات المنفذة</h2>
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
            <h2 class="text-xs sm:text-sm font-black text-white mb-2">📡 رادار 200 عملة (≤ $1)</h2>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl overflow-hidden">
                <div class="overflow-x-auto max-h-[460px] overflow-y-auto">
                    <table class="w-full text-[10px] sm:text-[11px] text-right border-collapse">
                        <thead class="bg-[#181a20] text-gray-300 sticky top-0 border-b border-[#2b313a]">
                            <tr>
                                <th class="py-2 px-1.5 sm:px-2">العملة</th>
                                <th class="py-2 px-1.5 sm:px-2">قاع أمس</th>
                                <th class="py-2 px-1.5 sm:px-2">شراء/بيع</th>
                                <th class="py-2 px-1.5 sm:px-2">حالة البوت</th>
                                <th class="py-2 px-1.5 sm:px-2">أعلى ربح</th>
                                <th class="py-2 px-1.5 sm:px-2">الربح/الخسارة</th>
                            </tr>
                        </thead>
                        <tbody id="tbl-body" class="divide-y divide-[#2b313a]/60 font-mono"></tbody>
                    </table>
                </div>
            </div>
        </div>
    </div>

    <script>
        const fmtSignedUsd = (v) => {
            const n = Number(v) || 0;
            return (n >= 0 ? '+$' : '-$') + Math.abs(n).toFixed(2);
        };
        const fmtPrice = (p) => {
            const n = Number(p);
            if (!Number.isFinite(n)) return '--';
            if (n >= 1) return '$' + n.toFixed(4);
            if (n >= 0.01) return '$' + n.toFixed(5);
            return '$' + n.toFixed(8);
        };

        function reasonLabel(r, pnl) {
            if (r === 'TP_30' || pnl >= 30) return '🏆 هدف +$30 فأعلى';
            if (r === 'LADDER_28_TO_20') return '🛡️ سلم 28→20';
            if (r === 'LADDER_20_TO_15') return '🛡️ سلم 20→15';
            if (r === 'LADDER_15_TO_10') return '🛡️ سلم 15→10';
            if (r === 'LADDER_10_TO_2') return '🛡️ سلم 10→2';
            if (r === 'STOP_LOSS_10') return '🛑 وقف خسارة -$10';
            if (r === 'MANUAL_CLOSE') return '✋ إغلاق يدوي';
            return '🔒 متابعة مقفلة';
        }

        async function loadStatus() {
            const r = await fetch('/api/status');
            const data = await r.json();
            if (!data || !data.ok) return;

            const s = data.summary || {};
            const activeSym = s.activeSymbol || null;
            const slotText = document.getElementById('active-slot-text');
            const manualBtn = document.getElementById('manual-close-btn');

            if (activeSym) {
                slotText.innerText = '🔒 متابعة مقفلة على: ' + activeSym + ' — سلم تأمين (28→20→15→10→2) أو هدف +$30 أو وقف -$10';
                manualBtn.classList.remove('hidden');
            } else {
                slotText.innerText = '🟢 مراقبة ' + (data.rows ? data.rows.length : 0) + ' عملة (فلاتر الكسر + تفوق الشراء بعد 15m)';
                manualBtn.classList.add('hidden');
            }

            document.getElementById('m-entered').innerText = String(s.enteredCount || 0);
            document.getElementById('m-tp').innerText = String(s.tpCount || 0);
            document.getElementById('m-locked').innerText = fmtSignedUsd(s.lockedOrProfitClosedUsd || 0);
            const nowEl = document.getElementById('m-now');
            nowEl.innerText = fmtSignedUsd(s.totalNowUsd || 0);
            nowEl.className = 'text-sm font-mono font-black mt-1 ' + ((s.totalNowUsd || 0) >= 0 ? 'text-yellow-400' : 'text-rose-400');

            const logBody = document.getElementById('trades-log-body');
            const trades = Array.isArray(data.tradesLog) ? data.tradesLog : [];
            if (!trades.length) {
                logBody.innerHTML = '<tr><td colspan="6" class="py-4 text-center text-gray-500">لا توجد صفقات منفذة اليوم حتى الآن.</td></tr>';
            } else {
                logBody.innerHTML = trades.map(t => {
                    const pnl = Number(t.pnlUsd || 0);
                    return '<tr>' +
                        '<td class="py-2 px-2 font-bold text-white">#' + t.tradeNumber + '</td>' +
                        '<td class="py-2 px-2 font-bold text-yellow-300">' + t.label + '</td>' +
                        '<td class="py-2 px-2">' + fmtPrice(t.entryPrice) + '</td>' +
                        '<td class="py-2 px-2">' + (t.exitPrice ? fmtPrice(t.exitPrice) : '--') + '</td>' +
                        '<td class="py-2 px-2">' + reasonLabel(t.closedReason, pnl) + '</td>' +
                        '<td class="py-2 px-2 font-bold ' + (pnl >= 0 ? 'text-emerald-400' : 'text-rose-400') + '">' + fmtSignedUsd(pnl) + '</td>' +
                    '</tr>';
                }).join('');
            }

            const tblBody = document.getElementById('tbl-body');
            const rows = Array.isArray(data.rows) ? data.rows : [];
            tblBody.innerHTML = rows.map(row => {
                const st = row.state || {};
                let badge = '<span class="text-gray-500">بانتظار الكسر</span>';
                if (st.closedReason) badge = '<span class="text-sky-300 font-bold">' + reasonLabel(st.closedReason, row.nowUsd) + '</span>';
                else if (st.entered) badge = '<span class="text-amber-300 font-bold">🔒 مقفلة</span>';
                else if (st.disqualifiedByDeepBreak) badge = '<span class="text-rose-400">⛔ كسر ≥6%</span>';
                else if (st.disqualifiedByLongStay) badge = '<span class="text-rose-400">⛔ بقاء طويل</span>';
                else if (st.brokePrevDayLow && st.reclaimedOn15mClose && st.buyDominant) badge = '<span class="text-emerald-400 font-bold">⚡ جاهز شراء</span>';
                else if (st.brokePrevDayLow && st.reclaimedOn15mClose) badge = '<span class="text-amber-300">⏳ بانتظار تفوق الشراء</span>';
                else if (st.brokePrevDayLow) badge = '<span class="text-sky-300">📉 كسر القاع</span>';

                return '<tr>' +
                    '<td class="py-2 px-2 font-bold text-white">' + row.label + '</td>' +
                    '<td class="py-2 px-2">' + fmtPrice(row.prevDayLowPrice) + '</td>' +
                    '<td class="py-2 px-2 ' + (st.buyDominant ? 'text-emerald-400 font-bold' : 'text-gray-400') + '">' + (row.buySellRatio || 0) + 'x</td>' +
                    '<td class="py-2 px-2">' + badge + '</td>' +
                    '<td class="py-2 px-2 text-emerald-400">' + fmtSignedUsd(st.highestPnlUsdSinceEntry || 0) + '</td>' +
                    '<td class="py-2 px-2 font-bold ' + (row.nowUsd >= 0 ? 'text-emerald-400' : 'text-rose-400') + '">' + fmtSignedUsd(row.nowUsd) + '</td>' +
                '</tr>';
            }).join('');
        }

        async function closeManual() { await fetch('/api/close-manual', { method: 'POST' }); await loadStatus(); }
        async function forceScan() { await fetch('/api/scan', { method: 'POST' }); await loadStatus(); }
        async function resetDay() { await fetch('/api/reset', { method: 'POST' }); await loadStatus(); }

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
