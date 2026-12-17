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

// معاملات واقعية للمحاكاة (100 bps = 1%)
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
    reboundAboveLowPct: 1.0,
    maxPriorRunUpPct: 6.0,
    takeProfitUsd: 30,
    beTriggerPct: 1.2,
    lockFloorPct: 0.6,
    stopLossPct: -0.8,
    staleCloseMinutes: 120
};

function getEffectiveConfig() {
    const takeProfitUsd = Number.isFinite(botConfig.takeProfitUsd) && botConfig.takeProfitUsd >= 30
        ? botConfig.takeProfitUsd
        : 30;
    const reboundAboveLowPct = Number.isFinite(botConfig.reboundAboveLowPct) && botConfig.reboundAboveLowPct >= 0.3
        ? botConfig.reboundAboveLowPct
        : 1.0;
    const maxPriorRunUpPct = Number.isFinite(botConfig.maxPriorRunUpPct) && botConfig.maxPriorRunUpPct > reboundAboveLowPct
        ? botConfig.maxPriorRunUpPct
        : 6.0;
    const stopLossPct = Number.isFinite(botConfig.stopLossPct) && botConfig.stopLossPct < 0
        ? botConfig.stopLossPct
        : -0.8;
    const staleCloseMinutes = Number.isFinite(botConfig.staleCloseMinutes) && botConfig.staleCloseMinutes > 0
        ? botConfig.staleCloseMinutes
        : 120;
    return {
        reboundAboveLowPct,
        maxPriorRunUpPct,
        takeProfitUsd,
        takeProfitPct: (takeProfitUsd / NOTIONAL_USD) * 100,
        beTriggerPct: Number.isFinite(botConfig.beTriggerPct) && botConfig.beTriggerPct > 0 ? botConfig.beTriggerPct : 1.2,
        lockFloorPct: Number.isFinite(botConfig.lockFloorPct) && botConfig.lockFloorPct >= 0 ? botConfig.lockFloorPct : 0.6,
        stopLossPct,
        staleCloseMinutes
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
            staleCloseCount: 0,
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
        trackedLowPrice: null,
        reboundPctFromLow: 0,
        reboundConfirmed: false,
        blockedByPriorRunUp: false,
        entered: false,
        tradeNumber: null,
        tradeKey: null,
        entryPrice: null,
        entryTimeLabel: null,
        openedAtMs: null,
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
        const valUsd = Number(item.pnlUsd);
        const cleanUsd = Number.isFinite(valUsd) ? valUsd : 0;
        const isTp = item.closedReason === 'TP_30' || cleanUsd >= 30;
        mapByKey.set(key, {
            ...item,
            tradeKey: key,
            status: item.status === 'CLOSED' || isTp ? 'CLOSED' : 'OPEN',
            closedReason: isTp ? 'TP_30' : (item.closedReason || null),
            pnlUsd: isTp ? Math.max(30, cleanUsd) : cleanUsd
        });
    }

    for (const item of (Array.isArray(currentTradesLog) ? currentTradesLog : [])) {
        if (!item || !item.sym) continue;
        const key = item.tradeKey || makeTradeKey(item.sym, item.entryTimeLabel);
        const valUsd = Number(item.pnlUsd);
        const incomingUsd = Number.isFinite(valUsd) ? valUsd : 0;
        const prev = mapByKey.get(key);

        if (prev && prev.status === 'CLOSED') {
            const fixedClosedUsd = (
                prev.closedReason === 'MANUAL_CLOSE' || item.closedReason === 'MANUAL_CLOSE' ||
                prev.closedReason === 'STALE_CLOSE' || item.closedReason === 'STALE_CLOSE' ||
                prev.closedReason === 'STOP_LOSS' || item.closedReason === 'STOP_LOSS'
            )
                ? incomingUsd
                : Math.max(Number(prev.pnlUsd) || 0, incomingUsd);
            const isTp = prev.closedReason === 'TP_30' || item.closedReason === 'TP_30' || fixedClosedUsd >= 30;
            mapByKey.set(key, {
                ...prev,
                status: 'CLOSED',
                closedReason: item.closedReason || prev.closedReason || (isTp ? 'TP_30' : 'LOCKED_PROFIT'),
                exitPrice: item.exitPrice || prev.exitPrice,
                exitTimeLabel: item.exitTimeLabel || prev.exitTimeLabel,
                pnlUsd: isTp ? Math.max(30, fixedClosedUsd) : fixedClosedUsd
            });
        } else if (prev) {
            const isClosedNow = item.status === 'CLOSED' || item.closedReason === 'TP_30' || incomingUsd >= 30;
            const mergedUsd = isClosedNow && (
                item.closedReason === 'MANUAL_CLOSE' || item.closedReason === 'STALE_CLOSE' || item.closedReason === 'STOP_LOSS'
            )
                ? incomingUsd
                : Math.max(Number(prev.pnlUsd) || 0, incomingUsd);
            const isTp = item.closedReason === 'TP_30' || mergedUsd >= 30;
            mapByKey.set(key, {
                ...prev,
                ...item,
                tradeKey: key,
                status: isClosedNow ? 'CLOSED' : 'OPEN',
                closedReason: isTp ? 'TP_30' : (item.closedReason || prev.closedReason || null),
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

function evaluateBottomReboundRealisticSim(coinSnapshots) {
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
        const st = {
            ...createDefaultCoinState(),
            trackedLowPrice: prevCoin.trackedLowPrice !== undefined && prevCoin.trackedLowPrice !== null
                ? Number(prevCoin.trackedLowPrice)
                : snap.currPrice,
            reboundPctFromLow: Number(prevCoin.reboundPctFromLow) || 0,
            reboundConfirmed: Boolean(prevCoin.reboundConfirmed),
            blockedByPriorRunUp: false,
            entered: Boolean(prevCoin.entered),
            tradeNumber: prevCoin.tradeNumber || null,
            tradeKey: prevCoin.tradeKey || null,
            entryPrice: prevCoin.entryPrice || null,
            entryTimeLabel: prevCoin.entryTimeLabel || null,
            openedAtMs: prevCoin.openedAtMs || null,
            exitPrice: prevCoin.exitPrice || null,
            exitTimeLabel: prevCoin.exitTimeLabel || null,
            profitProtected: Boolean(prevCoin.profitProtected),
            closedReason: prevCoin.closedReason || null,
            closedPnlUsd: prevCoin.closedPnlUsd !== undefined ? prevCoin.closedPnlUsd : null,
            closedPnlPct: prevCoin.closedPnlPct !== undefined ? prevCoin.closedPnlPct : null,
            highestPriceSinceEntry: prevCoin.highestPriceSinceEntry || null,
            lockedMaxProfitUsd: Number(prevCoin.lockedMaxProfitUsd) || 0,
            lockedMaxProfitPct: Number(prevCoin.lockedMaxProfitPct) || 0
        };

        if (!st.entered && Number.isFinite(snap.dayOpenPrice) && snap.dayOpenPrice > 0) {
            const highPct = ((Math.max(snap.dayHighPrice, snap.currPrice) - snap.dayOpenPrice) / snap.dayOpenPrice) * 100;
            const currPct = ((snap.currPrice - snap.dayOpenPrice) / snap.dayOpenPrice) * 100;
            st.blockedByPriorRunUp = highPct > cfg.maxPriorRunUpPct || currPct > cfg.maxPriorRunUpPct;

            const currentLow = Number.isFinite(st.trackedLowPrice) && st.trackedLowPrice > 0
                ? Math.min(st.trackedLowPrice, snap.currPrice)
                : snap.currPrice;
            st.trackedLowPrice = Number(currentLow.toFixed(8));

            const reboundPct = st.trackedLowPrice > 0
                ? ((snap.currPrice - st.trackedLowPrice) / st.trackedLowPrice) * 100
                : 0;
            st.reboundPctFromLow = Number(reboundPct.toFixed(2));
            st.reboundConfirmed = !st.blockedByPriorRunUp && st.reboundPctFromLow >= cfg.reboundAboveLowPct;
        }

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
                obj.st.closedPnlUsd = Number.isFinite(Number(prev.pnlUsd)) ? Number(prev.pnlUsd) : 0;
                obj.st.closedPnlPct = Number.isFinite(Number(prev.pnlPct)) ? Number(prev.pnlPct) : 0;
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
            st.highestPriceSinceEntry = Math.max(
                Number(savedLockedPos.highestPriceSinceEntry) || st.entryPrice,
                livePriceNow
            );

            const peakNetUsd = calcRealisticNetPnlUsd(st.entryPrice, st.highestPriceSinceEntry);
            const currentNetUsd = calcRealisticNetPnlUsd(st.entryPrice, livePriceNow);
            const currentNetPct = (currentNetUsd / NOTIONAL_USD) * 100;

            st.profitProtected = Boolean(savedLockedPos.profitProtected) || (peakNetUsd / NOTIONAL_USD) * 100 >= cfg.beTriggerPct;

            const activeFloorUsd = (cfg.lockFloorPct / 100) * NOTIONAL_USD;
            const stopLossUsd = (cfg.stopLossPct / 100) * NOTIONAL_USD;
            const elapsedMinutes = (nowMs - openedAtMs) / 60000;
            const isStaleZeroWithoutProtection =
                !st.profitProtected &&
                elapsedMinutes >= cfg.staleCloseMinutes &&
                Math.abs(currentNetUsd) <= 0.5;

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
                profitProtected: st.profitProtected,
                pnlUsd: Number(currentNetUsd.toFixed(2)),
                pnlPct: Number(currentNetPct.toFixed(2))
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
                const realLockedUsd = Number(Math.max(activeFloorUsd, currentNetUsd).toFixed(2));
                const realLockedPct = Number(((realLockedUsd / NOTIONAL_USD) * 100).toFixed(2));
                st.closedReason = 'LOCKED_PROFIT';
                st.closedPnlUsd = realLockedUsd;
                st.closedPnlPct = realLockedPct;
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
            } else if (!st.profitProtected && currentNetUsd <= stopLossUsd) {
                const realLossUsd = Number(Math.min(stopLossUsd, currentNetUsd).toFixed(2));
                const realLossPct = Number(((realLossUsd / NOTIONAL_USD) * 100).toFixed(2));
                st.closedReason = 'STOP_LOSS';
                st.closedPnlUsd = realLossUsd;
                st.closedPnlPct = realLossPct;
                st.exitPrice = Number(livePriceNow.toFixed(8));
                st.exitTimeLabel = nowLabel;

                entryRecord.status = 'CLOSED';
                entryRecord.closedReason = 'STOP_LOSS';
                entryRecord.exitPrice = st.exitPrice;
                entryRecord.exitTimeLabel = st.exitTimeLabel;
                entryRecord.pnlUsd = st.closedPnlUsd;
                entryRecord.pnlPct = st.closedPnlPct;

                activeSymbol = null;
                lockedActivePosition = null;
            } else if (isStaleZeroWithoutProtection) {
                const realStaleUsd = Number(currentNetUsd.toFixed(2));
                const realStalePct = Number(currentNetPct.toFixed(2));
                st.closedReason = 'STALE_CLOSE';
                st.closedPnlUsd = realStaleUsd;
                st.closedPnlPct = realStalePct;
                st.exitPrice = Number(livePriceNow.toFixed(8));
                st.exitTimeLabel = nowLabel;

                entryRecord.status = 'CLOSED';
                entryRecord.closedReason = 'STALE_CLOSE';
                entryRecord.exitPrice = st.exitPrice;
                entryRecord.exitTimeLabel = st.exitTimeLabel;
                entryRecord.pnlUsd = st.closedPnlUsd;
                entryRecord.pnlPct = st.closedPnlPct;

                activeSymbol = null;
                lockedActivePosition = null;
            } else {
                entryRecord.pnlUsd = Number(currentNetUsd.toFixed(2));
                entryRecord.pnlPct = Number(currentNetPct.toFixed(2));

                activeSymbol = lockedSym;
                lockedActivePosition = {
                    tradeNumber: tNum,
                    tradeKey: tKey,
                    sym: lockedSym,
                    entryPrice: st.entryPrice,
                    entryTimeLabel: st.entryTimeLabel,
                    openedAtMs,
                    highestPriceSinceEntry: st.highestPriceSinceEntry,
                    profitProtected: st.profitProtected,
                    closedReason: null
                };
            }

            tradeEntriesMap.set(tKey, entryRecord);
        }
    }

    if (!activeSymbol && !lockedActivePosition && MAX_OPEN_TRADES >= 1) {
        const bottomReboundCandidates = [];
        for (const [sym, obj] of perCoin.entries()) {
            const { snap, st } = obj;
            if (st.entered || st.closedReason || !st.reboundConfirmed || st.blockedByPriorRunUp) continue;
            if (!Number.isFinite(snap.dayOpenPrice) || snap.dayOpenPrice <= 0) continue;

            const highPctFromOpen = ((Math.max(snap.dayHighPrice, snap.currPrice) - snap.dayOpenPrice) / snap.dayOpenPrice) * 100;
            const currPctFromOpen = ((snap.currPrice - snap.dayOpenPrice) / snap.dayOpenPrice) * 100;
            const turnover = parseFloat(tickerMapCache[sym]?.volCcy24h) || 0;

            if (
                st.reboundPctFromLow >= cfg.reboundAboveLowPct &&
                currPctFromOpen <= cfg.maxPriorRunUpPct &&
                highPctFromOpen <= cfg.maxPriorRunUpPct &&
                turnover >= 250000
            ) {
                bottomReboundCandidates.push({ sym, snap, st, turnover, reboundPct: st.reboundPctFromLow });
            }
        }

        bottomReboundCandidates.sort((a, b) => b.turnover - a.turnover);
        if (bottomReboundCandidates.length > 0) {
            const chosen = bottomReboundCandidates[0];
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
            st.highestPriceSinceEntry = Math.max(entryPx, snap.currPrice);

            const currentNetUsd = calcRealisticNetPnlUsd(st.entryPrice, snap.currPrice);
            const currentNetPct = (currentNetUsd / NOTIONAL_USD) * 100;

            st.profitProtected = currentNetPct >= cfg.beTriggerPct;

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
                profitProtected: st.profitProtected,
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
                    highestPriceSinceEntry: st.highestPriceSinceEntry,
                    profitProtected: st.profitProtected,
                    closedReason: null
                };
            }

            tradeEntriesMap.set(tKey, entryRecord);
        }
    }

    const rows = [];
    for (const [sym, obj] of perCoin.entries()) {
        const { snap, st } = obj;

        if (st.entered && st.entryPrice > 0) {
            const peakCalc = Math.max(st.highestPriceSinceEntry || st.entryPrice, snap.currPrice);
            const rawPeakNetUsd = calcRealisticNetPnlUsd(st.entryPrice, peakCalc);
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
                nowPct = Number(st.closedPnlPct) || 0;
                nowUsd = Number(st.closedPnlUsd) || 0;
            } else {
                const rawNowNetUsd = calcRealisticNetPnlUsd(st.entryPrice, snap.currPrice);
                const rawNowNetPct = (rawNowNetUsd / NOTIONAL_USD) * 100;
                nowPct = Number(rawNowNetPct.toFixed(2));
                nowUsd = Number(rawNowNetUsd.toFixed(2));
            }
        }

        if (st.entered && st.tradeKey) {
            const logItem = tradeEntriesMap.get(st.tradeKey);
            if (!st.closedReason && logItem) {
                logItem.status = 'OPEN';
                logItem.profitProtected = st.profitProtected;
                logItem.pnlUsd = Number(nowUsd.toFixed(2));
                logItem.pnlPct = Number(nowPct.toFixed(2));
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
    let manualCloseCount = 0;
    let staleCloseCount = 0;
    let slCount = 0;
    let lockedOrProfitClosedUsd = 0;
    let totalNowUsd = 0;

    for (const item of mergedTradesLog) {
        const pnlUsd = Number(item.pnlUsd) || 0;
        totalNowUsd += pnlUsd;
        if (item.status === 'CLOSED') {
            closedCount += 1;
            if (item.closedReason === 'TP_30' || pnlUsd >= cfg.takeProfitUsd) {
                tpCount += 1;
                lockedOrProfitClosedUsd += pnlUsd;
            } else if (item.closedReason === 'LOCKED_PROFIT') {
                lockedProfitCount += 1;
                lockedOrProfitClosedUsd += pnlUsd;
            } else if (item.closedReason === 'MANUAL_CLOSE') {
                manualCloseCount += 1;
                if (pnlUsd > 0) lockedOrProfitClosedUsd += pnlUsd;
            } else if (item.closedReason === 'STOP_LOSS') {
                slCount += 1;
            } else if (item.closedReason === 'STALE_CLOSE') {
                staleCloseCount += 1;
            }
        }
    }

    rows.sort((a, b) => {
        const rank = (x) => {
            if (x.sym === activeSymbol) return 6;
            if (x.state.entered && !x.state.closedReason) return 5;
            if (x.state.closedReason === 'TP_30') return 4;
            if (x.state.closedReason === 'LOCKED_PROFIT') return 3;
            if (x.state.closedReason === 'STOP_LOSS') return 2.6;
            if (x.state.closedReason === 'MANUAL_CLOSE') return 2.5;
            if (x.state.entered) return 2;
            if (x.state.reboundConfirmed && !x.state.blockedByPriorRunUp) return 1.5;
            return Number(x.state.reboundPctFromLow || 0) * 0.1;
        };
        const diff = rank(b) - rank(a);
        if (diff !== 0) return diff;
        return Number(b.state.reboundPctFromLow || 0) - Number(a.state.reboundPctFromLow || 0);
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
        staleCloseCount,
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

    const rawNetUsd = calcRealisticNetPnlUsd(entryPrice, livePrice);
    const netUsd = Number(rawNetUsd.toFixed(2));
    const netPct = Number(((netUsd / NOTIONAL_USD) * 100).toFixed(2));
    const tKey = lockedPos.tradeKey || makeTradeKey(sym, lockedPos.entryTimeLabel);

    if (!dayState.coins[sym]) {
        dayState.coins[sym] = createDefaultCoinState();
    }
    dayState.coins[sym] = {
        ...dayState.coins[sym],
        entered: true,
        tradeNumber: lockedPos.tradeNumber || 1,
        tradeKey: tKey,
        entryPrice,
        entryTimeLabel: lockedPos.entryTimeLabel || nowLabel,
        exitPrice: Number(livePrice.toFixed(8)),
        exitTimeLabel: nowLabel,
        closedReason: 'MANUAL_CLOSE',
        closedPnlUsd: netUsd,
        closedPnlPct: netPct,
        lockedMaxProfitUsd: Math.max(Number(dayState.coins[sym].lockedMaxProfitUsd) || 0, netUsd),
        lockedMaxProfitPct: Math.max(Number(dayState.coins[sym].lockedMaxProfitPct) || 0, netPct)
    };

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

    dayState.activeSymbol = null;
    dayState.lockedActivePosition = null;

    let closedCount = 0;
    let tpCount = 0;
    let lockedProfitCount = 0;
    let manualCloseCount = 0;
    let staleCloseCount = 0;
    let slCount = 0;
    let lockedOrProfitClosedUsd = 0;
    let totalNowUsd = 0;

    for (const item of dayState.tradesLog) {
        const pnlUsd = Number(item.pnlUsd) || 0;
        totalNowUsd += pnlUsd;
        if (item.status === 'CLOSED') {
            closedCount += 1;
            if (item.closedReason === 'TP_30' || pnlUsd >= 30) {
                tpCount += 1;
                lockedOrProfitClosedUsd += pnlUsd;
            } else if (item.closedReason === 'LOCKED_PROFIT') {
                lockedProfitCount += 1;
                lockedOrProfitClosedUsd += pnlUsd;
            } else if (item.closedReason === 'MANUAL_CLOSE') {
                manualCloseCount += 1;
                if (pnlUsd > 0) lockedOrProfitClosedUsd += pnlUsd;
            } else if (item.closedReason === 'STOP_LOSS') {
                slCount += 1;
            } else if (item.closedReason === 'STALE_CLOSE') {
                staleCloseCount += 1;
            }
        }
    }

    dayState.summary = {
        ...dayState.summary,
        activeSymbol: null,
        enteredCount: dayState.tradesLog.length,
        closedCount,
        tpCount,
        lockedProfitCount,
        manualCloseCount,
        staleCloseCount,
        slCount,
        lockedOrProfitClosedUsd: Number(lockedOrProfitClosedUsd.toFixed(2)),
        totalNowUsd: Number(totalNowUsd.toFixed(2)),
        lastUpdatedAt: new Date().toISOString()
    };

    persistStateToDisk(dayState);
    return { ok: true, closedSymbol: sym, pnlUsd: netUsd, summary: dayState.summary, tradesLog: dayState.tradesLog };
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

    return {
        sym,
        dayOpenPrice,
        dayHighPrice: Number.isFinite(dayHighPrice) ? dayHighPrice : currPrice,
        dayLowPrice: Number.isFinite(dayLowPrice) ? dayLowPrice : currPrice,
        currPrice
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
        evaluateBottomReboundRealisticSim(snapshots);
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
        mode: 'BOTTOM_REBOUND_REAL_FEEL_SIM',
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
    if (!result.ok) {
        return res.status(400).json(result);
    }
    await runServerScan();
    res.json({
        ok: true,
        closedSymbol: result.closedSymbol,
        pnlUsd: result.pnlUsd,
        summary: dayState.summary,
        tradesLog: dayState.tradesLog,
        rows: dayState.rows
    });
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
    <title>سيرفر البوت (200 عملة) • شراء من القاع • محاكاة واقعية مع خسارة حقيقية</title>
    <script src="https://cdn.tailwindcss.com"></script>
    <link href="https://fonts.googleapis.com/css2?family=Tajawal:wght@400;700;900&display=swap" rel="stylesheet">
    <style>body { font-family: 'Tajawal', sans-serif; background: #0b0e11; color: #eaecef; }</style>
</head>
<body class="min-h-screen p-2.5 sm:p-6">
    <div class="max-w-5xl mx-auto bg-[#181a20] border border-[#2b313a] rounded-2xl p-3.5 sm:p-6 shadow-xl">
        <div class="flex items-start justify-between gap-2 mb-4">
            <div>
                <h1 class="text-sm sm:text-lg font-black text-white">🖥️ سيرفر البوت (200 عملة) • شراء من القاع • محاكاة كأنها حقيقية</h1>
                <p id="server-meta" class="text-[11px] text-gray-400 mt-0.5">رسوم 0.10% + انزلاق 0.15% • وقف خسارة -0.8% • تأمين ربح عند +1.2% • ركود 120د</p>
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
                <div id="m-locked" class="text-sm font-mono font-black text-sky-400 mt-1">$0.00</div>
            </div>
            <div class="bg-[#0b0e11] border border-[#2b313a] rounded-xl p-2.5">
                <div class="text-[10px] text-gray-400">صافي المحفظة الآن</div>
                <div id="m-now" class="text-sm font-mono font-black text-yellow-400 mt-1">$0.00</div>
            </div>
        </div>

        <div class="mb-6">
            <h2 class="text-xs sm:text-sm font-black text-yellow-400 mb-2">📜 سجل الصفقات المباشرة المنفذة</h2>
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
                            <tr><td colspan="6" class="py-4 text-center text-gray-500">لا توجد صفقات مباشرة منفذة اليوم حتى الآن.</td></tr>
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
                                <th class="py-2 px-1.5 sm:px-2">القاع والارتداد</th>
                                <th class="py-2 px-1.5 sm:px-2">حركة اليوم</th>
                                <th class="py-2 px-1.5 sm:px-2">حالة البوت</th>
                                <th class="py-2 px-1.5 sm:px-2">أعلى صافي</th>
                                <th class="py-2 px-1.5 sm:px-2">الصافي الآن</th>
                            </tr>
                        </thead>
                        <tbody id="tbl-body" class="divide-y divide-[#2b313a]/60 font-mono"></tbody>
                    </table>
                </div>
            </div>
        </div>
    </div>

    <script>
        const LOCAL_LOG_KEY = 'bitsami_local_trades_log_v12';

        const getTodayUtcKey = () => new Date().toISOString().slice(0, 10);

        const makeLocalTradeKey = (t) => {
            if (t && t.tradeKey) return String(t.tradeKey);
            return String((t && t.sym) || 'SYM') + '_' + String((t && t.entryTimeLabel) || 'LIVE');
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
                const valUsd = Number(item.pnlUsd);
                const cleanUsd = Number.isFinite(valUsd) ? valUsd : 0;
                const isTp = item.closedReason === 'TP_30' || cleanUsd >= 30;
                map.set(key, {
                    ...item,
                    tradeKey: key,
                    status: item.status === 'CLOSED' || isTp ? 'CLOSED' : 'OPEN',
                    closedReason: isTp ? 'TP_30' : (item.closedReason || null),
                    pnlUsd: isTp ? Math.max(30, cleanUsd) : cleanUsd
                });
            }

            for (const item of (Array.isArray(serverLog) ? serverLog : [])) {
                if (!item || !item.sym) continue;
                const key = makeLocalTradeKey(item);
                const valUsd = Number(item.pnlUsd);
                const cleanUsd = Number.isFinite(valUsd) ? valUsd : 0;
                const prev = map.get(key);

                if (prev && prev.status === 'CLOSED') {
                    const fixedClosedUsd = (
                        prev.closedReason === 'MANUAL_CLOSE' || item.closedReason === 'MANUAL_CLOSE' ||
                        prev.closedReason === 'STALE_CLOSE' || item.closedReason === 'STALE_CLOSE' ||
                        prev.closedReason === 'STOP_LOSS' || item.closedReason === 'STOP_LOSS'
                    )
                        ? cleanUsd
                        : Math.max(Number(prev.pnlUsd) || 0, cleanUsd);
                    const isTp = prev.closedReason === 'TP_30' || item.closedReason === 'TP_30' || fixedClosedUsd >= 30;
                    map.set(key, {
                        ...prev,
                        status: 'CLOSED',
                        closedReason: item.closedReason || prev.closedReason || (isTp ? 'TP_30' : 'LOCKED_PROFIT'),
                        exitPrice: item.exitPrice || prev.exitPrice,
                        exitTimeLabel: item.exitTimeLabel || prev.exitTimeLabel,
                        pnlUsd: isTp ? Math.max(30, fixedClosedUsd) : fixedClosedUsd
                    });
                } else if (prev) {
                    const isClosedNow = item.status === 'CLOSED' || item.closedReason === 'TP_30' || cleanUsd >= 30;
                    const mergedUsd = isClosedNow && (
                        item.closedReason === 'MANUAL_CLOSE' || item.closedReason === 'STALE_CLOSE' || item.closedReason === 'STOP_LOSS'
                    )
                        ? cleanUsd
                        : Math.max(Number(prev.pnlUsd) || 0, cleanUsd);
                    const isTp = item.closedReason === 'TP_30' || mergedUsd >= 30;
                    map.set(key, {
                        ...prev,
                        ...item,
                        tradeKey: key,
                        status: isClosedNow ? 'CLOSED' : 'OPEN',
                        closedReason: isTp ? 'TP_30' : (item.closedReason || prev.closedReason || null),
                        pnlUsd: isTp ? Math.max(30, mergedUsd) : mergedUsd
                    });
                } else {
                    const isClosedNow = item.status === 'CLOSED' || item.closedReason === 'TP_30' || cleanUsd >= 30;
                    const isTp = item.closedReason === 'TP_30' || cleanUsd >= 30;
                    map.set(key, {
                        ...item,
                        tradeKey: key,
                        status: isClosedNow ? 'CLOSED' : 'OPEN',
                        closedReason: isTp ? 'TP_30' : (item.closedReason || null),
                        pnlUsd: isTp ? Math.max(30, cleanUsd) : cleanUsd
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
            const n = Number(v);
            if (!Number.isFinite(n)) return '$0.00';
            return (n >= 0 ? '+$' : '-$') + Math.abs(n).toFixed(2);
        };
        const usdColorClass = (v) => {
            const n = Number(v) || 0;
            if (n > 0) return 'text-emerald-400';
            if (n < 0) return 'text-rose-400';
            return 'text-gray-300';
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
        const fmtDuration = (openedAtMs) => {
            const ms = Date.now() - (Number(openedAtMs) || Date.now());
            if (!Number.isFinite(ms) || ms < 0) return '0د';
            const totalMin = Math.floor(ms / 60000);
            if (totalMin < 60) return totalMin + 'د';
            const hrs = Math.floor(totalMin / 60);
            const mins = totalMin % 60;
            return hrs + 'س ' + mins + 'د';
        };

        function renderTradesLog(tradesLog) {
            const tbody = document.getElementById('trades-log-body');
            if (!Array.isArray(tradesLog) || !tradesLog.length) {
                tbody.innerHTML = '<tr><td colspan="6" class="py-4 text-center text-gray-500">لا توجد صفقات مباشرة منفذة اليوم حتى الآن.</td></tr>';
                return;
            }

            tbody.innerHTML = tradesLog.map(t => {
                const pnlUsd = Number(t.pnlUsd) || 0;
                const isClosed = t.status === 'CLOSED' || t.closedReason === 'TP_30' || pnlUsd >= 30;
                const entryInfo = '<div>' + fmtPrice(t.entryPrice) + '</div><div class="text-[9px] text-gray-400">' + (t.entryTimeLabel || '--') + '</div>';
                const exitInfo = isClosed
                    ? '<div>' + fmtPrice(t.exitPrice || t.entryPrice) + '</div><div class="text-[9px] text-gray-400">' + (t.exitTimeLabel || 'مغلقة') + '</div>'
                    : '<div class="text-amber-400">مقفلة للمتابعة</div><div class="text-[9px] text-gray-400">مدة: ' + fmtDuration(t.openedAtMs) + '</div>';

                let reasonBadge = '<span class="bg-amber-500/15 text-amber-300 border border-amber-500/40 px-1.5 py-0.5 rounded font-bold">🔒 متابعة مقفلة</span>';
                if (t.closedReason === 'TP_30' || pnlUsd >= 30) {
                    reasonBadge = '<span class="bg-emerald-500/15 text-emerald-300 border border-emerald-500/40 px-1.5 py-0.5 rounded font-bold">🏆 هدف +$30 فأعلى</span>';
                } else if (t.closedReason === 'LOCKED_PROFIT') {
                    reasonBadge = '<span class="bg-sky-500/15 text-sky-300 border border-sky-500/40 px-1.5 py-0.5 rounded font-bold">🛡️ تأمين الربح</span>';
                } else if (t.closedReason === 'STOP_LOSS') {
                    reasonBadge = '<span class="bg-rose-500/15 text-rose-300 border border-rose-500/40 px-1.5 py-0.5 rounded font-bold">🛑 وقف خسارة</span>';
                } else if (t.closedReason === 'MANUAL_CLOSE') {
                    reasonBadge = '<span class="bg-purple-500/15 text-purple-300 border border-purple-500/40 px-1.5 py-0.5 rounded font-bold">✋ إغلاق يدوي</span>';
                } else if (t.closedReason === 'STALE_CLOSE') {
                    reasonBadge = '<span class="bg-slate-500/20 text-slate-300 border border-slate-500/40 px-1.5 py-0.5 rounded font-bold">⏳ ركود 120د</span>';
                }

                return '<tr class="hover:bg-[#181a20]/60">' +
                    '<td class="py-2 px-1.5 sm:px-2 font-bold text-white">#' + t.tradeNumber + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 font-bold text-yellow-300">' + t.label + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap">' + entryInfo + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap">' + exitInfo + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap">' + reasonBadge + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap font-bold ' + usdColorClass(pnlUsd) + '">' + fmtUsd(pnlUsd) + '</td>' +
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
            const lockedClosedSum = closedList.reduce((acc, t) => acc + (Number(t.pnlUsd) || 0), 0);
            const totalNowSum = mergedLog.reduce((acc, t) => acc + (Number(t.pnlUsd) || 0), 0);

            const s = (data && data.summary) ? data.summary : {};
            const d = (data && data.diagnostics) ? data.diagnostics : {};
            const cfg = (data && data.config) ? data.config : {};
            const rows = (data && Array.isArray(data.rows)) ? data.rows : [];
            const activeSym = s.activeSymbol || (data && data.activeSymbol) || null;
            const lockedPos = (data && data.lockedActivePosition) ? data.lockedActivePosition : null;
            const reboundMin = Number(cfg.reboundAboveLowPct) || 1.0;
            const maxCap = Number(cfg.maxPriorRunUpPct) || 6.0;
            const slPct = Number(cfg.stopLossPct) || -0.8;

            const slotTextEl = document.getElementById('active-slot-text');
            const manualBtnEl = document.getElementById('manual-close-btn');

            if (activeSym) {
                const durLabel = lockedPos && lockedPos.openedAtMs ? ' • المدة: ' + fmtDuration(lockedPos.openedAtMs) : '';
                slotTextEl.innerText = '🔒 متابعة مقفلة على: ' + activeSym + durLabel + ' — هدف +$30 أو تأمين ربح أو وقف ' + slPct + '% أو ركود 120د';
                manualBtnEl.classList.remove('hidden');
            } else {
                slotTextEl.innerText = '🟢 مراقبة قيعان وارتداد لـ ' + (rows.length || d.snapshotsCount || 0) + ' عملة (ارتداد ≥ +' + reboundMin.toFixed(1) + '% • سقف ≤ +' + maxCap.toFixed(1) + '%)';
                manualBtnEl.classList.add('hidden');
            }

            const lockedVal = mergedLog.length ? lockedClosedSum : (Number(s.lockedOrProfitClosedUsd) || 0);
            const nowVal = mergedLog.length ? totalNowSum : (Number(s.totalNowUsd) || 0);

            document.getElementById('m-entered').innerText = String(Math.max(Number(s.enteredCount || 0), mergedLog.length));
            document.getElementById('m-tp').innerText = String(Math.max(Number(s.tpCount || 0), tpList.length));

            const lockedEl = document.getElementById('m-locked');
            lockedEl.innerText = fmtUsd(lockedVal);
            lockedEl.className = 'text-sm font-mono font-black mt-1 ' + usdColorClass(lockedVal);

            const nowEl = document.getElementById('m-now');
            nowEl.innerText = fmtUsd(nowVal);
            nowEl.className = 'text-sm font-mono font-black mt-1 ' + usdColorClass(nowVal);

            renderTradesLog(mergedLog);

            if (!data || !data.ok) return;

            const tbody = document.getElementById('tbl-body');
            tbody.innerHTML = rows.map(row => {
                const st = row.state || {};
                const lowInfo = st.trackedLowPrice
                    ? '<div class="' + (st.reboundConfirmed ? 'text-emerald-400 font-bold' : 'text-sky-300') + '">ارتداد ' + fmtPct(st.reboundPctFromLow) + '</div><div class="text-[9px] text-gray-400">قاع: ' + fmtPrice(st.trackedLowPrice) + '</div>'
                    : '<span class="text-gray-500">--</span>';

                let badge = '<span class="text-gray-500">مراقبة القاع</span>';
                if (st.closedReason === 'TP_30' || Number(row.nowUsd || 0) >= 30) {
                    badge = '<span class="bg-emerald-500/15 text-emerald-300 border border-emerald-500/40 px-1.5 py-0.5 rounded font-bold">🏆 #' + st.tradeNumber + ' +$' + Math.max(30, Number(row.nowUsd || 0)).toFixed(2) + '</span>';
                } else if (st.closedReason === 'LOCKED_PROFIT') {
                    badge = '<span class="bg-sky-500/15 text-sky-300 border border-sky-500/40 px-1.5 py-0.5 rounded font-bold">🛡️ #' + st.tradeNumber + ' مؤمّن</span>';
                } else if (st.closedReason === 'STOP_LOSS') {
                    badge = '<span class="bg-rose-500/15 text-rose-300 border border-rose-500/40 px-1.5 py-0.5 rounded font-bold">🛑 #' + st.tradeNumber + ' وقف</span>';
                } else if (st.closedReason === 'MANUAL_CLOSE') {
                    badge = '<span class="bg-purple-500/15 text-purple-300 border border-purple-500/40 px-1.5 py-0.5 rounded font-bold">✋ #' + st.tradeNumber + ' يدوي</span>';
                } else if (st.closedReason === 'STALE_CLOSE') {
                    badge = '<span class="bg-slate-500/20 text-slate-300 border border-slate-500/40 px-1.5 py-0.5 rounded font-bold">⏳ #' + st.tradeNumber + ' ركود</span>';
                } else if (st.entered) {
                    badge = '<span class="bg-amber-500/15 text-amber-300 border border-amber-500/40 px-1.5 py-0.5 rounded font-bold">🔒 #' + st.tradeNumber + ' مقفلة</span>';
                } else if (st.blockedByPriorRunUp) {
                    badge = '<span class="bg-rose-500/15 text-rose-300 border border-rose-500/40 px-1.5 py-0.5 rounded">⛔ صعود سابق</span>';
                } else if (st.reboundConfirmed) {
                    badge = '<span class="bg-emerald-500/15 text-emerald-300 border border-emerald-500/40 px-1.5 py-0.5 rounded font-bold">🚀 ارتداد مؤكد</span>';
                }

                const nowUsd = Number(row.nowUsd) || 0;

                return '<tr class="hover:bg-[#181a20]/60">' +
                    '<td class="py-2 px-1.5 sm:px-2"><div class="font-bold text-white">' + row.label + '</div><div class="text-[9px] text-gray-400">' + fmtPrice(row.currPrice) + '</div></td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap">' + lowInfo + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap"><div class="text-emerald-400">أعلى: ' + fmtPct(row.highPctFromOpen) + '</div><div class="text-[9px] text-gray-400">الآن: ' + fmtPct(row.currPctFromOpen) + '</div></td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap">' + badge + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap font-bold ' + usdColorClass(st.lockedMaxProfitUsd || 0) + '">' + fmtUsd(st.lockedMaxProfitUsd || 0) + '</td>' +
                    '<td class="py-2 px-1.5 sm:px-2 whitespace-nowrap font-bold ' + usdColorClass(nowUsd) + '">' + fmtUsd(nowUsd) + '</td>' +
                '</tr>';
            }).join('');
        }

        async function closeManual() {
            const todayKey = getTodayUtcKey();
            writeLocalLogForToday(todayKey, []);
            await fetch('/api/close-manual', { method: 'POST' });
            await loadStatus();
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
