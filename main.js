// Linea Connector — Electron Main Process
const { app, BrowserWindow, ipcMain, dialog, safeStorage, Tray, Menu, nativeImage, shell } = require('electron');
const path = require('path');
const fs = require('fs');
const os = require('os');
const io = require('socket.io-client');
const { autoUpdater } = require('electron-updater');
const { UsiEngine } = require('./usi-engine');
const { MatchSession } = require('./match-session');
const { openBook } = require('./book');
const { PrecedentsManager } = require('./precedents');

const CURRENT_VERSION = `v${require('./package.json').version}`;
// 設定の正規化・エンジン登録簿(v2)・レガシー移行は config-schema.js に集約
const {
  DEFAULT_SERVER_URL,
  LEGACY_PRODUCT_KEY,
  LEGACY_PRODUCT_TITLE,
  ENGINE_MODE_ON_DEMAND,
  getEngineMode,
  normalizeConfig,
  normalizePathForCompare,
  stableEngineOptions,
} = require('./config-schema');
const ENGINE_IDLE_SHUTDOWN_DELAY_MS = 3000;
const UPDATE_CHECK_INITIAL_DELAY_MS = 5 * 1000;
const UPDATE_CHECK_INTERVAL_MS = 6 * 60 * 60 * 1000;
const UPDATE_IDLE_INSTALL_DELAY_MS = 30 * 60 * 1000;
const UPDATE_IDLE_INSTALL_POLL_MS = 60 * 1000;

let updateInitialCheckTimer = null;
let updatePeriodicCheckTimer = null;
let updateCheckInFlight = null;
let updateIdleInstallTimer = null;
let updateReadyToInstall = false;
let updateReadyVersion = null;
let lastActivityAt = Date.now();

function sanitizeDeviceMeta(value, fallback, maxLength) {
  const cleaned = String(value || '')
    .replace(/[\r\n\x00-\x1f\x7f<>]/g, '')
    .trim();
  return (cleaned || fallback).slice(0, maxLength);
}

function getConnectorIdentity() {
  return {
    deviceId: currentConfig?.deviceId,
    capabilities: {
      connectorMatchV1: true,
      matchEngineRecovery: true,
      batchLoopV2: true,
      precedentsV1: true,
    },
    protocolVersion: 1,
    deviceName: sanitizeDeviceMeta(os.hostname(), 'Windows PC', 64),
    platform: sanitizeDeviceMeta(`${os.type()} ${os.arch()}`, 'Windows', 32),
    version: CURRENT_VERSION,
  };
}

function configsDiffer(a, b) {
  return JSON.stringify(a || null) !== JSON.stringify(b || null);
}

function isOnDemandEngineMode(config = currentConfig) {
  return getEngineMode(config) === ENGINE_MODE_ON_DEMAND;
}

function buildStatus(connected = !!socket?.connected, engineRunning = !!(engine && engine.running)) {
  return {
    connected,
    engineRunning,
    engineMode: getEngineMode(currentConfig),
    // ★状態パネル用(v6.7.0〜): 解析中/バッチ進捗/直近のNPS・深さ・評価値
    analyzing: isAnalyzing,
    matchActive: matchSession.busy,
    batch: batchActive && batchJobTotal > 0
      ? { done: batchJobDone, total: batchJobTotal, secondsPerMove: batchSecondsPerMove }
      : null,
    live: liveInfo,
  };
}

// --- 設定ファイル ---
// Electron標準の userData (%APPDATA%\linea-connector) を使用
// LINEA_CONNECTOR_CONFIG_DIR はE2Eテスト・サポート診断用の上書き
function getConfigPath() {
  const dir = process.env.LINEA_CONNECTOR_CONFIG_DIR || app.getPath('userData');
  return path.join(dir, 'config.json');
}

// app.whenReady() 後に初期化するため遅延
let CONFIG_PATH;
let precedentsManager = null;
let lastSyncedPrecedentsKey = '';

function sendPrecedentsStatus(status) {
  const payload = status || (precedentsManager ? precedentsManager.getStatus() : null);
  if (payload && mainWindow && !mainWindow.isDestroyed()) {
    mainWindow.webContents.send('precedents-status', payload);
  }
}

function initPrecedentsManager() {
  if (precedentsManager) return precedentsManager;
  const baseDir = path.join(path.dirname(CONFIG_PATH), 'precedents');
  precedentsManager = new PrecedentsManager({
    baseDir,
    isEngineBusy: () => isAnalyzing || batchActive || matchSession.busy,
    log,
    onStatusChange: (st) => {
      sendPrecedentsStatus(st);
      const syncKey = `${st.ready}:${st.scanning}:${st.downloading}:${st.revision}`;
      if (syncKey !== lastSyncedPrecedentsKey) {
        lastSyncedPrecedentsKey = syncKey;
        emitEngineSettings();
      }
    },
  });
  const cfg = loadConfig() || {};
  void precedentsManager.init(cfg);
  return precedentsManager;
}

// 旧フォルダ → 新フォルダ (linea-connector) へ移行
function migrateOldConfig() {
  const legacyDirs = [`${LEGACY_PRODUCT_KEY}-connector`, `${LEGACY_PRODUCT_TITLE}Connector`];
  for (const dirName of legacyDirs) {
    const oldDir = path.join(process.env.APPDATA || '', dirName);
    const oldFile = path.join(oldDir, 'config.json');
    if (fs.existsSync(oldFile) && !fs.existsSync(CONFIG_PATH)) {
      try {
        fs.copyFileSync(oldFile, CONFIG_PATH);
        fs.rmSync(oldDir, { recursive: true, force: true });
        log('旧設定を移行しました');
      } catch (e) { /* 移行失敗は無視 */ }
    } else if (fs.existsSync(oldDir) && fs.existsSync(CONFIG_PATH)) {
      // 両方あれば旧フォルダだけ削除
      try { fs.rmSync(oldDir, { recursive: true, force: true }); } catch (e) { /* */ }
    }
  }
}

// --- APIキーの保存時暗号化(v6.6.0〜) ---
// サーバーは接続時に平文キーを受け取り sha256 で照合するため、手元には送信できる形の
// 秘密が必要（ハッシュ保存は認証に使えず不可）。代わりに OS ユーザー資格情報に紐づく
// safeStorage(Windows DPAPI)でディスク上だけ暗号化する。ファイル単体の持ち出し
// （バックアップ・クラウド同期・サポートへの config.json 添付）でキーが漏れなくなる。
// ShogiHome の CSA パスワード保存と同じ方式。メモリ上の config は平文 apiKey を保持する。

function encryptConfigForStore(config) {
  const { apiKey, apiKeyEnc, apiKeyDecryptFailed, ...rest } = config || {};
  if (!apiKey) {
    // キー未設定/復号失敗中: 既存の暗号文は温存する(元のOSユーザーへ戻せば復号できる)
    return apiKeyEnc ? { ...rest, apiKeyEnc } : rest;
  }
  try {
    if (safeStorage.isEncryptionAvailable()) {
      return { ...rest, apiKeyEnc: safeStorage.encryptString(apiKey).toString('base64') };
    }
  } catch (e) { /* 暗号化不可なら平文へフォールバック */ }
  return { ...rest, apiKey };
}

function decryptStoredConfig(parsed) {
  if (!parsed || typeof parsed !== 'object') return parsed;
  if (parsed.apiKey || !parsed.apiKeyEnc) return parsed;
  try {
    const apiKey = safeStorage.decryptString(Buffer.from(String(parsed.apiKeyEnc), 'base64'));
    return { ...parsed, apiKey };
  } catch (e) {
    // OSユーザーの変更・プロファイル破損など。設定画面から再入力してもらう
    log(`⚠ APIキーを復号できませんでした(${e.message})。設定画面で新しいキーを貼り付けてください`);
    return { ...parsed, apiKey: '', apiKeyDecryptFailed: true };
  }
}

// 書き戻し判定用: 暗号文は同じ平文でも毎回変わる(DPAPI)ため、キー系を除いて比較する
function stripKeyFields(config) {
  const { apiKey, apiKeyEnc, apiKeyDecryptFailed, ...rest } = config || {};
  return rest;
}

function loadConfig() {
  try {
    if (fs.existsSync(CONFIG_PATH)) {
      const parsed = JSON.parse(fs.readFileSync(CONFIG_PATH, 'utf-8'));
      const normalized = normalizeConfig(decryptStoredConfig(parsed));
      const storedForm = encryptConfigForStore(normalized);
      // 旧形式の平文キーが残っていれば暗号化保存へ即移行する
      const hasLegacyPlaintextKey = typeof parsed.apiKey === 'string' && parsed.apiKey && !!storedForm.apiKeyEnc;
      if (hasLegacyPlaintextKey || configsDiffer(stripKeyFields(parsed), stripKeyFields(storedForm))) {
        fs.writeFileSync(CONFIG_PATH, JSON.stringify(storedForm, null, 2));
        log('設定ファイルを最新形式へ移行しました');
      }
      return normalized;
    }
  } catch (e) {
    log(`設定読み込みエラー: ${e.message}`);
  }
  return null;
}

function saveConfig(config) {
  fs.writeFileSync(CONFIG_PATH, JSON.stringify(encryptConfigForStore(normalizeConfig(config)), null, 2));
}

// --- ログ送信 ---
let mainWindow = null;

function log(msg) {
  const timestamp = new Date().toLocaleTimeString('ja-JP', { hour12: false });
  const entry = `${timestamp}  ${msg}`;
  console.log(entry);
  if (mainWindow && !mainWindow.isDestroyed()) {
    mainWindow.webContents.send('log-message', entry);
  }
}

function sendStatus(status) {
  if (mainWindow && !mainWindow.isDestroyed()) {
    mainWindow.webContents.send('status-update', status);
  }
  updateTrayTooltip(status);
}

// ★設定同期(v6.7.0〜): Webからの切替(EngineUri/BookUri/UseBook/オプション)を
//   renderer のフォームへ即時反映する。古いドラフトでの「設定を保存」による巻き戻り防止
function sendConfigUpdated() {
  if (mainWindow && !mainWindow.isDestroyed()) {
    mainWindow.webContents.send('config-updated', loadConfig());
  }
}

// ★対話解析のライブ情報(multipv 1 のみ・1秒スロットリングで renderer へ)
const LIVE_STATUS_PUSH_MS = 1000;
let liveInfo = null; // { nps, depth, seldepth, scoreCP, scoreMate, turn } | null
let lastLiveStatusPushAt = 0;

function noteLiveInfo(parsed) {
  const prev = liveInfo || {};
  const hasScore = parsed.scoreCP !== undefined || parsed.scoreMate !== undefined;
  liveInfo = {
    nps: parsed.nps !== undefined ? parsed.nps : prev.nps,
    depth: parsed.depth !== undefined ? parsed.depth : prev.depth,
    seldepth: parsed.seldepth !== undefined ? parsed.seldepth : prev.seldepth,
    scoreCP: hasScore ? parsed.scoreCP : prev.scoreCP,
    scoreMate: hasScore ? parsed.scoreMate : prev.scoreMate,
    turn: lastTurn,
  };
  const now = Date.now();
  if (now - lastLiveStatusPushAt >= LIVE_STATUS_PUSH_MS) {
    lastLiveStatusPushAt = now;
    sendStatus(buildStatus());
  }
}

function clearLiveInfo() {
  liveInfo = null;
}

// --- Socket.io + Engine ---
let socket = null;
let engine = null;               // UsiEngine | null
let engineStartPromise = null;
let isAnalyzing = false;         // ブラウザ意図としての対話解析中フラグ
let analysisGeneration = 0;      // 同一局面の再要求も含め、古い非同期処理の再開を防ぐ
let lastSfen = null;
let lastTurn = null;
let currentConfig = null;
let engineIdleShutdownTimer = null;

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

// ★バックグラウンド全解析バッチ（サーバー主導・Connector は無状態）
let batchQueue = []; // { jobId, sfen }[]
let batchSecondsPerMove = 3;
let batchActive = false;
let batchLoopPromise = Promise.resolve();
// ジョブ全体の進捗（サーバーが analyze_batch に載せてくる doneCount/totalCount が正）。
// jobId が変わったらリセットする。
let batchJobId = null;
let batchJobDone = 0;
let batchJobTotal = 0;
// analyze_stop で止められたジョブ。preempted 再キュー時の復活を防ぐ。
const stoppedBatchJobs = new Set();

const matchSession = new MatchSession({
  engine: () => engine,
  deviceId: () => currentConfig?.deviceId,
  emit: (event, data) => { if (socket?.connected) socket.emit(event, data); },
  status: () => sendStatus(buildStatus()),
  drain: async () => {
    analysisGeneration++;
    isAnalyzing = false;
    lastSfen = null;
    lastTurn = null;
    batchQueue = [];
    clearEngineIdleShutdown();
    clearLiveInfo();
    pendingInfoByMultipv.clear();
    if (engineStartPromise) await engineStartPromise;
    engine?.stop({ discardSearch: true });
    await batchLoopPromise;
    await engine?.stopAndWait();
  },
  prepare: async (uri, overrides) => {
    const entry = currentConfig?.engines?.[uri];
    if (!entry) throw new Error('登録したエンジンが見つかりません');
    const matchConfig = normalizeConfig({ ...currentConfig, defaultEngineUri: uri,
      enginePath: entry.path, evalPath: entry.evalPath, engineOptions: { ...entry.options, ...overrides } });
    if (engineStartPromise) await engineStartPromise;
    if (!await startEngine(matchConfig)) throw new Error('エンジンを起動できませんでした');
    return engine;
  },
  // The temporary engine is discarded, so no match option can leak into the
  // next analysis. The saved configuration is untouched and lazily relaunched.
  restore: async () => { await stopEngineProcess(); },
});

function rejectWhileMatching(ack) {
  if (!matchSession.busy) return false;
  if (typeof ack === 'function') ack({ ok: false, error: 'Connector対局中です' });
  return true;
}

// ★バッチ全解析中は MultiPV=1 を強制(v6.7.0〜)。バッチ結果は multipv1 しか使わないため、
//   設定 MultiPV のまま探索すると同じ movetime で深さを損する。対話解析が割り込んだら
//   設定値へ戻し、バッチ再開時にまた 1 へ。readyok 待ちの変更も含む予約値で比較する。

async function ensureEngineMultiPV(target) {
  const t = Number(target);
  if (!engine || !engine.running || !Number.isFinite(t) || t < 1) return;
  if (Number(engine.engineOptions.MultiPV) === t) return;
  try {
    log(`[DIAG] MultiPV を ${t} へ切替 (バッチ/対話の使い分け)`);
    await engine.setOptions({ MultiPV: t });
  } catch (e) {
    log(`MultiPV切替エラー: ${e.message}`);
  }
}

function configuredMultiPV() {
  return Number(currentConfig?.engineOptions?.MultiPV) || 1;
}

function markActivity() {
  lastActivityAt = Date.now();
}

// --- 定跡 (やねうら王 .db) ---
let book = null;            // YaneBook | null
let bookLoadedPath = null;  // 現在開いているファイル(エラー時は 'error:'+path)
let bookLoadPromise = null;

async function ensureBook(config = currentConfig) {
  const bookPath = String(config?.bookPath || '');
  if (!bookPath) {
    if (book) await closeBook();
    bookLoadedPath = null;
    return null;
  }
  if (book && bookLoadedPath === bookPath) return book;
  if (bookLoadPromise) return bookLoadPromise;
  bookLoadPromise = (async () => {
    if (book) await closeBook();
    if (!fs.existsSync(bookPath)) {
      log(`定跡ファイルが見つかりません: ${bookPath}`);
      bookLoadedPath = `error:${bookPath}`;
      return null;
    }
    try {
      const opened = await openBook(bookPath);
      book = opened;
      bookLoadedPath = bookPath;
      log(`定跡を読み込みました: ${path.basename(bookPath)} (${opened.format === 'ybb' ? 'ybb・' : ''}${opened.mode === 'in-memory' ? `${opened.entryCount}局面` : '大容量モード'})`);
      return opened;
    } catch (e) {
      log(`定跡の読み込みに失敗: ${e.message}`);
      bookLoadedPath = `error:${bookPath}`;
      return null;
    }
  })();
  try {
    return await bookLoadPromise;
  } finally {
    bookLoadPromise = null;
  }
}

function closeBook() {
  const b = book;
  book = null;
  bookLoadedPath = null;
  return b ? b.close() : Promise.resolve();
}

function bookStatusForSync() {
  const bookPath = String(currentConfig?.bookPath || '');
  if (!bookPath) return { bookFile: null, bookStatus: null };
  // 表示名は登録簿の一意ラベル(user_book1.db 衝突時は親フォルダ付き)を優先
  const activeBook = currentConfig?.books?.[currentConfig.defaultBookUri];
  const bookFile = activeBook?.name || path.basename(bookPath);
  if (book && bookLoadedPath === bookPath) {
    return {
      bookFile,
      bookStatus: 'ok',
      bookMode: book.mode,
      bookEntries: book.mode === 'in-memory' ? book.entryCount : undefined,
    };
  }
  if (bookLoadedPath === `error:${bookPath}`) {
    return { bookFile, bookStatus: 'error' };
  }
  return { bookFile, bookStatus: 'loading' };
}

// ★エンジン自動再起動（クラッシュ時）: 1分間に最大3回まで
const ENGINE_RESTART_LIMIT = 3;
const ENGINE_RESTART_WINDOW_MS = 60 * 1000;
let engineRestartTimestamps = [];

// ★info行スロットリング: MultiPVごとに最新のみ150ms間隔で送信（NPS改善）
const INFO_THROTTLE_MS = 150;
const pendingInfoByMultipv = new Map(); // multipv -> payload
let infoFlushTimer = null;

// 定跡候補手を MultiPV 形式の解析行として送出する(ShogiHome usi.ts:204-220 と同じマッピング:
// multipv=順位・scoreCP←評価値・nodes←採用数)。既存の候補手UIがそのまま使われる。
// pv は定跡の連鎖で最大10手まで延長済み(v6.3.0〜)。
function emitBookMoves(sfen, turn, bookMoves) {
  if (!socket?.connected) return;
  const limit = Math.min(bookMoves.length, 10);
  log(`定跡ヒット: ${bookMoves.length}手 (${path.basename(currentConfig?.bookPath || '')})`);
  for (let i = 0; i < limit; i++) {
    const m = bookMoves[i];
    const pv = Array.isArray(m.pv) && m.pv.length > 0 ? m.pv : (m.usi2 ? [m.usi, m.usi2] : [m.usi]);
    const v2 = {
      multipv: i + 1,
      pv,
      currmove: m.usi,
      book: true,
    };
    if (typeof m.score === 'number') v2.scoreCP = Math.round(m.score);
    if (typeof m.depth === 'number') v2.depth = m.depth;
    if (typeof m.count === 'number') { v2.nodes = m.count; v2.bookCount = m.count; }
    // 旧クライアント互換の生info行(scoreが無い手は旧クライアントでは表示されない)
    const infoParts = ['info'];
    if (v2.depth !== undefined) infoParts.push(`depth ${v2.depth}`);
    if (v2.scoreCP !== undefined) infoParts.push(`score cp ${v2.scoreCP}`);
    infoParts.push(`multipv ${i + 1}`);
    if (v2.nodes !== undefined) infoParts.push(`nodes ${v2.nodes}`);
    infoParts.push(`pv ${pv.join(' ')}`);
    socket.emit('connector_analysis_update', { info: infoParts.join(' '), sfen, turn, v2 });
  }
}

function queueAnalysisUpdate(multipv, payload) {
  pendingInfoByMultipv.set(multipv, payload);
  if (infoFlushTimer) return;
  infoFlushTimer = setTimeout(() => {
    infoFlushTimer = null;
    if (!socket?.connected || matchSession.busy) { pendingInfoByMultipv.clear(); return; }
    for (const p of pendingInfoByMultipv.values()) {
      socket.emit('connector_analysis_update', p);
    }
    pendingInfoByMultipv.clear();
  }, INFO_THROTTLE_MS);
}

// カタログ行: uri+表示名のみ。パス・オプション値はローカル情報なので Web へ送らない
function catalogEntries(map) {
  return Object.values(map || {})
    .sort((a, b) => (a.createdAt || 0) - (b.createdAt || 0) || String(a.name).localeCompare(String(b.name)))
    .map((e) => ({ uri: e.uri, name: e.name }));
}

function emitEngineSettings() {
  if (currentConfig?.engineOptions && socket?.connected) {
    const activeEngine = currentConfig.engines?.[currentConfig.defaultEngineUri];
    socket.emit('connector_engine_settings', {
      ...getConnectorIdentity(),
      Threads: currentConfig.engineOptions.Threads,
      MultiPV: currentConfig.engineOptions.MultiPV,
      // 定跡設定(v6.1.0〜)。サーバーは素通し・旧クライアントは未知フィールドを無視する
      UseBook: !!currentConfig.useBook,
      // 使用中エンジンの表示名(v6.4.0〜・登録簿)。同じく未知フィールドとして無害
      ...(activeEngine?.name ? { engineName: activeEngine.name } : {}),
      // ★多エンジン化 Phase B(v6.5.0〜): 登録簿カタログ。ブラウザの詳細設定が
      //   エンジン/定跡セレクタを出すのに使う(無ければ旧Connectorとして非表示)
      activeEngineUri: currentConfig.defaultEngineUri || null,
      activeBookUri: currentConfig.defaultBookUri || null,
      // ★このPCの論理コア数(v6.7.0〜)。研究室のThreads選択肢の上限クランプ用(サーバー素通し)
      cpuCores: os.cpus().length,
      catalog: {
        engines: catalogEntries(currentConfig.engines),
        books: catalogEntries(currentConfig.books),
      },
      ...bookStatusForSync(),
      ...(precedentsManager ? { precedents: precedentsManager.getStatusForSync() } : {}),
    });
  }
}

function clearEngineIdleShutdown() {
  if (engineIdleShutdownTimer) {
    clearTimeout(engineIdleShutdownTimer);
    engineIdleShutdownTimer = null;
  }
}

function scheduleEngineIdleShutdown() {
  if (!isOnDemandEngineMode(currentConfig) || !engine) return;
  clearEngineIdleShutdown();
  engineIdleShutdownTimer = setTimeout(async () => {
    engineIdleShutdownTimer = null;
    if (!isOnDemandEngineMode(currentConfig) || isAnalyzing || batchActive || matchSession.busy || !engine) return;
    log('省メモリモード: エンジンを停止してメモリを解放します');
    await stopEngineProcess();
    sendStatus(buildStatus(!!socket?.connected, false));
  }, ENGINE_IDLE_SHUTDOWN_DELAY_MS);
}

function hasConnectionConfigChanged(prevConfig, nextConfig) {
  if (!prevConfig) return false;
  return (
    String(prevConfig.serverUrl || DEFAULT_SERVER_URL) !== String(nextConfig.serverUrl || DEFAULT_SERVER_URL) ||
    String(prevConfig.apiKey || '') !== String(nextConfig.apiKey || '')
  );
}

function hasEngineConfigChanged(prevConfig, nextConfig) {
  if (!prevConfig) return true;
  return (
    normalizePathForCompare(prevConfig.enginePath) !== normalizePathForCompare(nextConfig.enginePath) ||
    normalizePathForCompare(prevConfig.evalPath) !== normalizePathForCompare(nextConfig.evalPath) ||
    stableEngineOptions(prevConfig.engineOptions) !== stableEngineOptions(nextConfig.engineOptions)
  );
}

async function restartEngineWithConfig(config, reason) {
  const wasAnalyzing = isAnalyzing;
  const generation = analysisGeneration;
  if (reason) log(reason);
  isAnalyzing = false;
  const started = await startEngine(config);
  if (generation === analysisGeneration && !matchSession.busy && started && engine && wasAnalyzing && lastSfen) {
    isAnalyzing = true;
    log('解析を再開します');
    engine.analyze(lastSfen);
  }
  return started;
}

async function applyConfigUpdate(nextConfig, prevConfig) {
  if (matchSession.busy) return { applied: false, reason: 'match_busy' };
  currentConfig = nextConfig;

  // 定跡ファイルの変更はエンジンと独立に反映する(解除なら閉じる・変更なら開き直す)
  if (String(prevConfig?.bookPath || '') !== String(nextConfig.bookPath || '')) {
    void ensureBook(nextConfig).then(() => emitEngineSettings());
  }
  if (precedentsManager && precedentsManager.configure(nextConfig)) {
    void precedentsManager.rescan();
  }

  if (!socket) {
    return { applied: false, reason: 'not_connected' };
  }

  if (hasConnectionConfigChanged(prevConfig, nextConfig)) {
    log('接続設定の変更を反映します');
    disconnectFromServer();
    connectToServer(nextConfig);
    return { applied: true, restartedSocket: true };
  }

  const engineConfigChanged = hasEngineConfigChanged(prevConfig, nextConfig);
  const engineModeChanged = getEngineMode(prevConfig) !== getEngineMode(nextConfig);

  if (engineConfigChanged) {
    if (isOnDemandEngineMode(nextConfig) && !isAnalyzing && !batchActive) {
      if (engine) {
        log('設定を保存しました。省メモリモードのため、次回解析時に新しいエンジン設定で起動します');
        await stopEngineProcess();
        sendStatus(buildStatus(!!socket?.connected, false));
      } else {
        log('設定を保存しました。次回解析時に新しいエンジン設定で起動します');
      }
      emitEngineSettings();
      return { applied: true, deferredEngineStart: true };
    }

    await restartEngineWithConfig(nextConfig, '設定変更を反映するためエンジンを再起動します');
    emitEngineSettings();
    return { applied: true, restartedEngine: true };
  }

  if (engineModeChanged) {
    if (isOnDemandEngineMode(nextConfig)) {
      log('省メモリモードを有効にしました');
      scheduleEngineIdleShutdown();
    } else {
      log('常駐モードを有効にしました');
      clearEngineIdleShutdown();
      if (socket?.connected && !engine) {
        await startEngine(nextConfig);
      }
    }
    emitEngineSettings();
    sendStatus(buildStatus());
    return { applied: true, engineModeChanged: true };
  }

  log('設定を保存しました');
  emitEngineSettings();
  sendStatus(buildStatus());
  return { applied: true };
}

function connectToServer(config) {
  const normalizedConfig = normalizeConfig({ ...config, deviceId: currentConfig?.deviceId || config?.deviceId });
  if (config?.deviceId !== normalizedConfig.deviceId) saveConfig(normalizedConfig);
  currentConfig = normalizedConfig;
  const serverUrl = normalizedConfig.serverUrl;

  if (socket) {
    socket.disconnect();
    socket = null;
  }

  log('Linea Cloudに接続中...');
  sendStatus(buildStatus(false));

  socket = io(serverUrl, {
    auth: { type: 'connector', token: normalizedConfig.apiKey, ...getConnectorIdentity() }
  });
  const connection = socket;

  socket.on('connect', async () => {
    await matchSession.transition;
    if (socket !== connection || !connection.connected) return;
    log(`接続成功 (ID: ${socket.id})`);
    log(`[DIAG] エンジン状態: ${engine?.running ? 'running (PID: ' + engine.pid + ')' : 'stopped'}`);
    log(`[DIAG] 現在の設定: Threads=${currentConfig.engineOptions?.Threads || '未設定'}, MultiPV=${currentConfig.engineOptions?.MultiPV || '未設定'}, Mode=${getEngineMode(currentConfig)}`);
    socket.emit('connector_ready', getConnectorIdentity());
    sendStatus(buildStatus(true));
    if (isOnDemandEngineMode(currentConfig)) {
      log('省メモリモード: 解析開始時にエンジンを起動します');
    } else {
      startEngine(currentConfig);
    }
    // 定跡利用が有効なら事前に読み込んでおく(無効なら初回リクエスト時に遅延ロード)
    if (currentConfig.useBook && currentConfig.bookPath) {
      void ensureBook(currentConfig).then(() => emitEngineSettings());
    }
  });

  socket.on('connect_error', (err) => {
    log(`[DIAG] 接続エラー: ${err.message} (type: ${err.type || 'unknown'})`);
    sendStatus(buildStatus(false));
  });

  socket.on('disconnect', (reason) => {
    analysisGeneration++;
    isAnalyzing = false;
    pendingInfoByMultipv.clear();
    clearLiveInfo();
    void matchSession.disconnected().catch((error) => log(`対局終了処理: ${error.message}`));
    log(`[DIAG] 切断 (reason: ${reason}, engineRunning: ${!!engine?.running})`);
    // 再接続後はサーバーが残りから再バッチするのでローカルキューは破棄。
    // batchActive はループ自身に落とさせる（ここで消すと再接続時に二重ループになる）
    batchQueue = [];
    if (engine && !matchSession.busy) {
      engine.stop({ discardSearch: true });
      scheduleEngineIdleShutdown();
    }
    sendStatus(buildStatus(false));
    if (reason === 'io server disconnect') {
      log('[DIAG] サーバー側切断 → 手動再接続を試行');
      socket.connect();
    }
  });

  // ★診断: 再接続イベント
  socket.io.on('reconnect_attempt', (attempt) => {
    log(`[DIAG] 再接続試行 #${attempt}`);
  });
  socket.io.on('reconnect', (attempt) => {
    log(`[DIAG] 再接続成功 (${attempt}回目)`);
  });
  socket.io.on('reconnect_error', (err) => {
    log(`[DIAG] 再接続エラー: ${err.message}`);
  });

  // ★設定同期: ブラウザ接続時に現在のエンジン設定を返す
  socket.on('request_engine_settings', () => {
    markActivity();
    log(`[DIAG] ブラウザから設定リクエスト受信 → Threads=${currentConfig?.engineOptions?.Threads}, MultiPV=${currentConfig?.engineOptions?.MultiPV}`);
    emitEngineSettings();
  });

  socket.on('latency_probe', (ack) => { if (typeof ack === 'function') ack(); });

  // --- 前例（局面照合）RPC (v7.2.0〜) ---
  socket.on('connector:precedents_search', async (data, ack) => {
    if (typeof ack !== 'function') return;
    markActivity();
    if (!precedentsManager) {
      ack({ ok: false, error: 'NOT_READY' });
      return;
    }
    try {
      if (!precedentsManager.ready && precedentsManager.scanPromise) {
        await precedentsManager.scanPromise;
      }
      const res = await precedentsManager.searchPosition({
        sfen: data?.sfen,
        filter: data?.filter,
        excludeRecordId: data?.excludeRecordId,
      });
      ack(res);
    } catch (err) {
      ack({ ok: false, error: err?.message || 'SEARCH_FAILED' });
    }
  });

  socket.on('connector:precedents_load', async (data, ack) => {
    if (typeof ack !== 'function') return;
    markActivity();
    if (!precedentsManager) {
      ack({ ok: false, error: 'NOT_READY' });
      return;
    }
    try {
      if (!precedentsManager.ready && precedentsManager.scanPromise) {
        await precedentsManager.scanPromise;
      }
      const res = await precedentsManager.loadHit({ hitKey: data?.hitKey });
      ack(res);
    } catch (err) {
      ack({ ok: false, error: err?.message || 'LOAD_FAILED' });
    }
  });

  socket.on('connector:precedents_rescan', async (_data, ack) => {
    if (typeof _data === 'function') ack = _data;
    markActivity();
    if (!precedentsManager) {
      if (typeof ack === 'function') ack({ ok: false, error: 'NOT_READY' });
      return;
    }
    try {
      await precedentsManager.rescan();
      emitEngineSettings();
      if (typeof ack === 'function') ack({ ok: true, status: precedentsManager.getStatusForSync() });
    } catch (err) {
      if (typeof ack === 'function') ack({ ok: false, error: err?.message || 'RESCAN_FAILED' });
    }
  });
  socket.on('connector:superseded', () => {
    if (socket !== connection) return;
    log('同じ端末の新しい接続に引き継がれたため、この接続を終了します');
    disconnectFromServer();
  });
  socket.on('connector:match_prepare', async (data, ack) => {
    markActivity();
    let result;
    try { result = await matchSession.prepare(data); }
    catch (error) { result = { sessionId: data?.sessionId, epoch: data?.epoch, ok: false, error: error.message }; }
    if (connection.connected && socket === connection) connection.emit('connector:match_ready', result);
    if (typeof ack === 'function') ack(result);
  });
  socket.on('connector:match_search', (data, ack) => {
    markActivity();
    try {
      matchSession.search(data);
      if (typeof ack === 'function') ack({ ok: true });
    } catch (error) {
      const result = { sessionId: data?.sessionId, epoch: data?.epoch, requestId: data?.requestId,
        ply: data?.ply, positionHash: data?.positionHash, error: error.message };
      connection.emit('connector:match_error', result);
      if (typeof ack === 'function') ack({ ok: false, error: error.message });
    }
  });
  // Linea asks for the human's turn to be analyzed when it starts without a reply of ours before it.
  socket.on('connector:match_ponder', (data) => {
    markActivity();
    try { matchSession.ponder(data); } catch (error) { log(`対局の考慮を開始できません: ${error.message}`); }
  });
  for (const operation of ['cancel', 'finish']) {
    socket.on(`connector:match_${operation}`, async (data, ack) => {
      markActivity();
      try {
        const result = await matchSession[operation](data);
        if (typeof ack === 'function') ack(result);
      } catch (error) {
        if (typeof ack === 'function') ack({ ok: false, error: error.message });
      }
    });
  }

  // --- 解析リクエスト ---
  socket.on('request_analysis', async (data, ack) => {
    if (rejectWhileMatching(ack)) return;
    markActivity();
    const { sfen, turn } = data || {};
    if (!sfen) return;
    const generation = ++analysisGeneration;
    const stale = () => generation !== analysisGeneration || matchSession.busy || socket !== connection || !connection.connected;
    pendingInfoByMultipv.clear();
    lastSfen = sfen;
    lastTurn = turn;
    clearEngineIdleShutdown();

    // ★定跡: 「定跡を利用」ON でヒットしたら、エンジンを回さず候補手を返す
    //   (ShogiHome の searchBook と同じ発想。手を進めて定跡を外れたら自動でエンジンへ)
    if (currentConfig?.useBook && currentConfig?.bookPath) {
      try {
        const b = await ensureBook(currentConfig);
        if (stale()) return;
        if (b) {
          const bookMoves = await b.searchMoves(sfen);
          if (stale()) return;
          if (bookMoves.length > 0) {
            // 対話解析セッションとしては扱わない(エンジンは止め、バッチには道を譲る)
            if (isAnalyzing) {
              isAnalyzing = false;
              clearLiveInfo();
              if (engine) engine.stop();
              sendStatus(buildStatus());
            }
            // 定跡の連鎖でPVを延長(上位10候補のみ・最大10手)
            const extended = await b.extendPvMoves(sfen, bookMoves.slice(0, 10));
            if (stale()) return;
            emitBookMoves(sfen, turn, extended);
            scheduleEngineIdleShutdown();
            return;
          }
        }
      } catch (e) {
        log(`定跡検索エラー: ${e.message}`);
        if (stale()) return;
      }
    }

    if (!engine || !engine.running) {
      if (isOnDemandEngineMode(currentConfig)) {
        log('省メモリモード: 解析開始のためエンジンを起動します');
      }
      const started = await startEngine(currentConfig);
      if (!started || !engine) {
        log('解析開始できません: エンジンが起動していません');
        return;
      }
      if (stale()) {
        scheduleEngineIdleShutdown();
        return;
      }
    }
    isAnalyzing = true;
    log('解析開始...');
    clearLiveInfo();
    sendStatus(buildStatus());
    // バッチが MultiPV=1 に切り替えていた場合は設定値へ戻す(通常は no-op)
    await ensureEngineMultiPV(configuredMultiPV());
    if (stale() || !engine?.running || !isAnalyzing) return;
    // UsiEngine 内部で「予約+暗黙stop→bestmove後にposition/go」に直列化される。
    // バッチのmovetime探索中なら結果は破棄され、ループが再キューする。
    engine.analyze(sfen);
  });

  socket.on('stop_analysis', (_data, ack) => {
    if (typeof _data === 'function') ack = _data;
    if (rejectWhileMatching(ack)) return;
    markActivity();
    log('解析停止');
    analysisGeneration++;
    pendingInfoByMultipv.clear();
    if (isAnalyzing) engine?.stop({ discardSearch: true });
    isAnalyzing = false;
    clearLiveInfo();
    sendStatus(buildStatus());
    scheduleEngineIdleShutdown();
    if (typeof ack === 'function') ack({ ok: true });
  });

  // ★バックグラウンド全解析: サーバーからバッチを受け取り go movetime で逐次解析
  socket.on('connector:analyze_batch', (data, ack) => {
    if (rejectWhileMatching(ack)) return;
    markActivity();
    const positions = Array.isArray(data?.positions) ? data.positions : [];
    const jobId = typeof data?.jobId === 'string' ? data.jobId : '';
    if (!jobId || positions.length === 0) return;
    stoppedBatchJobs.delete(jobId);
    // サーバーは 1 バッチずつしか送らないのでキューは丸ごと置き換え
    batchQueue = positions
      .filter((p) => p && typeof p.sfen === 'string' && p.sfen.length > 0)
      .map((p) => ({ jobId, sfen: p.sfen,
        ...(typeof data.batchEpoch === 'string' ? { batchEpoch: data.batchEpoch } : {}) }));
    const sec = Number(data?.secondsPerMove);
    batchSecondsPerMove = Number.isFinite(sec)
      ? Math.min(30, Math.max(1, Math.floor(sec)))
      : 3;
    // ジョブ全体の進捗をサーバーの値に同期（再送でローカルカウントがずれても補正される）
    const done = Number(data?.doneCount);
    const total = Number(data?.totalCount);
    if (jobId !== batchJobId) {
      batchJobId = jobId;
      batchJobDone = Number.isFinite(done) && done >= 0 ? done : 0;
      batchJobTotal = Number.isFinite(total) && total > 0 ? total : 0;
      log(`バッチ解析ジョブ受信 (全 ${batchJobTotal || '?'} 局面, ${batchSecondsPerMove}秒/手)`);
    } else {
      if (Number.isFinite(done) && done >= 0) batchJobDone = done;
      if (Number.isFinite(total) && total > 0) batchJobTotal = total;
    }
    startBatchLoop();
    sendStatus(buildStatus());
  });

  socket.on('connector:analyze_stop', async (data, ack) => {
    if (rejectWhileMatching(ack)) return;
    markActivity();
    const jobId = typeof data?.jobId === 'string' ? data.jobId : null;
    if (jobId) {
      stoppedBatchJobs.add(jobId);
      batchQueue = batchQueue.filter((item) => item.jobId !== jobId);
    } else {
      for (const item of batchQueue) stoppedBatchJobs.add(item.jobId);
      if (batchJobId) stoppedBatchJobs.add(batchJobId);
      batchQueue = [];
    }
    // Set が際限なく育たないように軽く刈る
    if (stoppedBatchJobs.size > 50) {
      for (const id of stoppedBatchJobs) {
        stoppedBatchJobs.delete(id);
        if (stoppedBatchJobs.size <= 25) break;
      }
    }
    // エンジンに残った探索を止める（対話解析 isAnalyzing 中はその探索を壊さない）
    if (batchActive && engine && !isAnalyzing) {
      engine.stop({ discardSearch: true });
    }
    try {
      await batchLoopPromise;
      if (!isAnalyzing) await engine?.stopAndWait();
      if (typeof ack === 'function') ack({ ok: true });
    } catch (error) {
      if (typeof ack === 'function') ack({ ok: false, error: error.message });
    }
  });

  socket.on('reset_engine', async (_data, ack) => {
    if (typeof _data === 'function') ack = _data;
    if (rejectWhileMatching(ack)) return;
    markActivity();
    if (!engine?.running) {
      if (typeof ack === 'function') ack({ ok: true });
      return;
    }
    log('エンジンリセット');
    try {
      pendingInfoByMultipv.clear();
      clearLiveInfo();
      const reset = engine.newGame();
      // 先に予約する。readyok 待ちの間に来た新局面・停止が上書きできる。
      if (isAnalyzing && lastSfen) engine.analyze(lastSfen);
      const result = await reset;
      if (!result.applied) throw new Error('リセット完了前にエンジンが終了しました');
      if (typeof ack === 'function') ack({ ok: true });
    } catch (e) {
      log(`エンジンリセットエラー: ${e.message}`);
      if (typeof ack === 'function') ack({ ok: false, error: e.message });
    }
  });

  socket.on('set_engine_option', async (data, ack) => {
    if (rejectWhileMatching(ack)) return;
    markActivity();
    const { name, value } = data || {};
    if (typeof name !== 'string') return;

    // ★EngineUri: 使用中エンジンの切替(v6.5.0〜・Connector疑似オプション)。
    //   ブラウザのエンジンセレクタからのリモコン操作で、defaultEngineUri を書き換えて
    //   保存→エンジン再起動(解析中なら再開)。エンジンへは送らない
    if (name === 'EngineUri') {
      const uri = String(value || '');
      const prevCfg = normalizeConfig(currentConfig || normalizedConfig);
      const entry = prevCfg.engines?.[uri];
      if (!entry) {
        log('エンジン切替: 登録が見つかりません — カタログを再同期します');
        currentConfig = prevCfg;
        emitEngineSettings();
        return;
      }
      if (prevCfg.defaultEngineUri === uri) {
        currentConfig = prevCfg;
        emitEngineSettings();
        return;
      }
      // defaultEngineUri を変えるときはフラット項目も新エンジンの値で渡す(config-schema の規約)
      const nextCfg = normalizeConfig({
        ...prevCfg,
        defaultEngineUri: uri,
        enginePath: entry.path,
        evalPath: entry.evalPath,
        engineOptions: { ...entry.options },
      });
      try { saveConfig(nextCfg); } catch (e) { log(`設定保存エラー: ${e.message}`); }
      log(`エンジンを切り替えます: ${entry.name}`);
      await applyConfigUpdate(nextCfg, prevCfg);
      sendConfigUpdated();
      return;
    }

    // ★BookUri: 使用中定跡の切替(v6.5.0〜・Connector疑似オプション)。選ぶ=利用する
    if (name === 'BookUri') {
      const uri = String(value || '');
      const prevCfg = normalizeConfig(currentConfig || normalizedConfig);
      const entry = prevCfg.books?.[uri];
      if (!entry) {
        log('定跡切替: 登録が見つかりません — カタログを再同期します');
        currentConfig = prevCfg;
        emitEngineSettings();
        return;
      }
      const nextCfg = normalizeConfig({
        ...prevCfg,
        defaultBookUri: uri,
        bookPath: entry.path,
        useBook: true, // 解除は従来どおり UseBook=false
      });
      try { saveConfig(nextCfg); } catch (e) { log(`設定保存エラー: ${e.message}`); }
      log(`定跡を切り替えます: ${entry.name}`);
      await applyConfigUpdate(nextCfg, prevCfg);
      sendConfigUpdated();
      return;
    }

    // ★UseBook はエンジンオプションではなく Connector 側の疑似オプション。
    //   エンジンへは送らず、設定として保存して同期だけ返す
    if (name === 'UseBook') {
      const useBook = String(value) === 'true';
      const cfg = currentConfig || normalizedConfig;
      cfg.useBook = useBook;
      currentConfig = cfg;
      try { saveConfig(cfg); } catch (e) { log(`設定保存エラー: ${e.message}`); }
      log(`定跡利用を${useBook ? '有効' : '無効'}にしました`);
      emitEngineSettings();
      sendConfigUpdated();
      // 読み込み完了後にもう一度同期(loading→ok/errorの反映)
      if (useBook && cfg.bookPath) {
        void ensureBook(cfg).then(() => emitEngineSettings());
      }
      return;
    }

    const activeConfig = currentConfig || normalizedConfig;
    const oldValue = activeConfig.engineOptions?.[name];
    log(`[DIAG] オプション変更: ${name} = ${oldValue} → ${value} (ブラウザからの要求)`);

    if (!activeConfig.engineOptions) activeConfig.engineOptions = {};
    activeConfig.engineOptions[name] = value;
    // 対局準備は登録簿を参照するため、ディスクとメモリの両方へ同期する。
    currentConfig = normalizeConfig(activeConfig);
    try { saveConfig(currentConfig); } catch (e) { log(`設定保存エラー: ${e.message}`); }

    if (!engine || !engine.running) {
      log('[DIAG] エンジン停止中のため、次回起動時にオプションを反映します');
      emitEngineSettings();
      sendConfigUpdated();
      sendStatus(buildStatus());
      return;
    }

    try {
      // 探索中なら UsiEngine が stop→bestmove→setoption→isready を直列化する。
      // バッチ探索は破棄され再キューされる。
      pendingInfoByMultipv.clear();
      const applying = engine.setOptions({ [name]: value });
      if (isAnalyzing && lastSfen) engine.analyze(lastSfen);
      if (!(await applying).applied) throw new Error('適用完了前にエンジンが終了しました');
    } catch (e) {
      log(`オプション変更エラー: ${e.message}`);
    } finally {
      // ★設定同期: 変更後の実際の値をブラウザへ通知 + rendererのフォームへも反映
      emitEngineSettings();
      sendConfigUpdated();
      sendStatus(buildStatus());
    }
  });

}

function disconnectFromServer() {
  analysisGeneration++;
  pendingInfoByMultipv.clear();
  void matchSession.disconnected().catch((error) => log(`対局終了処理: ${error.message}`));
  clearEngineIdleShutdown();
  batchQueue = [];
  void closeBook();
  const e = engine;
  engine = null;
  clearLiveInfo();
  if (e) e.quit();
  if (socket) {
    socket.disconnect();
    socket = null;
  }
  isAnalyzing = false;
  sendStatus(buildStatus(false, false));
  log('切断しました');
}

// --- エンジン起動 ---

// 旧エンジンを安全に終了させる（quit → SIGTERM → SIGKILL は UsiEngine 内で段階実行）
function stopEngineProcess() {
  const e = engine;
  engine = null;
  clearLiveInfo();
  if (!e) return Promise.resolve();
  clearEngineIdleShutdown();
  return e.quit();
}

async function startEngine(config) {
  if (engineStartPromise) {
    log('エンジン起動中のため、完了を待ちます');
    return engineStartPromise;
  }

  engineStartPromise = (async () => {
    const normalizedConfig = normalizeConfig(config);

    // 旧エンジンの終了を待ってから新エンジンを起動（二重起動防止）
    await stopEngineProcess();

    const enginePath = normalizedConfig.enginePath;

    if (!enginePath || !fs.existsSync(enginePath)) {
      log(`エンジンが見つかりません: ${enginePath || '(未設定)'}`);
      sendStatus(buildStatus(!!socket?.connected, false));
      return false;
    }

    log(`エンジン起動: ${path.basename(enginePath)}`);
    log(`[DIAG] 適用オプション: ${JSON.stringify(normalizedConfig.engineOptions || {})}`);

    const e = new UsiEngine({
      cmd: enginePath,
      engineOptions: normalizedConfig.engineOptions || {},
      evalPath: normalizedConfig.evalPath || '',
      log,
    });
    engine = e;

    // 対話解析の info をブラウザへ（局面タグで古い info を落とす）
    // v2: 構造化済みフィールド（depth/seldepth/timeMs/nodes/nps/hashfullPerMill/
    //     multipv/scoreCP/scoreMate/lowerbound/upperbound/pv[]）。
    //     info(生文字列)は旧クライアント互換のため残す。サーバーは素通しする。
    e.onInfo = ({ sfen, raw, parsed }) => {
      if (engine !== e || !isAnalyzing || matchSession.busy) return;
      if (sfen !== lastSfen) return;
      // ★状態パネルのライブ表示(multipv1のみ・スコア無しの nps 行も拾う)
      if (parsed.multipv === undefined || parsed.multipv === 1) noteLiveInfo(parsed);
      if (!socket?.connected) return;
      if (parsed.scoreCP === undefined && parsed.scoreMate === undefined) return;
      const multipv = parsed.multipv === undefined ? 1 : parsed.multipv;
      queueAnalysisUpdate(multipv, { info: raw, sfen: lastSfen, turn: lastTurn, v2: parsed });
    };

    e.onUnexpectedClose = ({ code, signal, reason, processExit }) => {
      if (engine !== e) return;
      engine = null;
      log(`エンジン終了 (code: ${code}${signal ? `, signal: ${signal}` : ''}${reason ? `, ${reason}` : ''})`);
      const wasAnalyzing = isAnalyzing;
      isAnalyzing = false;
      clearLiveInfo();
      const generation = analysisGeneration;
      pendingInfoByMultipv.clear();
      sendStatus(buildStatus(!!socket?.connected, false));

      if (matchSession.busy) {
        matchSession.engineFailed(reason || 'エンジンが異常終了しました', processExit);
        return;
      }

      // ★エンジン自動再起動（意図しないクラッシュ・応答不能時）
      const shouldRestart = currentConfig && socket?.connected &&
        (!isOnDemandEngineMode(currentConfig) || wasAnalyzing || batchActive);
      if (!shouldRestart) return;
      const now = Date.now();
      engineRestartTimestamps = engineRestartTimestamps.filter(t => now - t < ENGINE_RESTART_WINDOW_MS);
      if (engineRestartTimestamps.length >= ENGINE_RESTART_LIMIT) {
        log('❌ エンジンの再起動回数が上限に達しました。手動で再接続してください。');
        return;
      }
      engineRestartTimestamps.push(now);
      log(`⚠️ エンジンが異常終了しました。自動再起動します... (${engineRestartTimestamps.length}/${ENGINE_RESTART_LIMIT})`);
      setTimeout(async () => {
        if (!socket?.connected || matchSession.busy || engine?.running || engineStartPromise) return;
        if (generation !== analysisGeneration && isOnDemandEngineMode(currentConfig)) return;
        const started = await startEngine(currentConfig);
        if (generation === analysisGeneration && !matchSession.busy && started && engine && wasAnalyzing && lastSfen) {
          // 再起動後はハッシュが空の状態からの再解析になる（結果は新規探索として届く）
          isAnalyzing = true;
          engine.analyze(lastSfen);
        }
      }, 1000);
    };

    try {
      const res = await e.launch();
      if (engine !== e) return false; // 起動待ちの間に破棄された
      clearLiveInfo();
      log(`エンジン準備完了: ${res.id.name || path.basename(enginePath)}`);
      // 登録簿の使用中エントリへ USI id name/author を記録する(表示・将来のカタログ同期用)
      try {
        const uri = normalizedConfig.defaultEngineUri;
        const entry = uri ? currentConfig?.engines?.[uri] : null;
        const idName = String(res.id.name || '');
        const idAuthor = String(res.id.author || '');
        if (entry && (entry.defaultName !== idName || entry.author !== idAuthor)) {
          entry.defaultName = idName;
          entry.author = idAuthor;
          saveConfig(currentConfig);
        }
      } catch (_) { /* 記録失敗は無害 */ }
      if (res.report.eval) {
        if (res.report.eval.applied) {
          log(`評価関数を適用: ${res.report.eval.applied.name} = ${res.report.eval.applied.value}`);
        } else if (res.report.eval.skippedReason === 'unsupported') {
          log('⚠ このエンジンは評価関数パスの指定に対応していません(EvalDir/EvalFile/DNN_Model未宣言)。エンジン既定の評価関数を使用します');
        }
      }
      if (res.report.skipped.length > 0) {
        log(`未対応オプションをスキップ: ${res.report.skipped.map((s) => s.name).join(', ')}`);
      }
      for (const c of res.report.clamped) {
        log(`オプション ${c.name} を ${c.from} → ${c.to} に制限（エンジン宣言の範囲）`);
      }
      sendStatus(buildStatus(!!socket?.connected, true));
      return true;
    } catch (err) {
      log(`エンジン起動失敗: ${err.message}`);
      if (engine === e) engine = null;
      e.quit();
      sendStatus(buildStatus(!!socket?.connected, false));
      return false;
    }
  })();

  try {
    return await engineStartPromise;
  } finally {
    engineStartPromise = null;
  }
}

// --- バックグラウンド全解析ループ ---
// バッチ間の往復(最後の結果送信 → サーバーの次バッチ到着)を待つ短い猶予。
// この間に次バッチが届けば MultiPV=1 のまま探索を継続でき、余計な isready 往復も省ける。
const BATCH_NEXT_WAIT_STEPS = 8;
const BATCH_NEXT_WAIT_STEP_MS = 50;
const BATCH_PV_LIMIT = 12;
const BATCH_USI_MOVE_RE = /^(?:[1-9][a-i][1-9][a-i]\+?|[PLNSGBR]\*[1-9][a-i])$/;

function startBatchLoop() {
  if (batchActive || matchSession.busy) return;
  batchActive = true;
  batchLoopPromise = (async () => {
    while (true) {
      while (batchQueue.length > 0) {
        if (matchSession.busy) { batchQueue = []; break; }
        if (!socket?.connected) {
          batchQueue = [];
          break;
        }
        // 対話解析を優先
        if (isAnalyzing) {
          await sleep(1000);
          continue;
        }
        if (!engine || !engine.running) {
          if (isOnDemandEngineMode(currentConfig)) {
            log('省メモリモード: バッチ解析のためエンジンを起動します');
          }
          const started = await startEngine(currentConfig);
          if (!started || !engine) {
            log('バッチ解析を中止: エンジンが起動していません');
            batchQueue = [];
            break;
          }
        }
        clearEngineIdleShutdown();
        const item = batchQueue.shift();
        if (!item) break;

        // ★バッチは multipv1 の結果しか使わないので MultiPV=1 で探索する(深さ優先)。
        //   対話解析が割り込むと request_analysis 側で設定値へ戻る
        await ensureEngineMultiPV(1);
        if (stoppedBatchJobs.has(item.jobId) || !socket?.connected) continue;
        if (matchSession.busy || isAnalyzing || !engine || !engine.running) {
          // setoption 待ちの間に割り込み/エンジン停止 → 再キューしてループ先頭の処理に任せる
          if (!matchSession.busy) batchQueue.unshift(item);
          continue;
        }

        const res = await engine.search(item.sfen, { type: 'movetime', movetimeMs: batchSecondsPerMove * 1000 });
        if (res.status === 'done') {
          markActivity();
          if (socket?.connected && !matchSession.busy && !stoppedBatchJobs.has(item.jobId)) {
            const payload = { jobId: item.jobId, sfen: item.sfen,
              ...(item.batchEpoch ? { batchEpoch: item.batchEpoch } : {}) };
            const lp = res.lastParsed;
            if (lp) {
              if (lp.scoreMate !== undefined) payload.scoreMate = lp.scoreMate;
              else if (lp.scoreCP !== undefined) payload.scoreCp = lp.scoreCP;
              if (Number.isSafeInteger(lp.depth) && lp.depth >= 0) payload.depth = lp.depth;
              if (Number.isSafeInteger(lp.nodes) && lp.nodes >= 0) payload.nodes = lp.nodes;
            }
            if (res.bestmove && res.bestmove !== 'resign' && res.bestmove !== 'win') {
              payload.bestMove = res.bestmove;
            }
            if (lp && Array.isArray(lp.pv) && lp.pv.length > 0 && (!payload.bestMove || lp.pv[0] === payload.bestMove)) {
              const pv = [];
              for (const move of lp.pv) {
                if (!BATCH_USI_MOVE_RE.test(move) || pv.length >= BATCH_PV_LIMIT) break;
                pv.push(move);
              }
              if (pv.length > 0) payload.pv = pv;
            } else if (payload.bestMove && BATCH_USI_MOVE_RE.test(payload.bestMove)) {
              payload.pv = [payload.bestMove];
            }
            socket.emit('connector:analysis_result', payload);
            batchJobDone += 1;
            sendStatus(buildStatus());
            // 10 局面ごと・ジョブ完走時にジョブ全体の進捗を出す
            if (batchJobDone % 10 === 0 || batchJobDone === batchJobTotal) {
              log(`バッチ解析: ${batchJobDone}/${batchJobTotal || '?'} 局面完了`);
            }
          }
        } else {
          // preempted: 対話解析・切断・エンジン再起動などで破棄された → 再キュー
          if (!matchSession.busy && !stoppedBatchJobs.has(item.jobId)) {
            batchQueue.unshift(item);
          }
          await sleep(200);
        }
      }

      // ジョブ未完ならサーバーからの次バッチ到着を少し待つ（MultiPV 1↔N の往復抑止）
      if (
        batchQueue.length === 0
        && socket?.connected
        && !matchSession.busy
        && !isAnalyzing
        && batchJobId
        && !stoppedBatchJobs.has(batchJobId)
        && batchJobTotal > 0
        && batchJobDone < batchJobTotal
      ) {
        for (let i = 0; i < BATCH_NEXT_WAIT_STEPS && batchQueue.length === 0; i++) {
          if (!socket?.connected || matchSession.busy || isAnalyzing || stoppedBatchJobs.has(batchJobId)) break;
          await sleep(BATCH_NEXT_WAIT_STEP_MS);
        }
        if (batchQueue.length > 0 && socket?.connected && !matchSession.busy) {
          continue;
        }
      }

      // バッチが MultiPV=1 に切り替えていた場合は設定値へ復元
      await ensureEngineMultiPV(configuredMultiPV());

      // ★重要: ensureEngineMultiPV の isready→readyok 待ち中に次バッチが届いた場合、
      //   受信時の startBatchLoop() は batchActive===true で早期 return しているため、
      //   ここで抜けると batchQueue に次バッチを抱えたまま停止してしまう。再確認して継続する。
      if (batchQueue.length > 0 && socket?.connected && !matchSession.busy) {
        continue;
      }
      break;
    }
    batchActive = false;
    sendStatus(buildStatus());
    scheduleEngineIdleShutdown();
  })().catch((err) => {
    log(`バッチ解析ループエラー: ${err?.message || err}`);
    batchActive = false;
    batchQueue = [];
    // Match preparation awaits this whole promise, including option restoration.
    return ensureEngineMultiPV(configuredMultiPV()).finally(() => {
    sendStatus(buildStatus());
    scheduleEngineIdleShutdown();
    });
  });
}

// --- ファイル選択ダイアログの開始フォルダ ---
// Electron 43 以降、defaultPath を省略すると毎回「ダウンロード」から開く（OS が前回のフォルダを
// 覚えなくなった）。直前に選んだフォルダ → 設定済みファイルのフォルダの順で開く
let lastDialogDir = '';

function dialogDefaultPath(configuredPaths) {
  const dirs = [lastDialogDir, ...configuredPaths.map((p) => (p ? path.dirname(p.replace(/\//g, path.sep)) : ''))];
  for (const dir of dirs) {
    try {
      if (dir && fs.statSync(dir).isDirectory()) return dir;
    } catch (_) { /* 消えたフォルダは飛ばす */ }
  }
  return undefined;
}

async function selectFile(options, configuredPaths) {
  const result = await dialog.showOpenDialog(mainWindow, {
    ...options,
    defaultPath: dialogDefaultPath(configuredPaths),
    properties: ['openFile'],
  });
  if (result.canceled || result.filePaths.length === 0) return null;
  lastDialogDir = path.dirname(result.filePaths[0]);
  return result.filePaths[0].replace(/\\/g, '/');
}

// --- IPC Handlers ---
function setupIPC() {
  ipcMain.handle('get-config', () => loadConfig());
  ipcMain.handle('get-version', () => CURRENT_VERSION);
  ipcMain.handle('get-system-info', () => ({
    cpuCores: os.cpus().length,
    totalMemoryMB: Math.floor(os.totalmem() / (1024 * 1024)),
  }));

  ipcMain.handle('save-config', async (_, config) => {
    markActivity();
    if (matchSession.busy) return { ok: false, error: 'Connector対局中は設定を変更できません' };
    if (!config || typeof config !== 'object' || typeof config.apiKey !== 'string' || typeof config.enginePath !== 'string') {
      return { ok: false };
    }
    const prevConfig = currentConfig ? normalizeConfig(currentConfig) : loadConfig();
    const nextConfig = normalizeConfig({
      ...config,
      deviceId: prevConfig?.deviceId || config.deviceId,
      precedentFolders: config.precedentFolders !== undefined
        ? config.precedentFolders
        : (prevConfig?.precedentFolders || []),
      ...(config.floodgatePackUrl !== undefined
        ? { floodgatePackUrl: config.floodgatePackUrl }
        : (prevConfig?.floodgatePackUrl ? { floodgatePackUrl: prevConfig.floodgatePackUrl } : {})),
    });
    saveConfig(nextConfig);
    const result = await applyConfigUpdate(nextConfig, prevConfig);
    return { ok: true, ...result };
  });

  ipcMain.handle('select-engine-file', () => {
    const cfg = currentConfig || loadConfig();
    return selectFile({
      title: 'エンジンを選択',
      filters: [
        { name: '実行ファイル', extensions: ['exe', 'bat', 'cmd'] },
        { name: 'すべてのファイル', extensions: ['*'] }
      ],
    }, [cfg?.enginePath]);
  });

  ipcMain.handle('check-eval-files', (_, enginePath) => {
    try {
      if (!enginePath || !/\.(exe|bat|cmd)$/i.test(enginePath)) return { ok: false, files: [] };
      const dir = path.dirname(enginePath.replace(/\//g, path.sep));
      const files = fs.readdirSync(dir);
      // NNUE系: nn.bin, *.nnue, nn*.bin
      const nnueFiles = files.filter(f =>
        /^nn.*\.bin$/i.test(f) || /\.nnue$/i.test(f)
      );
      // DL系: *.onnx
      const dlFiles = files.filter(f => /\.onnx$/i.test(f));
      // eval/ サブフォルダ内のファイルも検出
      const evalDir = files.find(f => {
        const full = path.join(dir, f);
        return f.toLowerCase() === 'eval' && fs.statSync(full).isDirectory();
      });
      let evalContents = [];
      if (evalDir) {
        try {
          evalContents = fs.readdirSync(path.join(dir, evalDir))
            .filter(f => /\.(bin|nnue)$/i.test(f));
        } catch (_) { /* ignore */ }
      }

      if (nnueFiles.length > 0) {
        return { ok: true, type: 'NNUE', files: nnueFiles };
      }
      if (dlFiles.length > 0) {
        return { ok: true, type: 'DL', files: dlFiles };
      }
      if (evalDir) {
        const display = evalContents.length > 0
          ? evalContents.map(f => `eval/${f}`)
          : ['eval/'];
        return { ok: true, type: 'evalフォルダ', files: display };
      }
      return { ok: false, files: [] };
    } catch (e) {
      return { ok: false, error: e.message, files: [] };
    }
  });

  // 評価関数ファイル選択
  ipcMain.handle('select-eval-file', () => {
    const cfg = currentConfig || loadConfig();
    return selectFile({
      title: '評価関数ファイルを選択',
      filters: [
        { name: '評価関数 (bin / nnue / onnx)', extensions: ['bin', 'nnue', 'onnx'] },
        { name: 'すべてのファイル', extensions: ['*'] }
      ],
    }, [cfg?.evalPath, cfg?.enginePath]);
  });

  // 定跡ファイル選択
  ipcMain.handle('select-book-file', () => {
    const cfg = currentConfig || loadConfig();
    return selectFile({
      title: '定跡ファイルを選択（.db / .ybb）',
      filters: [
        { name: '定跡DB (.db / .ybb)', extensions: ['db', 'ybb'] },
        { name: 'すべてのファイル', extensions: ['*'] }
      ],
    }, [cfg?.bookPath, cfg?.enginePath]);
  });

  ipcMain.handle('connect', (_, config) => {
    markActivity();
    if (matchSession.busy) return false;
    connectToServer(config);
    return true;
  });

  ipcMain.handle('disconnect', () => {
    markActivity();
    disconnectFromServer();
    return true;
  });

  // ★USI通信ログ（直近100件のリングバッファ）
  ipcMain.handle('get-usi-history', () => {
    return engine ? engine.getHistoryText() : '';
  });

  // --- 自動アップデート ---
  ipcMain.handle('check-for-update', () => {
    return checkForConnectorUpdate();
  });
  ipcMain.handle('download-update', () => {
    markActivity();
    autoUpdater.downloadUpdate().catch((err) => {
      log(`ダウンロードエラー: ${err.message}`);
    });
  });
  ipcMain.handle('install-update', () => {
    markActivity();
    if (matchSession.busy) { log('対局終了後にアップデートを適用できます'); return false; }
    disconnectFromServer();
    autoUpdater.quitAndInstall(true, true);
  });

  // --- 前例（局面照合） ---
  ipcMain.handle('get-precedents-status', () => {
    return precedentsManager ? precedentsManager.getStatus() : null;
  });
  ipcMain.handle('precedents-rescan', async () => {
    markActivity();
    if (!precedentsManager) return null;
    await precedentsManager.rescan();
    return precedentsManager.getStatus();
  });
  ipcMain.handle('precedents-open-folder', async () => {
    markActivity();
    if (!precedentsManager) return false;
    precedentsManager.ensureDirectories();
    const err = await shell.openPath(precedentsManager.userDir);
    if (err) log(`⚠ フォルダを開けませんでした: ${err}`);
    return !err;
  });
  ipcMain.handle('precedents-import-files', async () => {
    markActivity();
    if (!precedentsManager) return { ok: false };
    const result = await dialog.showOpenDialog(mainWindow, {
      title: '前例に追加する棋譜・ZIP・パックを選択',
      defaultPath: dialogDefaultPath([precedentsManager.userDir]),
      properties: ['openFile', 'multiSelections'],
      filters: [
        { name: '棋譜・ZIP・前例パック', extensions: ['zip', 'kif', 'kifu', 'ki2', 'ki2u', 'csa', 'lpd', 'gz'] },
        { name: 'すべてのファイル', extensions: ['*'] },
      ],
    });
    if (result.canceled || result.filePaths.length === 0) {
      return { ok: true, imported: 0, status: precedentsManager.getStatus() };
    }
    lastDialogDir = path.dirname(result.filePaths[0]);
    return precedentsManager.importFiles(result.filePaths);
  });
  ipcMain.handle('precedents-add-folder', async () => {
    markActivity();
    if (!precedentsManager) return { ok: false };
    const cfg = currentConfig || loadConfig() || {};
    const result = await dialog.showOpenDialog(mainWindow, {
      title: '前例として参照する棋譜フォルダを選択',
      defaultPath: dialogDefaultPath([...(cfg.precedentFolders || []), precedentsManager.userDir]),
      properties: ['openDirectory'],
    });
    if (result.canceled || result.filePaths.length === 0) {
      return { ok: true, added: false, status: precedentsManager.getStatus() };
    }
    const chosen = result.filePaths[0].replace(/\\/g, '/');
    lastDialogDir = result.filePaths[0];
    const nextCfg = normalizeConfig({
      ...cfg,
      precedentFolders: [...(cfg.precedentFolders || []), chosen],
    });
    saveConfig(nextCfg);
    if (currentConfig) currentConfig = nextCfg;
    sendConfigUpdated();
    precedentsManager.configure(nextCfg);
    await precedentsManager.rescan();
    log(`前例参照フォルダを追加しました: ${chosen}`);
    return { ok: true, added: true, folder: chosen, status: precedentsManager.getStatus() };
  });
  ipcMain.handle('precedents-remove-folder', async (_, folderPath) => {
    markActivity();
    if (!precedentsManager) return { ok: false };
    const target = normalizePathForCompare(folderPath).trim();
    const cfg = currentConfig || loadConfig() || {};
    const nextCfg = normalizeConfig({
      ...cfg,
      precedentFolders: (cfg.precedentFolders || []).filter(
        (p) => normalizePathForCompare(p).toLowerCase() !== target.toLowerCase(),
      ),
    });
    saveConfig(nextCfg);
    if (currentConfig) currentConfig = nextCfg;
    sendConfigUpdated();
    precedentsManager.configure(nextCfg);
    await precedentsManager.rescan();
    log(`前例参照フォルダを解除しました: ${target}`);
    return { ok: true, status: precedentsManager.getStatus() };
  });
  ipcMain.handle('precedents-download-floodgate', async () => {
    markActivity();
    if (!precedentsManager) return { ok: false, error: 'NOT_READY' };
    return precedentsManager.downloadFloodgatePack();
  });
  ipcMain.handle('precedents-cancel-download', () => {
    markActivity();
    if (precedentsManager) precedentsManager.cancelDownload();
    return { ok: true };
  });
}

// --- ウィンドウ作成 ---
function createWindow() {
  mainWindow = new BrowserWindow({
    width: 560,
    height: 720,
    minWidth: 440,
    minHeight: 520,
    resizable: true,
    show: !process.env.LINEA_CONNECTOR_HIDDEN,
    webPreferences: {
      preload: path.join(__dirname, 'preload.js'),
      contextIsolation: true,
      nodeIntegration: false,
    },
    icon: path.join(__dirname, 'assets', 'icon.ico'),
    title: `Linea Connector ${CURRENT_VERSION}`,
    autoHideMenuBar: true,
  });

  mainWindow.loadFile(path.join(__dirname, 'renderer', 'index.html'));

  // ★トレイ常駐(v6.7.0〜): ✕はアプリ終了ではなくトレイへ。
  //   誤って閉じても接続・全解析が生き続ける(常駐アプリの標準作法)
  mainWindow.on('close', (e) => {
    if (isQuitting) return;
    e.preventDefault();
    mainWindow.hide();
    if (!trayNoticeShown && tray) {
      trayNoticeShown = true;
      try {
        tray.displayBalloon({
          iconType: 'info',
          title: 'Linea Connector はトレイで動作中',
          content: '接続と解析はバックグラウンドで続きます。終了するにはトレイアイコンを右クリック →「終了」。',
        });
      } catch (_) { /* balloon非対応環境は無視 */ }
    }
  });
}

// --- トレイ常駐 ---
let tray = null;
let isQuitting = false;
let trayNoticeShown = false;

function showMainWindow() {
  if (!mainWindow || mainWindow.isDestroyed()) return;
  mainWindow.show();
  if (mainWindow.isMinimized()) mainWindow.restore();
  mainWindow.focus();
}

function createTray() {
  if (tray) return;
  try {
    const image = nativeImage.createFromPath(path.join(__dirname, 'assets', 'icon.ico'));
    tray = new Tray(image);
    tray.setToolTip('Linea Connector');
    tray.setContextMenu(Menu.buildFromTemplate([
      { label: '開く', click: () => showMainWindow() },
      {
        label: '再接続',
        click: () => {
          if (matchSession.busy) { log('対局終了後に再接続できます'); return; }
          const cfg = currentConfig || loadConfig();
          if (cfg?.apiKey && cfg?.enginePath) {
            disconnectFromServer();
            connectToServer(cfg);
          }
        },
      },
      { type: 'separator' },
      { label: '終了', click: () => { isQuitting = true; app.quit(); } },
    ]));
    tray.on('double-click', () => showMainWindow());
  } catch (e) {
    // トレイが作れない環境でもアプリ自体は動かす(その場合✕で終了)
    tray = null;
    log(`トレイ初期化に失敗しました: ${e.message}`);
  }
}

function updateTrayTooltip(status) {
  if (!tray) return;
  const conn = status?.connected ? 'オンライン' : 'オフライン';
  const engineState = status?.matchActive ? '対局中' : status?.analyzing
    ? '解析中'
    : status?.batch
      ? `全解析 ${status.batch.done}/${status.batch.total}`
      : status?.engineRunning ? '待機中' : '停止';
  try { tray.setToolTip(`Linea Connector — ${conn} · ${engineState}`); } catch (_) { /* ignore */ }
}

// --- アプリ起動・多重起動防止(v6.9.4〜) ---
// テスト/診断用の設定ディレクトリ指定時は単一インスタンスロックもそのディレクトリ単位に分離する
if (process.env.LINEA_CONNECTOR_CONFIG_DIR) {
  app.setPath('userData', path.resolve(process.env.LINEA_CONNECTOR_CONFIG_DIR));
}

const gotSingleInstanceLock = app.requestSingleInstanceLock();
if (!gotSingleInstanceLock) {
  isQuitting = true;
  app.quit();
} else {
  app.on('second-instance', () => {
    log('[DIAG] 多重起動を検知: 既存のウィンドウを前面に表示します');
    if (!process.env.LINEA_CONNECTOR_HIDDEN) {
      showMainWindow();
    }
  });

  app.whenReady().then(() => {
    CONFIG_PATH = getConfigPath();
    migrateOldConfig();
    initPrecedentsManager();
    setupIPC();
    createWindow();
    createTray();
    setupAutoUpdater();
  });
}

app.on('window-all-closed', () => {
  stopUpdateCheckSchedule();
  disconnectFromServer();
  if (precedentsManager) void precedentsManager.close();
  app.quit();
});

app.on('before-quit', () => {
  // autoUpdater.quitAndInstall やトレイの「終了」経由でも close ガードを通過させる
  isQuitting = true;
  stopUpdateCheckSchedule();
  if (precedentsManager) void precedentsManager.close();
});

// --- 自動アップデート ---
function setupAutoUpdater() {
  if (process.env.LINEA_CONNECTOR_TEST) return; // E2Eテスト中はGitHubへ行かない
  autoUpdater.autoDownload = true;
  autoUpdater.autoInstallOnAppQuit = true;

  autoUpdater.on('update-available', (info) => {
    log(`新バージョン ${info.version} を自動ダウンロードします`);
    if (mainWindow && !mainWindow.isDestroyed()) {
      mainWindow.webContents.send('update-available', info.version);
    }
  });

  autoUpdater.on('download-progress', (progress) => {
    if (mainWindow && !mainWindow.isDestroyed()) {
      mainWindow.webContents.send('update-progress', Math.round(progress.percent));
    }
  });

  autoUpdater.on('update-downloaded', (info) => {
    log('アップデートのダウンロード完了');
    updateReadyToInstall = true;
    updateReadyVersion = info?.version || null;
    if (mainWindow && !mainWindow.isDestroyed()) {
      mainWindow.webContents.send('update-downloaded', {
        version: updateReadyVersion,
        idleMinutes: Math.round(UPDATE_IDLE_INSTALL_DELAY_MS / 60000),
      });
    }
    scheduleIdleUpdateInstall();
  });

  autoUpdater.on('error', (err) => {
    // latest.yml未公開やネットワークエラーは無視
    if (err.message && (err.message.includes('latest.yml') || err.message.includes('net::') || err.message.includes('404'))) {
      return;
    }
    log(`アップデート確認エラー: ${err.message}`);
  });

  startUpdateCheckSchedule();
}

function checkForConnectorUpdate() {
  if (updateCheckInFlight) {
    return updateCheckInFlight;
  }

  try {
    updateCheckInFlight = autoUpdater.checkForUpdates()
      .catch(() => null)
      .finally(() => {
        updateCheckInFlight = null;
      });
  } catch (_) {
    updateCheckInFlight = null;
    return Promise.resolve(null);
  }

  return updateCheckInFlight;
}

function startUpdateCheckSchedule() {
  stopUpdateCheckSchedule();

  updateInitialCheckTimer = setTimeout(() => {
    checkForConnectorUpdate();
  }, UPDATE_CHECK_INITIAL_DELAY_MS);

  updatePeriodicCheckTimer = setInterval(() => {
    checkForConnectorUpdate();
  }, UPDATE_CHECK_INTERVAL_MS);
}

function stopUpdateCheckSchedule() {
  if (updateInitialCheckTimer) {
    clearTimeout(updateInitialCheckTimer);
    updateInitialCheckTimer = null;
  }
  if (updatePeriodicCheckTimer) {
    clearInterval(updatePeriodicCheckTimer);
    updatePeriodicCheckTimer = null;
  }
  clearIdleUpdateInstallTimer();
}

function clearIdleUpdateInstallTimer() {
  if (updateIdleInstallTimer) {
    clearTimeout(updateIdleInstallTimer);
    updateIdleInstallTimer = null;
  }
}

function canInstallDownloadedUpdate() {
  const idleMs = Date.now() - lastActivityAt;
  return updateReadyToInstall
    && idleMs >= UPDATE_IDLE_INSTALL_DELAY_MS
    && !isAnalyzing
    && !matchSession.busy
    && !batchActive;
}

function scheduleIdleUpdateInstall() {
  clearIdleUpdateInstallTimer();
  if (!updateReadyToInstall) return;

  if (canInstallDownloadedUpdate()) {
    log(`アップデート ${updateReadyVersion || ''} をアイドル時間中に自動適用します`.trim());
    disconnectFromServer();
    autoUpdater.quitAndInstall(true, true);
    return;
  }

  const remainingIdleMs = Math.max(UPDATE_IDLE_INSTALL_DELAY_MS - (Date.now() - lastActivityAt), UPDATE_IDLE_INSTALL_POLL_MS);
  updateIdleInstallTimer = setTimeout(
    scheduleIdleUpdateInstall,
    Math.min(remainingIdleMs, UPDATE_IDLE_INSTALL_POLL_MS)
  );
}
