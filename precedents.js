'use strict';
// Linea Connector — ローカル前例（局面照合）マネージャー
//
// 構成:
//  - %APPDATA%\linea-connector\precedents\
//      packs\  ... バイナリ前例パック (.lpd) — Floodgate R3000+ 前例集など (常駐メモリ < 1MB)
//      user\   ... マイページ一括DLの .zip や手元の .kif/.kifu/.ki2/.csa を置く既定フォルダ
//      user-index-cache-v1.json ... mtime+size 差分キャッシュ
//  - config.precedentFolders に外部フォルダを追加登録してそのまま参照することも可能。
//  - エンジン稼働中 (isEngineBusy() === true) はスキャンを自動で小休止し探索NPSを阻害しない。

const fs = require('fs');
const path = require('path');
const http = require('http');
const https = require('https');
const zlib = require('zlib');
const {
  sfenToPackedSfen,
  packedSfenToBytes,
  packedSfenToSfen,
} = require('./packed-sfen');
const { fromYaneMove16, toYaneMove16 } = require('./book-ybb');
const {
  SUPPORTED_KIFU_EXTS,
  decodeTextBuffer,
  extractZipBuffers,
  parseKifuContent,
} = require('./kifu-reader');
const { LpdPackReader } = require('./precedent-format');

const DEFAULT_FLOODGATE_PACK_URL =
  'https://github.com/xb10r/LineaConnector/releases/download/precedents-floodgate-r3000-5y/floodgate-r3000-2022-2026.lpd.gz';
const DEFAULT_FLOODGATE_PACK_FILENAME = 'floodgate-r3000-2022-2026.lpd';
const CACHE_FILENAME = 'user-index-cache-v1.json';
const CACHE_VERSION = 1;
const MAX_HITS_RETURNED = 48;

const yieldImmediate = () => new Promise((resolve) => setImmediate(resolve));
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

function normalizeFsPath(p) {
  return path.resolve(String(p || '')).replace(/\\/g, '/');
}

function serializeCachedPosting(pos) {
  return [
    Buffer.from(pos.packedBytes).toString('base64'),
    pos.branchId || '',
    pos.branchName || '',
    pos.ply || 0,
    pos.nextMove16 || 0,
    pos.continuation || '',
  ];
}

function deserializeCachedPosting(arr) {
  const buf = Buffer.from(arr[0], 'base64');
  return {
    keyLatin1: buf.toString('latin1'),
    branchId: arr[1] || null,
    branchName: arr[2] || '',
    ply: Number(arr[3]) || 0,
    nextMove16: Number(arr[4]) || 0,
    continuation: String(arr[5] || ''),
  };
}

class PrecedentsManager {
  /**
   * @param {{
   *   baseDir: string,
   *   isEngineBusy?: () => boolean,
   *   log?: (msg: string) => void,
   *   onStatusChange?: (status: object) => void,
   * }} opts
   */
  constructor(opts) {
    this.baseDir = path.resolve(opts.baseDir);
    this.packsDir = path.join(this.baseDir, 'packs');
    this.userDir = path.join(this.baseDir, 'user');
    this.cachePath = path.join(this.baseDir, CACHE_FILENAME);
    this.isEngineBusy = typeof opts.isEngineBusy === 'function' ? opts.isEngineBusy : () => false;
    this.log = typeof opts.log === 'function' ? opts.log : () => {};
    this.onStatusChange = typeof opts.onStatusChange === 'function' ? opts.onStatusChange : () => {};

    this.extraFolders = [];
    this.floodgatePackUrl = '';

    this.packs = new Map(); // packId -> { id, filePath, reader }
    this.userRecords = new Map(); // internalId -> RecordMeta
    this.userPostings = new Map(); // latin1(32B) -> Array<{ internalId, branchId, branchName, ply, nextMove16, continuation }>

    this.ready = false;
    this.scanning = false;
    this.scanQueued = false;
    this.scanPromise = null;
    this.revision = 0;

    this.downloadAbort = null;
    this.downloadState = null; // { receivedBytes, totalBytes, percent } | null
    this.lastError = null;
  }

  ensureDirectories() {
    fs.mkdirSync(this.packsDir, { recursive: true });
    fs.mkdirSync(this.userDir, { recursive: true });
  }

  configure(config = {}) {
    const nextFolders = Array.isArray(config.precedentFolders)
      ? config.precedentFolders.map((p) => String(p || '').trim()).filter(Boolean)
      : [];
    const changed = JSON.stringify(nextFolders) !== JSON.stringify(this.extraFolders);
    this.extraFolders = nextFolders;
    this.floodgatePackUrl =
      process.env.LINEA_FLOODGATE_PACK_URL ||
      String(config.floodgatePackUrl || '').trim() ||
      DEFAULT_FLOODGATE_PACK_URL;
    return changed;
  }

  async init(config = {}) {
    this.ensureDirectories();
    this.configure(config);
    await this.rescan();
  }

  async close() {
    this.cancelDownload();
    for (const pack of this.packs.values()) {
      await pack.reader.close();
    }
    this.packs.clear();
  }

  getStatus() {
    let floodgateGames = 0;
    const packList = [];
    for (const p of this.packs.values()) {
      const count = p.reader.gameCount || 0;
      floodgateGames += count;
      packList.push({
        id: p.id,
        name: p.reader.meta?.name || path.basename(p.filePath, '.lpd'),
        fileName: path.basename(p.filePath),
        gameCount: count,
        positionCount: p.reader.positionCount || 0,
        years: p.reader.meta?.years || [],
        minRating: p.reader.meta?.minRating || null,
      });
    }

    let userGames = 0;
    let userStudies = 0;
    for (const rec of this.userRecords.values()) {
      if (rec.source === 'library') userStudies++;
      else userGames++;
    }

    return {
      ready: this.ready,
      scanning: this.scanning,
      downloading: !!this.downloadState,
      downloadProgress: this.downloadState ? { ...this.downloadState } : null,
      lastError: this.lastError,
      packCount: packList.length,
      packs: packList,
      floodgateGames,
      userGames,
      userStudies,
      userDir: this.userDir.replace(/\\/g, '/'),
      packsDir: this.packsDir.replace(/\\/g, '/'),
      extraFolders: [...this.extraFolders],
      revision: this.revision,
    };
  }

  /** Web クライアントへ同期する軽量ステータス (ローカル絶対パスを含めない) */
  getStatusForSync() {
    const st = this.getStatus();
    return {
      ready: st.ready,
      scanning: st.scanning,
      downloading: st.downloading,
      packCount: st.packCount,
      packs: st.packs.map(({ id, name, gameCount, years, minRating }) => ({
        id,
        name,
        gameCount,
        years,
        minRating,
      })),
      floodgateGames: st.floodgateGames,
      userGames: st.userGames,
      userStudies: st.userStudies,
      revision: st.revision,
    };
  }

  _emitStatus() {
    this.onStatusChange(this.getStatus());
  }

  async _yieldForEngine() {
    await yieldImmediate();
    if (this.isEngineBusy()) {
      await sleep(120);
    }
  }

  async rescan() {
    if (this.scanning) {
      this.scanQueued = true;
      return this.scanPromise;
    }
    this.scanning = true;
    this.lastError = null;
    this._emitStatus();

    this.scanPromise = (async () => {
      do {
        this.scanQueued = false;
        await this._performScan();
      } while (this.scanQueued);
    })()
      .catch((err) => {
        this.lastError = err.message || String(err);
        this.log(`⚠ 前例スキャンエラー: ${this.lastError}`);
      })
      .finally(() => {
        this.scanning = false;
        this.ready = true;
        this.revision += 1;
        this._emitStatus();
      });

    return this.scanPromise;
  }

  _collectFilesRecursive(rootDir, outLpd, outUserFiles) {
    if (!rootDir || !fs.existsSync(rootDir)) return;
    let stat;
    try {
      stat = fs.statSync(rootDir);
    } catch (_) {
      return;
    }
    if (stat.isFile()) {
      const ext = path.extname(rootDir).toLowerCase();
      if (ext === '.lpd') outLpd.push({ filePath: rootDir, stat });
      else if (ext === '.zip' || SUPPORTED_KIFU_EXTS.has(ext)) outUserFiles.push({ filePath: rootDir, stat });
      return;
    }
    if (!stat.isDirectory()) return;

    const stack = [rootDir];
    while (stack.length > 0) {
      const dir = stack.pop();
      let entries;
      try {
        entries = fs.readdirSync(dir, { withFileTypes: true });
      } catch (_) {
        continue;
      }
      for (const ent of entries) {
        if (ent.name.startsWith('.')) continue;
        const full = path.join(dir, ent.name);
        if (ent.isDirectory()) {
          stack.push(full);
          continue;
        }
        if (!ent.isFile()) continue;
        const ext = path.extname(ent.name).toLowerCase();
        if (ext === '.lpd') {
          try { outLpd.push({ filePath: full, stat: fs.statSync(full) }); } catch (_) { /* ignore */ }
        } else if (ext === '.zip' || SUPPORTED_KIFU_EXTS.has(ext)) {
          try { outUserFiles.push({ filePath: full, stat: fs.statSync(full) }); } catch (_) { /* ignore */ }
        }
      }
    }
  }

  _loadCache() {
    try {
      if (!fs.existsSync(this.cachePath)) return {};
      const parsed = JSON.parse(fs.readFileSync(this.cachePath, 'utf8'));
      if (parsed && parsed.version === CACHE_VERSION && parsed.files && typeof parsed.files === 'object') {
        return parsed.files;
      }
    } catch (_) { /* ignore broken cache */ }
    return {};
  }

  _saveCache(filesMap) {
    try {
      const tmp = `${this.cachePath}.tmp`;
      fs.writeFileSync(tmp, JSON.stringify({ version: CACHE_VERSION, files: filesMap }));
      fs.renameSync(tmp, this.cachePath);
    } catch (_) { /* ignore cache write failure */ }
  }

  async _performScan() {
    this.ensureDirectories();
    const lpdCandidates = [];
    const userCandidates = [];

    this._collectFilesRecursive(this.packsDir, lpdCandidates, userCandidates);
    this._collectFilesRecursive(this.userDir, lpdCandidates, userCandidates);
    for (const extra of this.extraFolders) {
      this._collectFilesRecursive(extra, lpdCandidates, userCandidates);
    }

    // パス重複を排除
    const uniqueLpds = new Map();
    for (const item of lpdCandidates) {
      uniqueLpds.set(normalizeFsPath(item.filePath).toLowerCase(), item);
    }
    const uniqueUsers = new Map();
    for (const item of userCandidates) {
      uniqueUsers.set(normalizeFsPath(item.filePath).toLowerCase(), item);
    }

    // 1. バイナリ前例パック (.lpd) を開く
    const nextPacks = new Map();
    for (const pack of this.packs.values()) {
      await pack.reader.close();
    }
    this.packs.clear();

    let packSeq = 0;
    for (const item of uniqueLpds.values()) {
      try {
        const reader = await LpdPackReader.open(item.filePath);
        const packId = `p${++packSeq}`;
        nextPacks.set(packId, { id: packId, filePath: item.filePath, reader });
      } catch (err) {
        this.log(`⚠ 前例パックを開けませんでした (${path.basename(item.filePath)}): ${err.message}`);
      }
    }
    this.packs = nextPacks;

    // 2. ユーザー棋譜・ZIP を差分キャッシュ付きでインデックス化
    const prevCache = this._loadCache();
    const nextCache = {};
    let cacheDirty = Object.keys(prevCache).length !== uniqueUsers.size;

    const nextRecords = new Map();
    const nextPostings = new Map();
    let recSeq = 0;

    const registerHydratedRecord = (recMeta, postingsList) => {
      const internalId = `u${++recSeq}`;
      nextRecords.set(internalId, { ...recMeta, internalId });
      for (const p of postingsList) {
        let bucket = nextPostings.get(p.keyLatin1);
        if (!bucket) {
          bucket = [];
          nextPostings.set(p.keyLatin1, bucket);
        }
        bucket.push({
          internalId,
          branchId: p.branchId,
          branchName: p.branchName,
          ply: p.ply,
          nextMove16: p.nextMove16,
          continuation: p.continuation,
        });
      }
    };

    let processedCount = 0;
    for (const item of uniqueUsers.values()) {
      const normKey = normalizeFsPath(item.filePath);
      const size = item.stat.size;
      const mtimeMs = Math.trunc(item.stat.mtimeMs);
      const cached = prevCache[normKey];

      if (cached && cached.size === size && cached.mtimeMs === mtimeMs && Array.isArray(cached.records)) {
        nextCache[normKey] = cached;
        for (const cr of cached.records) {
          const postings = (cr.postings || []).map(deserializeCachedPosting);
          registerHydratedRecord(cr.meta, postings);
        }
        continue;
      }

      cacheDirty = true;
      const ext = path.extname(item.filePath).toLowerCase();
      const cachedRecordsForFile = [];

      try {
        const rawBuf = await fs.promises.readFile(item.filePath);
        if (ext === '.zip') {
          const zipEntries = extractZipBuffers(rawBuf);
          for (const ze of zipEntries) {
            const text = decodeTextBuffer(ze.buffer);
            const parsed = parseKifuContent(text, ze.entryName, {
              mtimeMs: ze.mtimeMs || mtimeMs,
            });
            if (parsed.usiMoves.length === 0 && parsed.branches.length === 0 && !parsed.initialSfen) {
              continue;
            }
            const meta = {
              source: parsed.source === 'library' ? 'library' : 'history',
              recordId: parsed.recordId,
              title: parsed.title,
              senteName: parsed.senteName,
              goteName: parsed.goteName,
              winner: parsed.winner,
              playedAtSec: parsed.playedAtSec || Math.floor(mtimeMs / 1000),
              origin: { type: 'zip', zipPath: item.filePath, entryName: ze.entryName },
            };
            const serializedPostings = parsed.positions.map(serializeCachedPosting);
            cachedRecordsForFile.push({ meta, postings: serializedPostings });
            registerHydratedRecord(meta, serializedPostings.map(deserializeCachedPosting));

            processedCount++;
            if (processedCount % 15 === 0) await this._yieldForEngine();
          }
        } else {
          const text = decodeTextBuffer(rawBuf);
          const parsed = parseKifuContent(text, path.basename(item.filePath), { mtimeMs });
          if (parsed.usiMoves.length > 0 || parsed.branches.length > 0 || parsed.initialSfen) {
            const meta = {
              source: parsed.source === 'library' ? 'library' : 'history',
              recordId: parsed.recordId,
              title: parsed.title,
              senteName: parsed.senteName,
              goteName: parsed.goteName,
              winner: parsed.winner,
              playedAtSec: parsed.playedAtSec || Math.floor(mtimeMs / 1000),
              origin: { type: 'file', filePath: item.filePath },
            };
            const serializedPostings = parsed.positions.map(serializeCachedPosting);
            cachedRecordsForFile.push({ meta, postings: serializedPostings });
            registerHydratedRecord(meta, serializedPostings.map(deserializeCachedPosting));
          }
        }
        nextCache[normKey] = { size, mtimeMs, records: cachedRecordsForFile };
      } catch (err) {
        this.log(`⚠ 棋譜の読み取りをスキップ (${path.basename(item.filePath)}): ${err.message}`);
      }

      processedCount++;
      if (processedCount % 10 === 0) await this._yieldForEngine();
    }

    this.userRecords = nextRecords;
    this.userPostings = nextPostings;
    if (cacheDirty) {
      this._saveCache(nextCache);
    }
  }

  /**
   * 指定局面の前例を検索する。
   * @param {{
   *   sfen: string,
   *   filter?: 'all' | 'mine' | 'floodgate',
   *   excludeRecordId?: string | null,
   * }} params
   */
  async searchPosition(params = {}) {
    const rawSfen = String(params.sfen || '').trim();
    const filter = params.filter === 'mine' || params.filter === 'floodgate' ? params.filter : 'all';
    const excludeRecordId =
      typeof params.excludeRecordId === 'string' && params.excludeRecordId.trim()
        ? params.excludeRecordId.trim()
        : null;

    let packedWords;
    let targetBytes;
    let canonicalSfen;
    try {
      packedWords = sfenToPackedSfen(rawSfen);
      targetBytes = packedSfenToBytes(packedWords);
      canonicalSfen = packedSfenToSfen(packedWords, 1);
    } catch (_) {
      return {
        ok: false,
        error: 'INVALID_SFEN',
        status: this.getStatusForSync(),
      };
    }

    const moveStatsMap = new Map(); // usi -> { usi, myGames, myStudies, floodgateGames, sente, gote, draws }
    const ensureMoveStat = (usi) => {
      let row = moveStatsMap.get(usi);
      if (!row) {
        row = { usi, myGames: 0, myStudies: 0, floodgateGames: 0, sente: 0, gote: 0, draws: 0 };
        moveStatsMap.set(usi, row);
      }
      return row;
    };

    let myGames = 0;
    let myStudies = 0;
    let floodgateGames = 0;
    const hits = [];

    // 1. 自分の棋譜・保存済み研究 (excludeRecordId に一致する研究は統計・一覧の両方から除外)
    if (filter === 'all' || filter === 'mine') {
      const keyLatin1 = Buffer.from(targetBytes).toString('latin1');
      const bucket = this.userPostings.get(keyLatin1) || [];
      const byRecord = new Map();
      for (const occ of bucket) {
        const rec = this.userRecords.get(occ.internalId);
        if (!rec) continue;
        if (excludeRecordId && rec.source === 'library' && rec.recordId === excludeRecordId) {
          continue; // 開いている保存済み研究「自分自身」を除外
        }
        let group = byRecord.get(occ.internalId);
        if (!group) {
          group = { rec, occs: [] };
          byRecord.set(occ.internalId, group);
        }
        group.occs.push(occ);
      }

      for (const { rec, occs } of byRecord.values()) {
        const isStudy = rec.source === 'library';
        if (isStudy) myStudies += 1;
        else myGames += 1;

        const seenMovesInRecord = new Set();
        for (let i = 0; i < occs.length; i++) {
          const occ = occs[i];
          hits.push({
            hitKey: `user:${rec.internalId}`,
            source: rec.source,
            recordId: rec.recordId,
            title: rec.title,
            senteName: rec.senteName || '',
            goteName: rec.goteName || '',
            senteRate: null,
            goteRate: null,
            winner: rec.winner || null,
            playedAtSec: rec.playedAtSec || 0,
            branchId: occ.branchId,
            branchName: occ.branchName || '',
            ply: occ.ply,
            continuation: occ.continuation,
          });

          if (!occ.nextMove16) continue;
          if (!isStudy && i > 0) continue; // 対局の千日手反復で1局を二重計上しない
          const usi = fromYaneMove16(occ.nextMove16);
          if (seenMovesInRecord.has(usi)) continue;
          seenMovesInRecord.add(usi);

          const stat = ensureMoveStat(usi);
          if (isStudy) {
            stat.myStudies += 1;
          } else {
            stat.myGames += 1;
            if (rec.winner === 'sente') stat.sente += 1;
            else if (rec.winner === 'gote') stat.gote += 1;
            else stat.draws += 1;
          }
        }
      }
    }

    // 2. Floodgate 等のバイナリ前例パック (.lpd)
    if (filter === 'all' || filter === 'floodgate') {
      for (const pack of this.packs.values()) {
        try {
          const found = await pack.reader.searchByPackedBytes(targetBytes);
          if (!found) continue;
          floodgateGames += found.totalGames;
          for (const mv of found.moves) {
            const stat = ensureMoveStat(mv.usi);
            stat.floodgateGames += mv.games;
            stat.sente += mv.sente;
            stat.gote += mv.gote;
            stat.draws += mv.draws;
          }
          for (const h of found.hits) {
            hits.push({
              hitKey: `pack:${pack.id}:${h.gameIndex}`,
              source: 'floodgate',
              recordId: `${pack.id}:${h.gameIndex}`,
              title: h.title,
              senteName: h.senteName || '',
              goteName: h.goteName || '',
              senteRate: h.senteRate,
              goteRate: h.goteRate,
              winner: h.winner || null,
              playedAtSec: h.playedAtSec || 0,
              branchId: null,
              branchName: '',
              ply: h.ply,
              continuation: h.continuation,
            });
          }
        } catch (err) {
          this.log(`⚠ 前例パック検索エラー (${path.basename(pack.filePath)}): ${err.message}`);
        }
      }
    }

    const moves = Array.from(moveStatsMap.values()).sort((a, b) => {
      const aGames = a.myGames + a.floodgateGames;
      const bGames = b.myGames + b.floodgateGames;
      return bGames - aGames || b.myStudies - a.myStudies || a.usi.localeCompare(b.usi);
    });

    hits.sort((a, b) => {
      // 自分の棋譜・研究が同日付ならやや優先しつつ新しい順
      if (b.playedAtSec !== a.playedAtSec) return b.playedAtSec - a.playedAtSec;
      const aRate = ((a.senteRate || 0) + (a.goteRate || 0)) / 2;
      const bRate = ((b.senteRate || 0) + (b.goteRate || 0)) / 2;
      return bRate - aRate || a.ply - b.ply;
    });

    return {
      ok: true,
      sfen: canonicalSfen,
      totals: {
        myGames,
        myStudies,
        floodgateGames,
      },
      moves,
      hits: hits.slice(0, MAX_HITS_RETURNED),
      totalHits: hits.length,
      status: this.getStatusForSync(),
    };
  }

  /**
   * ヒットした前例の全手順を読み出して返す。
   * @param {{ hitKey: string }} params
   */
  async loadHit(params = {}) {
    const hitKey = String(params.hitKey || '');
    if (hitKey.startsWith('user:')) {
      const internalId = hitKey.slice(5);
      const rec = this.userRecords.get(internalId);
      if (!rec) return { ok: false, error: 'NOT_FOUND' };

      try {
        let rawBuf;
        let fileName;
        if (rec.origin.type === 'file') {
          rawBuf = await fs.promises.readFile(rec.origin.filePath);
          fileName = path.basename(rec.origin.filePath);
        } else if (rec.origin.type === 'zip') {
          const zipBuf = await fs.promises.readFile(rec.origin.zipPath);
          const matching = extractZipBuffers(zipBuf, {
            filterEntryName: (name) => name === rec.origin.entryName,
          });
          if (matching.length === 0) return { ok: false, error: 'NOT_FOUND' };
          rawBuf = matching[0].buffer;
          fileName = path.posix.basename(rec.origin.entryName);
        } else {
          return { ok: false, error: 'NOT_FOUND' };
        }

        const rawText = decodeTextBuffer(rawBuf);
        const parsed = parseKifuContent(rawText, fileName, { includePositions: false });
        return {
          ok: true,
          kind: 'kifu_text',
          source: rec.source,
          recordId: rec.recordId,
          title: rec.title,
          fileName,
          rawText,
          senteName: parsed.senteName || '',
          goteName: parsed.goteName || '',
          initialSfen: parsed.initialSfen,
          mainLineUsi: parsed.usiMoves,
          branches: parsed.branches,
          comments: parsed.comments,
          endReason: parsed.endReason,
        };
      } catch (err) {
        return { ok: false, error: err.message || 'READ_FAILED' };
      }
    }

    if (hitKey.startsWith('pack:')) {
      const parts = hitKey.split(':');
      const packId = parts[1];
      const gameIndex = Number(parts[2]);
      const pack = this.packs.get(packId);
      if (!pack || !Number.isInteger(gameIndex)) return { ok: false, error: 'NOT_FOUND' };

      try {
        const game = await pack.reader.readGame(gameIndex, true);
        if (!game) return { ok: false, error: 'NOT_FOUND' };
        return {
          ok: true,
          kind: 'usi_lines',
          source: 'floodgate',
          recordId: `${packId}:${gameIndex}`,
          title: game.title,
          senteName: game.senteName || '',
          goteName: game.goteName || '',
          senteRate: game.senteRate,
          goteRate: game.goteRate,
          playedAtSec: game.playedAtSec,
          winner: game.winner,
          endReason: game.endReason,
          initialSfen: game.initialSfen,
          mainLineUsi: game.mainLineUsi || [],
          branches: [],
        };
      } catch (err) {
        return { ok: false, error: err.message || 'READ_FAILED' };
      }
    }

    return { ok: false, error: 'INVALID_HIT_KEY' };
  }

  /**
   * 選択されたローカルファイル (.zip / .kif / .csa / .lpd / .lpd.gz) を管理フォルダへ取り込む。
   * @param {string[]} filePaths
   */
  async importFiles(filePaths = []) {
    this.ensureDirectories();
    let imported = 0;
    for (const srcPath of filePaths) {
      if (!srcPath || !fs.existsSync(srcPath)) continue;
      const baseName = path.basename(srcPath);
      const lower = baseName.toLowerCase();

      if (lower.endsWith('.lpd.gz')) {
        const destName = baseName.slice(0, -3);
        const destPath = path.join(this.packsDir, destName);
        const gzBuf = await fs.promises.readFile(srcPath);
        const raw = zlib.gunzipSync(gzBuf);
        await fs.promises.writeFile(destPath, raw);
        imported++;
      } else if (lower.endsWith('.lpd')) {
        const destPath = path.join(this.packsDir, baseName);
        if (normalizeFsPath(srcPath).toLowerCase() !== normalizeFsPath(destPath).toLowerCase()) {
          await fs.promises.copyFile(srcPath, destPath);
        }
        imported++;
      } else {
        const destPath = path.join(this.userDir, baseName);
        if (normalizeFsPath(srcPath).toLowerCase() !== normalizeFsPath(destPath).toLowerCase()) {
          await fs.promises.copyFile(srcPath, destPath);
        }
        imported++;
      }
    }
    if (imported > 0) {
      this.log(`前例ファイルを ${imported} 件取り込みました`);
      await this.rescan();
    }
    return { ok: true, imported, status: this.getStatus() };
  }

  cancelDownload() {
    if (this.downloadAbort) {
      this.downloadAbort();
      this.downloadAbort = null;
    }
  }

  /**
   * Floodgate 前例集パック (.lpd または .lpd.gz) をダウンロードして packs/ に配備する。
   */
  async downloadFloodgatePack(customUrl) {
    if (this.downloadState) {
      return { ok: false, error: 'ALREADY_DOWNLOADING' };
    }
    this.ensureDirectories();
    const targetUrl = String(customUrl || this.floodgatePackUrl || DEFAULT_FLOODGATE_PACK_URL).trim();
    const destPath = path.join(this.packsDir, DEFAULT_FLOODGATE_PACK_FILENAME);
    const partPath = `${destPath}.part`;

    this.lastError = null;
    this.downloadState = { receivedBytes: 0, totalBytes: 0, percent: 0 };
    this._emitStatus();
    this.log('Floodgate 前例集をダウンロードしています...');

    let aborted = false;
    let activeReq = null;
    this.downloadAbort = () => {
      aborted = true;
      if (activeReq) activeReq.destroy(new Error('DOWNLOAD_ABORTED'));
    };

    try {
      await this._downloadUrlToLpdFile(targetUrl, partPath, (req) => { activeReq = req; }, (progress) => {
        this.downloadState = progress;
        this._emitStatus();
      });
      if (aborted) throw new Error('DOWNLOAD_ABORTED');

      // 展開後ファイルの整合性を確認してから差し替える
      const checkReader = await LpdPackReader.open(partPath);
      const count = checkReader.gameCount;
      await checkReader.close();

      // 既存パックが開いていれば一度閉じてリネーム可能にする (Windows のファイルロック対策)
      for (const [id, pack] of this.packs.entries()) {
        if (normalizeFsPath(pack.filePath).toLowerCase() === normalizeFsPath(destPath).toLowerCase()) {
          await pack.reader.close();
          this.packs.delete(id);
        }
      }
      await fs.promises.rename(partPath, destPath);
      this.log(`Floodgate 前例集の導入が完了しました (${count.toLocaleString()} 局)`);
      this.downloadState = null;
      this.downloadAbort = null;
      await this.rescan();
      return { ok: true, gameCount: count, status: this.getStatus() };
    } catch (err) {
      try { if (fs.existsSync(partPath)) fs.unlinkSync(partPath); } catch (_) { /* ignore */ }
      this.downloadState = null;
      this.downloadAbort = null;
      if (aborted || err.message === 'DOWNLOAD_ABORTED') {
        this.log('Floodgate 前例集のダウンロードを中止しました');
        this._emitStatus();
        return { ok: false, aborted: true };
      }
      this.lastError = err.message || String(err);
      this.log(`⚠ Floodgate 前例集のダウンロードに失敗しました: ${this.lastError}`);
      this._emitStatus();
      return { ok: false, error: this.lastError };
    }
  }

  _downloadUrlToLpdFile(initialUrl, outPath, onRequest, onProgress, redirectDepth = 0) {
    if (redirectDepth > 6) {
      return Promise.reject(new Error('リダイレクトが多すぎます'));
    }
    return new Promise((resolve, reject) => {
      let parsedUrl;
      try {
        parsedUrl = new URL(initialUrl);
      } catch (_) {
        reject(new Error(`不正なURLです: ${initialUrl}`));
        return;
      }
      const client = parsedUrl.protocol === 'https:' ? https : http;
      const req = client.get(
        parsedUrl,
        { headers: { 'User-Agent': 'LineaConnector/7.2' } },
        (res) => {
          const code = res.statusCode || 0;
          if ([301, 302, 303, 307, 308].includes(code) && res.headers.location) {
            res.resume();
            const nextUrl = new URL(res.headers.location, parsedUrl).toString();
            this._downloadUrlToLpdFile(nextUrl, outPath, onRequest, onProgress, redirectDepth + 1)
              .then(resolve, reject);
            return;
          }
          if (code !== 200) {
            res.resume();
            reject(new Error(`HTTP ${code}`));
            return;
          }

          const totalBytes = Number(res.headers['content-length']) || 0;
          let receivedBytes = 0;
          let lastEmitAt = 0;
          let decidedCompression = false;
          let gunzip = null;
          const fileStream = fs.createWriteStream(outPath);

          const fail = (err) => {
            res.destroy();
            if (gunzip) gunzip.destroy();
            fileStream.destroy();
            reject(err);
          };

          fileStream.on('error', fail);
          fileStream.on('finish', () => resolve());

          res.on('data', (chunk) => {
            receivedBytes += chunk.length;
            const now = Date.now();
            if (now - lastEmitAt >= 150 || (totalBytes > 0 && receivedBytes >= totalBytes)) {
              lastEmitAt = now;
              const percent = totalBytes > 0 ? Math.min(100, Math.round((receivedBytes / totalBytes) * 100)) : 0;
              onProgress({ receivedBytes, totalBytes, percent });
            }

            if (!decidedCompression) {
              decidedCompression = true;
              const isGzipMagic = chunk.length >= 2 && chunk[0] === 0x1f && chunk[1] === 0x8b;
              if (isGzipMagic) {
                gunzip = zlib.createGunzip();
                gunzip.on('error', fail);
                gunzip.pipe(fileStream);
              }
            }

            if (gunzip) {
              if (!gunzip.write(chunk)) {
                res.pause();
                gunzip.once('drain', () => res.resume());
              }
            } else if (!fileStream.write(chunk)) {
              res.pause();
              fileStream.once('drain', () => res.resume());
            }
          });

          res.on('end', () => {
            if (gunzip) gunzip.end();
            else fileStream.end();
          });
          res.on('error', fail);
        },
      );
      onRequest(req);
      req.on('error', reject);
    });
  }
}

module.exports = {
  PrecedentsManager,
  DEFAULT_FLOODGATE_PACK_URL,
  DEFAULT_FLOODGATE_PACK_FILENAME,
};
