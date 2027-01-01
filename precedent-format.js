'use strict';
// Linea Connector — バイナリ前例パック (.lpd / LINEA-PRECEDENT1) 読み書き
//
// 目的:
//  - Floodgate 直近5年 R3000+ など数万局規模の前例集を単一ファイルに格納し、
//    Connector 常駐メモリ < 1 MB のまま O(log N) ディスク二分探索 (~1–3 ms) で照合する。
//  - 各局面の指し手別勝敗集計は全出現局を正確に集計し、対局サンプルは最新 N 件 +
//    Move16 全手順テーブルを保持して任意のヒット局を研究室へ即座に展開できる。

const fs = require('fs');
const {
  sfenToPackedSfen,
  packedSfenToBytes,
  comparePackedSfenBytes,
} = require('./packed-sfen');
const { fromYaneMove16 } = require('./book-ybb');

const LPD_MAGIC = 'LINEA-PRECEDENT1';
const LPD_VERSION = 1;
const HEADER_SIZE = 72;
const POS_INDEX_RECORD_SIZE = 48;
const MOVE_STAT_SIZE = 18;
const HIT_RECORD_SIZE = 20;
const GAME_INDEX_RECORD_SIZE = 12;
const DEFAULT_MAX_HITS_PER_POS = 24;

const WINNER_TO_CODE = { sente: 1, gote: 2, draw: 3 };
const CODE_TO_WINNER = { 0: null, 1: 'sente', 2: 'gote', 3: 'draw' };

const END_REASON_TO_CODE = {
  resign: 1,
  checkmate: 2,
  timeout: 3,
  nyugyoku: 4,
  foul_lose: 5,
  foul_win: 6,
  sennichite: 7,
  jishogi: 8,
  interrupt: 9,
};
const CODE_TO_END_REASON = Object.fromEntries(
  Object.entries(END_REASON_TO_CODE).map(([k, v]) => [v, k]),
);

function align8(n) {
  const rem = n % 8;
  return rem === 0 ? n : n + (8 - rem);
}

function encodeGameRecord(game) {
  const senteBuf = Buffer.from(String(game.senteName || ''), 'utf8').subarray(0, 65535);
  const goteBuf = Buffer.from(String(game.goteName || ''), 'utf8').subarray(0, 65535);
  const eventBuf = Buffer.from(String(game.event || ''), 'utf8').subarray(0, 65535);
  const initSfenBuf = Buffer.from(String(game.initialSfen || ''), 'utf8').subarray(0, 65535);
  const move16s = game.move16s || [];
  const moveCount = Math.min(65535, move16s.length);

  const totalLen =
    20 +
    senteBuf.length +
    goteBuf.length +
    eventBuf.length +
    initSfenBuf.length +
    moveCount * 2;
  const buf = Buffer.allocUnsafe(totalLen);

  buf.writeUInt32LE((game.playedAtSec >>> 0) || 0, 0);
  buf.writeUInt16LE(Math.max(0, Math.min(65535, Math.round(game.senteRate || 0))), 4);
  buf.writeUInt16LE(Math.max(0, Math.min(65535, Math.round(game.goteRate || 0))), 6);
  buf.writeUInt8(WINNER_TO_CODE[game.winner] || 0, 8);
  buf.writeUInt8(END_REASON_TO_CODE[game.endReason] || 0, 9);
  buf.writeUInt16LE(moveCount, 10);
  buf.writeUInt16LE(senteBuf.length, 12);
  buf.writeUInt16LE(goteBuf.length, 14);
  buf.writeUInt16LE(eventBuf.length, 16);
  buf.writeUInt16LE(initSfenBuf.length, 18);

  let off = 20;
  senteBuf.copy(buf, off); off += senteBuf.length;
  goteBuf.copy(buf, off); off += goteBuf.length;
  eventBuf.copy(buf, off); off += eventBuf.length;
  initSfenBuf.copy(buf, off); off += initSfenBuf.length;

  for (let i = 0; i < moveCount; i++) {
    buf.writeUInt16LE(move16s[i] & 0xffff, off);
    off += 2;
  }
  return buf;
}

function decodeGameRecord(buf, includeMoves = true) {
  if (buf.length < 20) throw new Error('Corrupted LPD game record');
  const playedAtSec = buf.readUInt32LE(0);
  const senteRateRaw = buf.readUInt16LE(4);
  const goteRateRaw = buf.readUInt16LE(6);
  const winner = CODE_TO_WINNER[buf.readUInt8(8)] || null;
  const endReason = CODE_TO_END_REASON[buf.readUInt8(9)] || null;
  const moveCount = buf.readUInt16LE(10);
  const senteLen = buf.readUInt16LE(12);
  const goteLen = buf.readUInt16LE(14);
  const eventLen = buf.readUInt16LE(16);
  const initSfenLen = buf.readUInt16LE(18);

  let off = 20;
  const senteName = buf.toString('utf8', off, off + senteLen); off += senteLen;
  const goteName = buf.toString('utf8', off, off + goteLen); off += goteLen;
  const event = buf.toString('utf8', off, off + eventLen); off += eventLen;
  const initialSfen = initSfenLen > 0 ? buf.toString('utf8', off, off + initSfenLen) : undefined;
  off += initSfenLen;

  let mainLineUsi = undefined;
  if (includeMoves) {
    mainLineUsi = new Array(moveCount);
    for (let i = 0; i < moveCount; i++) {
      mainLineUsi[i] = fromYaneMove16(buf.readUInt16LE(off + i * 2));
    }
  }

  return {
    playedAtSec,
    senteRate: senteRateRaw > 0 ? senteRateRaw : null,
    goteRate: goteRateRaw > 0 ? goteRateRaw : null,
    winner,
    endReason,
    moveCount,
    senteName,
    goteName,
    event,
    initialSfen,
    title: senteName || goteName ? `${senteName || '先手'} vs ${goteName || '後手'}` : (event || 'Floodgate'),
    ...(includeMoves ? { mainLineUsi } : {}),
  };
}

class LpdPackBuilder {
  constructor(opts = {}) {
    this.maxHitsPerPosition = opts.maxHitsPerPosition || DEFAULT_MAX_HITS_PER_POS;
    this.games = []; // Buffer[]
    this.positions = new Map(); // latin1(32B) -> { packedBytes, totalGames, moves: Map<move16, [g,s,w,d]>, hits: Array }
  }

  get gameCount() {
    return this.games.length;
  }

  get positionCount() {
    return this.positions.size;
  }

  /**
   * parseCsaText / parseKifText の返り値を追加する。
   */
  addParsedGame(parsed) {
    if (!parsed || !Array.isArray(parsed.usiMoves) || parsed.usiMoves.length === 0) return false;
    if (!Array.isArray(parsed.positions) || parsed.positions.length === 0) return false;

    const move16s = new Array(parsed.usiMoves.length);
    for (let i = 0; i < parsed.usiMoves.length; i++) {
      // positions 側で既に計算済みの nextMove16 があれば再利用、なければ変換
      const pos = parsed.positions[i];
      if (pos && pos.branchId === null && pos.ply === i && pos.nextMove16) {
        move16s[i] = pos.nextMove16;
      } else {
        const { toYaneMove16 } = require('./book-ybb');
        move16s[i] = toYaneMove16(parsed.usiMoves[i]);
      }
    }

    const gameIndex = this.games.length;
    const gameBuf = encodeGameRecord({
      playedAtSec: parsed.playedAtSec || 0,
      senteRate: parsed.senteRate || 0,
      goteRate: parsed.goteRate || 0,
      winner: parsed.winner || null,
      endReason: parsed.endReason || null,
      senteName: parsed.senteName || '',
      goteName: parsed.goteName || '',
      event: parsed.event || '',
      initialSfen: parsed.initialSfen || '',
      move16s,
    });
    this.games.push(gameBuf);

    const playedAtSec = parsed.playedAtSec || 0;
    const avgRate = ((parsed.senteRate || 0) + (parsed.goteRate || 0)) / 2;
    const seenPositionsInThisGame = new Set();

    for (const pos of parsed.positions) {
      if (pos.branchId !== null) continue; // パックは本譜のみ対象
      const key = Buffer.from(pos.packedBytes).toString('latin1');
      if (seenPositionsInThisGame.has(key)) continue; // 千日手反復で1局を重複計上しない
      seenPositionsInThisGame.add(key);

      let entry = this.positions.get(key);
      if (!entry) {
        entry = {
          packedBytes: pos.packedBytes,
          totalGames: 0,
          moves: new Map(),
          hits: [],
        };
        this.positions.set(key, entry);
      }

      entry.totalGames += 1;
      const m16 = pos.nextMove16 || 0;
      if (m16 !== 0) {
        let stat = entry.moves.get(m16);
        if (!stat) {
          stat = [0, 0, 0, 0]; // games, sente, gote, draws
          entry.moves.set(m16, stat);
        }
        stat[0] += 1;
        if (parsed.winner === 'sente') stat[1] += 1;
        else if (parsed.winner === 'gote') stat[2] += 1;
        else stat[3] += 1;
      }

      const candidateHit = {
        gameIndex,
        ply: Math.min(65535, pos.ply || 0),
        contMove16s: (pos.contMove16s || []).slice(0, 6),
        playedAtSec,
        avgRate,
      };
      this._insertTopHit(entry.hits, candidateHit);
    }
    return true;
  }

  _insertTopHit(hits, item) {
    const cap = this.maxHitsPerPosition;
    if (hits.length >= cap) {
      const worst = hits[hits.length - 1];
      if (
        item.playedAtSec < worst.playedAtSec ||
        (item.playedAtSec === worst.playedAtSec && item.avgRate <= worst.avgRate)
      ) {
        return;
      }
    }
    hits.push(item);
    hits.sort((a, b) => b.playedAtSec - a.playedAtSec || b.avgRate - a.avgRate || a.gameIndex - b.gameIndex);
    if (hits.length > cap) hits.length = cap;
  }

  _encodePositionPayload(entry) {
    const moveEntries = Array.from(entry.moves.entries()).sort((a, b) => b[1][0] - a[1][0] || a[0] - b[0]);
    const moveCount = Math.min(65535, moveEntries.length);
    const hitCount = Math.min(65535, entry.hits.length);
    const buf = Buffer.alloc(4 + moveCount * MOVE_STAT_SIZE + hitCount * HIT_RECORD_SIZE);

    buf.writeUInt16LE(moveCount, 0);
    buf.writeUInt16LE(hitCount, 2);

    let off = 4;
    for (let i = 0; i < moveCount; i++) {
      const [m16, stat] = moveEntries[i];
      buf.writeUInt16LE(m16, off);
      buf.writeUInt32LE(stat[0] >>> 0, off + 2);
      buf.writeUInt32LE(stat[1] >>> 0, off + 6);
      buf.writeUInt32LE(stat[2] >>> 0, off + 10);
      buf.writeUInt32LE(stat[3] >>> 0, off + 14);
      off += MOVE_STAT_SIZE;
    }

    for (let i = 0; i < hitCount; i++) {
      const hit = entry.hits[i];
      const cont = hit.contMove16s;
      buf.writeUInt32LE(hit.gameIndex >>> 0, off);
      buf.writeUInt16LE(hit.ply & 0xffff, off + 4);
      buf.writeUInt16LE(Math.min(6, cont.length), off + 6);
      for (let k = 0; k < 6; k++) {
        buf.writeUInt16LE((cont[k] || 0) & 0xffff, off + 8 + k * 2);
      }
      off += HIT_RECORD_SIZE;
    }
    return buf;
  }

  /**
   * ソート済みのバイナリ前例パック (.lpd) をファイルへ書き出す。
   */
  writeToFile(outPath, meta = {}) {
    const sortedEntries = Array.from(this.positions.values()).sort((a, b) =>
      comparePackedSfenBytes(a.packedBytes, b.packedBytes),
    );
    const positionCount = sortedEntries.length;
    const gameCount = this.games.length;

    const fullMeta = {
      id: meta.id || 'floodgate-pack',
      name: meta.name || 'Floodgate R3000+',
      source: meta.source || 'floodgate',
      years: meta.years || [],
      minRating: meta.minRating || 3000,
      gameCount,
      positionCount,
      generatedAt: meta.generatedAt || new Date().toISOString(),
    };
    const metaBuf = Buffer.from(JSON.stringify(fullMeta), 'utf8');
    const alignedMetaLen = align8(metaBuf.length);

    const payloads = new Array(positionCount);
    let totalPayloadBytes = 0;
    for (let i = 0; i < positionCount; i++) {
      const pBuf = this._encodePositionPayload(sortedEntries[i]);
      payloads[i] = pBuf;
      totalPayloadBytes += pBuf.length;
    }

    let totalGameBytes = 0;
    for (let i = 0; i < gameCount; i++) {
      totalGameBytes += this.games[i].length;
    }

    const posIndexOffset = BigInt(HEADER_SIZE + alignedMetaLen);
    const posPayloadOffset = posIndexOffset + BigInt(positionCount * POS_INDEX_RECORD_SIZE);
    const gameIndexOffset = posPayloadOffset + BigInt(align8(totalPayloadBytes));
    const gameDataOffset = gameIndexOffset + BigInt(gameCount * GAME_INDEX_RECORD_SIZE);
    const fileByteLength = gameDataOffset + BigInt(totalGameBytes);

    const header = Buffer.alloc(HEADER_SIZE);
    header.write(LPD_MAGIC, 0, 16, 'ascii');
    header.writeUInt32LE(LPD_VERSION, 16);
    header.writeUInt32LE(metaBuf.length, 20);
    header.writeUInt32LE(positionCount >>> 0, 24);
    header.writeUInt32LE(gameCount >>> 0, 28);
    header.writeBigUInt64LE(posIndexOffset, 32);
    header.writeBigUInt64LE(posPayloadOffset, 40);
    header.writeBigUInt64LE(gameIndexOffset, 48);
    header.writeBigUInt64LE(gameDataOffset, 56);
    header.writeBigUInt64LE(fileByteLength, 64);

    const fd = fs.openSync(outPath, 'w');
    try {
      fs.writeSync(fd, header);
      const paddedMeta = Buffer.alloc(alignedMetaLen);
      metaBuf.copy(paddedMeta, 0);
      fs.writeSync(fd, paddedMeta);

      // Position Index
      const indexChunk = Buffer.allocUnsafe(Math.min(Math.max(1, positionCount), 4096) * POS_INDEX_RECORD_SIZE);
      let chunkCount = 0;
      let relPayloadOff = 0n;
      for (let i = 0; i < positionCount; i++) {
        const entry = sortedEntries[i];
        const pLen = payloads[i].length;
        const base = chunkCount * POS_INDEX_RECORD_SIZE;
        Buffer.from(entry.packedBytes.buffer, entry.packedBytes.byteOffset, 32).copy(indexChunk, base);
        indexChunk.writeBigUInt64LE(relPayloadOff, base + 32);
        indexChunk.writeUInt32LE(pLen >>> 0, base + 40);
        indexChunk.writeUInt32LE(entry.totalGames >>> 0, base + 44);
        relPayloadOff += BigInt(pLen);
        chunkCount++;
        if (chunkCount === 4096) {
          fs.writeSync(fd, indexChunk);
          chunkCount = 0;
        }
      }
      if (chunkCount > 0) {
        fs.writeSync(fd, indexChunk.subarray(0, chunkCount * POS_INDEX_RECORD_SIZE));
      }

      // Position Payloads
      for (let i = 0; i < positionCount; i++) {
        fs.writeSync(fd, payloads[i]);
      }
      const payloadPad = align8(totalPayloadBytes) - totalPayloadBytes;
      if (payloadPad > 0) fs.writeSync(fd, Buffer.alloc(payloadPad));

      // Game Index
      const gameIdxBuf = Buffer.allocUnsafe(Math.max(1, gameCount) * GAME_INDEX_RECORD_SIZE);
      let relGameOff = 0n;
      for (let i = 0; i < gameCount; i++) {
        const gLen = this.games[i].length;
        const base = i * GAME_INDEX_RECORD_SIZE;
        gameIdxBuf.writeBigUInt64LE(relGameOff, base);
        gameIdxBuf.writeUInt32LE(gLen >>> 0, base + 8);
        relGameOff += BigInt(gLen);
      }
      if (gameCount > 0) {
        fs.writeSync(fd, gameIdxBuf.subarray(0, gameCount * GAME_INDEX_RECORD_SIZE));
      }

      // Game Data
      for (let i = 0; i < gameCount; i++) {
        fs.writeSync(fd, this.games[i]);
      }
    } finally {
      fs.closeSync(fd);
    }

    return {
      fileByteLength: Number(fileByteLength),
      meta: fullMeta,
    };
  }
}

async function readExact(fileHandle, buf, offset, length, position) {
  const { bytesRead } = await fileHandle.read(buf, offset, length, position);
  if (bytesRead !== length) {
    throw new Error(`LPD read error: expected ${length} bytes at ${position}, got ${bytesRead}`);
  }
}

class LpdPackReader {
  constructor() {
    this.path = null;
    this.file = null;
    this.meta = null;
    this.positionCount = 0;
    this.gameCount = 0;
    this.posIndexOffset = 0;
    this.posPayloadOffset = 0;
    this.gameIndexOffset = 0;
    this.gameDataOffset = 0;
    this.fileByteLength = 0;
  }

  static async open(filePath) {
    const stat = await fs.promises.stat(filePath);
    if (stat.size < HEADER_SIZE) {
      throw new Error('LPDファイルが短すぎます');
    }
    const file = await fs.promises.open(filePath, 'r');
    try {
      const header = Buffer.alloc(HEADER_SIZE);
      await readExact(file, header, 0, HEADER_SIZE, 0);
      const magic = header.toString('ascii', 0, 16);
      if (magic !== LPD_MAGIC) {
        throw new Error(`LPD形式ではありません (magic=${JSON.stringify(magic)})`);
      }
      const version = header.readUInt32LE(16);
      if (version !== LPD_VERSION) {
        throw new Error(`未対応のLPDバージョンです (v${version})`);
      }
      const metaLen = header.readUInt32LE(20);
      const positionCount = header.readUInt32LE(24);
      const gameCount = header.readUInt32LE(28);
      const posIndexOffset = Number(header.readBigUInt64LE(32));
      const posPayloadOffset = Number(header.readBigUInt64LE(40));
      const gameIndexOffset = Number(header.readBigUInt64LE(48));
      const gameDataOffset = Number(header.readBigUInt64LE(56));
      const fileByteLength = Number(header.readBigUInt64LE(64));

      if (stat.size < fileByteLength) {
        throw new Error(`LPDファイルが不完全です (${stat.size} / ${fileByteLength} bytes)`);
      }

      let meta = {};
      if (metaLen > 0 && metaLen <= 1024 * 1024) {
        const metaBuf = Buffer.alloc(metaLen);
        await readExact(file, metaBuf, 0, metaLen, HEADER_SIZE);
        meta = JSON.parse(metaBuf.toString('utf8'));
      }

      const reader = new LpdPackReader();
      reader.path = filePath;
      reader.file = file;
      reader.meta = meta;
      reader.positionCount = positionCount;
      reader.gameCount = gameCount;
      reader.posIndexOffset = posIndexOffset;
      reader.posPayloadOffset = posPayloadOffset;
      reader.gameIndexOffset = gameIndexOffset;
      reader.gameDataOffset = gameDataOffset;
      reader.fileByteLength = fileByteLength;
      return reader;
    } catch (err) {
      await file.close();
      throw err;
    }
  }

  async searchByPackedBytes(targetBytes) {
    if (!this.file || this.positionCount === 0) return null;
    const recBuf = Buffer.alloc(POS_INDEX_RECORD_SIZE);
    let lo = 0;
    let hi = this.positionCount - 1;

    while (lo <= hi) {
      const mid = Math.floor((lo + hi) / 2);
      const pos = this.posIndexOffset + mid * POS_INDEX_RECORD_SIZE;
      await readExact(this.file, recBuf, 0, POS_INDEX_RECORD_SIZE, pos);
      const cmp = comparePackedSfenBytes(
        new Uint8Array(recBuf.buffer, recBuf.byteOffset, 32),
        targetBytes,
      );
      if (cmp === 0) {
        const relOff = Number(recBuf.readBigUInt64LE(32));
        const byteLen = recBuf.readUInt32LE(40);
        const totalGames = recBuf.readUInt32LE(44);
        return this._readPositionPayload(relOff, byteLen, totalGames);
      }
      if (cmp < 0) lo = mid + 1;
      else hi = mid - 1;
    }
    return null;
  }

  async searchPosition(sfen) {
    let targetBytes;
    try {
      targetBytes = packedSfenToBytes(sfenToPackedSfen(sfen));
    } catch (_) {
      return null;
    }
    return this.searchByPackedBytes(targetBytes);
  }

  async _readPositionPayload(relOff, byteLen, totalGames) {
    const buf = Buffer.alloc(byteLen);
    await readExact(this.file, buf, 0, byteLen, this.posPayloadOffset + relOff);
    const moveCount = buf.readUInt16LE(0);
    const hitCount = buf.readUInt16LE(2);

    const moves = [];
    let off = 4;
    for (let i = 0; i < moveCount; i++) {
      const m16 = buf.readUInt16LE(off);
      moves.push({
        usi: fromYaneMove16(m16),
        games: buf.readUInt32LE(off + 2),
        sente: buf.readUInt32LE(off + 6),
        gote: buf.readUInt32LE(off + 10),
        draws: buf.readUInt32LE(off + 14),
      });
      off += MOVE_STAT_SIZE;
    }

    const rawHits = [];
    for (let i = 0; i < hitCount; i++) {
      const gameIndex = buf.readUInt32LE(off);
      const ply = buf.readUInt16LE(off + 4);
      const contLen = Math.min(6, buf.readUInt16LE(off + 6));
      const contUsi = [];
      for (let k = 0; k < contLen; k++) {
        const cm16 = buf.readUInt16LE(off + 8 + k * 2);
        if (cm16) contUsi.push(fromYaneMove16(cm16));
      }
      rawHits.push({ gameIndex, ply, continuation: contUsi.join(' ') });
      off += HIT_RECORD_SIZE;
    }

    const hits = [];
    for (const h of rawHits) {
      const gameMeta = await this.readGame(h.gameIndex, false);
      if (!gameMeta) continue;
      hits.push({
        gameIndex: h.gameIndex,
        ply: h.ply,
        continuation: h.continuation,
        ...gameMeta,
      });
    }

    return {
      totalGames,
      moves,
      hits,
    };
  }

  async readGame(gameIndex, includeMoves = true) {
    if (!this.file || gameIndex < 0 || gameIndex >= this.gameCount) return null;
    const idxBuf = Buffer.alloc(GAME_INDEX_RECORD_SIZE);
    await readExact(
      this.file,
      idxBuf,
      0,
      GAME_INDEX_RECORD_SIZE,
      this.gameIndexOffset + gameIndex * GAME_INDEX_RECORD_SIZE,
    );
    const relOff = Number(idxBuf.readBigUInt64LE(0));
    const byteLen = idxBuf.readUInt32LE(8);
    const gameBuf = Buffer.alloc(byteLen);
    await readExact(this.file, gameBuf, 0, byteLen, this.gameDataOffset + relOff);
    return decodeGameRecord(gameBuf, includeMoves);
  }

  async close() {
    if (this.file) {
      try { await this.file.close(); } catch (_) { /* ignore */ }
      this.file = null;
    }
  }
}

module.exports = {
  LPD_MAGIC,
  LPD_VERSION,
  LpdPackBuilder,
  LpdPackReader,
};
