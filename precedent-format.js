'use strict';
// Linea Connector — バイナリ前例パック (.lpd / LINEA-PRECEDENT1) 読み書き
//
// 目的:
//  - Floodgate 直近5年 R3000+ など数十万局・数百万〜一千万局面規模の前例集を単一ファイルに格納し、
//    Connector 常駐メモリ < 1 MB のまま O(log N) ディスク二分探索 (~1–3 ms) で照合する。
//  - ビルド時は 64 分割 Map + フラット数値配列 + チャンク書き出しにより、V8 単一 Map 上限(2^24)や
//    大量 Buffer 確保による OOM を起こさずに大規模パックを生成できる。

const fs = require('fs');
const {
  sfenToPackedSfen,
  packedSfenToBytes,
  comparePackedSfenBytes,
} = require('./packed-sfen');
const { fromYaneMove16, toYaneMove16 } = require('./book-ybb');

const LPD_MAGIC = 'LINEA-PRECEDENT1';
const LPD_VERSION = 1;
const HEADER_SIZE = 72;
const POS_INDEX_RECORD_SIZE = 48;
const MOVE_STAT_SIZE = 18;
const HIT_RECORD_SIZE = 20;
const GAME_INDEX_RECORD_SIZE = 12;
const DEFAULT_MAX_HITS_PER_POS = 24;
const SHARD_COUNT = 64;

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

/** エンコード済み gameBuf から ply 手目以降の Move16 を最大 6 手取り出す */
function readContMove16sFromGameBuf(gameBuf, ply) {
  const moveCount = gameBuf.readUInt16LE(10);
  const movesStart = gameBuf.length - moveCount * 2;
  const avail = Math.max(0, Math.min(6, moveCount - ply));
  const out = new Array(avail);
  for (let k = 0; k < avail; k++) {
    out[k] = gameBuf.readUInt16LE(movesStart + (ply + k) * 2);
  }
  return out;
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

// フラット数値配列レイアウト:
// entry.moves: [m16, games, sente, gote, draws, ...] (5 要素単位)
// entry.hits:  [gameIndex, ply, playedAtSec, avgRateX2, ...] (4 要素単位・降順維持)
const MOVE_STRIDE = 5;
const HIT_STRIDE = 4;

class LpdPackBuilder {
  constructor(opts = {}) {
    this.maxHitsPerPosition = opts.maxHitsPerPosition || DEFAULT_MAX_HITS_PER_POS;
    this.maxIndexPly = Number.isFinite(opts.maxIndexPly) && opts.maxIndexPly > 0 ? opts.maxIndexPly : 0;
    this.games = []; // Buffer[]
    // V8 の単一 Map 上限 (2^24 = 16,777,216) を回避するため先頭バイト下位 6bit で 64 分割する
    this.shards = Array.from({ length: SHARD_COUNT }, () => new Map());
  }

  get gameCount() {
    return this.games.length;
  }

  get positionCount() {
    let sum = 0;
    for (let s = 0; s < SHARD_COUNT; s++) sum += this.shards[s].size;
    return sum;
  }

  /**
   * parseCsaText / parseKifText の返り値を追加する。
   */
  addParsedGame(parsed) {
    if (!parsed || !Array.isArray(parsed.usiMoves) || parsed.usiMoves.length === 0) return false;
    if (!Array.isArray(parsed.positions) || parsed.positions.length === 0) return false;

    const move16s = new Array(parsed.usiMoves.length);
    for (let i = 0; i < parsed.usiMoves.length; i++) {
      const pos = parsed.positions[i];
      if (pos && pos.branchId === null && pos.ply === i && pos.nextMove16) {
        move16s[i] = pos.nextMove16;
      } else {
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
    const avgRateX2 = (parsed.senteRate || 0) + (parsed.goteRate || 0);
    const winCode = parsed.winner === 'sente' ? 1 : parsed.winner === 'gote' ? 2 : 3;
    const seenPositionsInThisGame = new Set();
    const maxPly = this.maxIndexPly;

    for (const pos of parsed.positions) {
      if (pos.branchId !== null) continue;
      if (maxPly > 0 && pos.ply > maxPly) continue;
      const pb = pos.packedBytes;
      const key = Buffer.from(pb.buffer, pb.byteOffset, 32).toString('latin1');
      if (seenPositionsInThisGame.has(key)) continue;
      seenPositionsInThisGame.add(key);

      const shard = this.shards[pb[0] & 63];
      let entry = shard.get(key);
      if (!entry) {
        entry = {
          totalGames: 0,
          moves: [],
          hits: [],
        };
        shard.set(key, entry);
      }

      entry.totalGames += 1;
      const m16 = pos.nextMove16 || 0;
      if (m16 !== 0) {
        const mvArr = entry.moves;
        let foundOff = -1;
        for (let off = 0; off < mvArr.length; off += MOVE_STRIDE) {
          if (mvArr[off] === m16) {
            foundOff = off;
            break;
          }
        }
        if (foundOff < 0) {
          foundOff = mvArr.length;
          mvArr.push(m16, 0, 0, 0, 0);
        }
        mvArr[foundOff + 1] += 1;
        mvArr[foundOff + 1 + winCode] += 1;
      }

      this._insertTopHitFlat(entry.hits, gameIndex, Math.min(65535, pos.ply || 0), playedAtSec, avgRateX2);
    }
    return true;
  }

  _insertTopHitFlat(hits, gameIndex, ply, playedAtSec, avgRateX2) {
    const capLen = this.maxHitsPerPosition * HIT_STRIDE;
    const len = hits.length;
    if (len >= capLen) {
      const lastOff = len - HIT_STRIDE;
      const worstSec = hits[lastOff + 2];
      const worstRate = hits[lastOff + 3];
      if (playedAtSec < worstSec || (playedAtSec === worstSec && avgRateX2 <= worstRate)) {
        return;
      }
    }

    // 挿入位置を探す (playedAtSec desc -> avgRateX2 desc -> gameIndex asc)
    let ins = len;
    for (let off = 0; off < len; off += HIT_STRIDE) {
      const sec = hits[off + 2];
      const rate = hits[off + 3];
      const gIdx = hits[off];
      if (
        playedAtSec > sec ||
        (playedAtSec === sec && (avgRateX2 > rate || (avgRateX2 === rate && gameIndex < gIdx)))
      ) {
        ins = off;
        break;
      }
    }

    if (len < capLen) {
      hits.push(0, 0, 0, 0);
    }
    const newLen = hits.length;
    for (let off = newLen - HIT_STRIDE; off > ins; off -= HIT_STRIDE) {
      hits[off] = hits[off - HIT_STRIDE];
      hits[off + 1] = hits[off - HIT_STRIDE + 1];
      hits[off + 2] = hits[off - HIT_STRIDE + 2];
      hits[off + 3] = hits[off - HIT_STRIDE + 3];
    }
    hits[ins] = gameIndex;
    hits[ins + 1] = ply;
    hits[ins + 2] = playedAtSec;
    hits[ins + 3] = avgRateX2;
  }

  _payloadByteLength(entry) {
    const moveCount = Math.min(65535, entry.moves.length / MOVE_STRIDE);
    const hitCount = Math.min(65535, entry.hits.length / HIT_STRIDE);
    return 4 + moveCount * MOVE_STAT_SIZE + hitCount * HIT_RECORD_SIZE;
  }

  _writePositionPayloadInto(entry, targetBuf, baseOff) {
    const mvArr = entry.moves;
    const moveCount = Math.min(65535, mvArr.length / MOVE_STRIDE);
    const hitArr = entry.hits;
    const hitCount = Math.min(65535, hitArr.length / HIT_STRIDE);

    // 指し手を採用局数降順・m16昇順に並べる (通常1〜数手なので軽量インデックスソート)
    const order = new Array(moveCount);
    for (let i = 0; i < moveCount; i++) order[i] = i;
    if (moveCount > 1) {
      order.sort((a, b) => {
        const ga = mvArr[a * MOVE_STRIDE + 1];
        const gb = mvArr[b * MOVE_STRIDE + 1];
        return gb - ga || mvArr[a * MOVE_STRIDE] - mvArr[b * MOVE_STRIDE];
      });
    }

    targetBuf.writeUInt16LE(moveCount, baseOff);
    targetBuf.writeUInt16LE(hitCount, baseOff + 2);

    let off = baseOff + 4;
    for (let i = 0; i < moveCount; i++) {
      const mBase = order[i] * MOVE_STRIDE;
      targetBuf.writeUInt16LE(mvArr[mBase], off);
      targetBuf.writeUInt32LE(mvArr[mBase + 1] >>> 0, off + 2);
      targetBuf.writeUInt32LE(mvArr[mBase + 2] >>> 0, off + 6);
      targetBuf.writeUInt32LE(mvArr[mBase + 3] >>> 0, off + 10);
      targetBuf.writeUInt32LE(mvArr[mBase + 4] >>> 0, off + 14);
      off += MOVE_STAT_SIZE;
    }

    for (let i = 0; i < hitCount; i++) {
      const hBase = i * HIT_STRIDE;
      const gameIndex = hitArr[hBase];
      const ply = hitArr[hBase + 1];
      const cont = readContMove16sFromGameBuf(this.games[gameIndex], ply);
      targetBuf.writeUInt32LE(gameIndex >>> 0, off);
      targetBuf.writeUInt16LE(ply & 0xffff, off + 4);
      targetBuf.writeUInt16LE(cont.length, off + 6);
      for (let k = 0; k < 6; k++) {
        targetBuf.writeUInt16LE((cont[k] || 0) & 0xffff, off + 8 + k * 2);
      }
      off += HIT_RECORD_SIZE;
    }
    return off - baseOff;
  }

  /**
   * 各シャードをソートし、全体を PackedSfen 32B 辞書順でストリーム書き出しする。
   * 注意: シャード番号 (byte0 & 63) は byte0 の上位2bitを跨ぐため、256 バケット (byte0 = 0..255) に
   * 再分配してバケット単位にソートすることで全件単一配列を作らず厳密な全体辞書順を得る。
   */
  _buildSortedBuckets256() {
    const buckets = Array.from({ length: 256 }, () => []);
    for (let s = 0; s < SHARD_COUNT; s++) {
      for (const [keyLatin1, entry] of this.shards[s].entries()) {
        const b0 = keyLatin1.charCodeAt(0) & 0xff;
        buckets[b0].push([keyLatin1, entry]);
      }
    }
    for (let b = 0; b < 256; b++) {
      buckets[b].sort((a, c) => (a[0] < c[0] ? -1 : a[0] > c[0] ? 1 : 0));
    }
    return buckets;
  }

  /**
   * ソート済みのバイナリ前例パック (.lpd) をファイルへ書き出す。
   */
  writeToFile(outPath, meta = {}) {
    const buckets = this._buildSortedBuckets256();
    let positionCount = 0;
    let totalPayloadBytes = 0;
    for (let b = 0; b < 256; b++) {
      const list = buckets[b];
      positionCount += list.length;
      for (let i = 0; i < list.length; i++) {
        totalPayloadBytes += this._payloadByteLength(list[i][1]);
      }
    }
    const gameCount = this.games.length;

    const fullMeta = {
      id: meta.id || 'floodgate-pack',
      name: meta.name || 'Floodgate R3000+',
      source: meta.source || 'floodgate',
      years: meta.years || [],
      minRating: meta.minRating || 3000,
      ...(this.maxIndexPly > 0 ? { maxIndexPly: this.maxIndexPly } : {}),
      gameCount,
      positionCount,
      generatedAt: meta.generatedAt || new Date().toISOString(),
    };
    const metaBuf = Buffer.from(JSON.stringify(fullMeta), 'utf8');
    const alignedMetaLen = align8(metaBuf.length);

    let totalGameBytes = 0;
    for (let i = 0; i < gameCount; i++) {
      totalGameBytes += this.games[i].length;
    }

    const posIndexOffset = BigInt(HEADER_SIZE + alignedMetaLen);
    const posPayloadOffset = posIndexOffset + BigInt(positionCount) * BigInt(POS_INDEX_RECORD_SIZE);
    const gameIndexOffset = posPayloadOffset + BigInt(align8(totalPayloadBytes));
    const gameDataOffset = gameIndexOffset + BigInt(gameCount) * BigInt(GAME_INDEX_RECORD_SIZE);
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

      // 1. Position Index (4096件単位チャンク書き出し)
      const indexChunk = Buffer.allocUnsafe(4096 * POS_INDEX_RECORD_SIZE);
      let chunkCount = 0;
      let relPayloadOff = 0n;
      for (let b = 0; b < 256; b++) {
        const list = buckets[b];
        for (let i = 0; i < list.length; i++) {
          const [keyLatin1, entry] = list[i];
          const pLen = this._payloadByteLength(entry);
          const base = chunkCount * POS_INDEX_RECORD_SIZE;
          indexChunk.write(keyLatin1, base, 32, 'latin1');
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
      }
      if (chunkCount > 0) {
        fs.writeSync(fd, indexChunk.subarray(0, chunkCount * POS_INDEX_RECORD_SIZE));
      }

      // 2. Position Payloads (1 MiB 再利用バッファでストリーム書き出し)
      const PAYLOAD_CHUNK_CAP = 1024 * 1024;
      let payloadChunk = Buffer.allocUnsafe(PAYLOAD_CHUNK_CAP);
      let payloadUsed = 0;
      for (let b = 0; b < 256; b++) {
        const list = buckets[b];
        for (let i = 0; i < list.length; i++) {
          const entry = list[i][1];
          const pLen = this._payloadByteLength(entry);
          if (pLen > payloadChunk.length) {
            if (payloadUsed > 0) {
              fs.writeSync(fd, payloadChunk.subarray(0, payloadUsed));
              payloadUsed = 0;
            }
            payloadChunk = Buffer.allocUnsafe(pLen);
          } else if (payloadUsed + pLen > payloadChunk.length) {
            fs.writeSync(fd, payloadChunk.subarray(0, payloadUsed));
            payloadUsed = 0;
          }
          payloadUsed += this._writePositionPayloadInto(entry, payloadChunk, payloadUsed);
        }
      }
      if (payloadUsed > 0) {
        fs.writeSync(fd, payloadChunk.subarray(0, payloadUsed));
      }
      const payloadPad = align8(totalPayloadBytes) - totalPayloadBytes;
      if (payloadPad > 0) fs.writeSync(fd, Buffer.alloc(payloadPad));

      // 3. Game Index (4096件単位チャンク書き出し)
      const gameIdxChunk = Buffer.allocUnsafe(4096 * GAME_INDEX_RECORD_SIZE);
      let gChunkCount = 0;
      let relGameOff = 0n;
      for (let i = 0; i < gameCount; i++) {
        const gLen = this.games[i].length;
        const base = gChunkCount * GAME_INDEX_RECORD_SIZE;
        gameIdxChunk.writeBigUInt64LE(relGameOff, base);
        gameIdxChunk.writeUInt32LE(gLen >>> 0, base + 8);
        relGameOff += BigInt(gLen);
        gChunkCount++;
        if (gChunkCount === 4096) {
          fs.writeSync(fd, gameIdxChunk);
          gChunkCount = 0;
        }
      }
      if (gChunkCount > 0) {
        fs.writeSync(fd, gameIdxChunk.subarray(0, gChunkCount * GAME_INDEX_RECORD_SIZE));
      }

      // 4. Game Data (1 MiB チャンクまとめ書き)
      let gameWriteUsed = 0;
      for (let i = 0; i < gameCount; i++) {
        const gBuf = this.games[i];
        if (gBuf.length >= PAYLOAD_CHUNK_CAP) {
          if (gameWriteUsed > 0) {
            fs.writeSync(fd, payloadChunk.subarray(0, gameWriteUsed));
            gameWriteUsed = 0;
          }
          fs.writeSync(fd, gBuf);
        } else {
          if (gameWriteUsed + gBuf.length > payloadChunk.length) {
            fs.writeSync(fd, payloadChunk.subarray(0, gameWriteUsed));
            gameWriteUsed = 0;
          }
          gBuf.copy(payloadChunk, gameWriteUsed);
          gameWriteUsed += gBuf.length;
        }
      }
      if (gameWriteUsed > 0) {
        fs.writeSync(fd, payloadChunk.subarray(0, gameWriteUsed));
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
