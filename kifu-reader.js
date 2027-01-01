'use strict';
// Linea Connector — 棋譜・ZIP リーダー (外部依存ゼロ)
// 対応形式: .csa (P1-P9/PI/P+/P-/00AL, 'black_rate/'white_rate/'summary),
//           .kif / .kifu (平手・駒落ち・BOD・変化：N手 ネスト分岐・# Linea-Record:),
//           .ki2 / .ki2u (▲△指し手列),
//           .zip (Store / Deflate, UTF-8 / Shift_JIS ファイル名)

const path = require('path');
const zlib = require('zlib');
const {
  sfenToPackedSfen,
  packedSfenToSfen,
  packedSfenToBytes,
  parseBoard,
  parseHands,
  boardToSFEN,
  handsToSFEN,
} = require('./packed-sfen');
const { toYaneMove16 } = require('./book-ybb');

const HIRATE_SFEN = 'lnsgkgsnl/1r5b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL b - 1';
const SUPPORTED_KIFU_EXTS = new Set(['.kif', '.kifu', '.ki2', '.ki2u', '.csa']);

const utf8FatalDecoder = new TextDecoder('utf-8', { fatal: true });
let sjisDecoder = null;
function getSjisDecoder() {
  if (!sjisDecoder) sjisDecoder = new TextDecoder('shift_jis');
  return sjisDecoder;
}

/** Buffer → 文字列 (BOM / UTF-8 / Shift_JIS 自動判別) */
function decodeTextBuffer(buf) {
  if (!buf || buf.length === 0) return '';
  const u8 = buf instanceof Uint8Array ? buf : new Uint8Array(buf);
  if (u8.length >= 3 && u8[0] === 0xef && u8[1] === 0xbb && u8[2] === 0xbf) {
    return new TextDecoder('utf-8').decode(u8.subarray(3));
  }
  if (u8.length >= 2 && u8[0] === 0xff && u8[1] === 0xfe) {
    return new TextDecoder('utf-16le').decode(u8.subarray(2));
  }
  if (u8.length >= 2 && u8[0] === 0xfe && u8[1] === 0xff) {
    return new TextDecoder('utf-16be').decode(u8.subarray(2));
  }
  try {
    return utf8FatalDecoder.decode(u8);
  } catch (_) {
    return getSjisDecoder().decode(u8);
  }
}

function dosToEpochMs(dosTime, dosDate) {
  const year = ((dosDate >> 9) & 0x7f) + 1980;
  const month = Math.max(1, (dosDate >> 5) & 0x0f) - 1;
  const day = Math.max(1, dosDate & 0x1f);
  const hours = (dosTime >> 11) & 0x1f;
  const minutes = (dosTime >> 5) & 0x3f;
  const seconds = (dosTime & 0x1f) * 2;
  const t = new Date(year, month, day, hours, minutes, seconds).getTime();
  return Number.isFinite(t) ? t : 0;
}

/**
 * ZIP バイナリから対応棋譜エントリを展開する。
 * @param {Buffer|Uint8Array} zipBuf
 * @param {{ filterEntryName?: (entryName: string) => boolean }} [opts]
 * @returns {Array<{ entryName: string, buffer: Buffer, mtimeMs: number }>}
 */
function extractZipBuffers(zipBuf, opts = {}) {
  const buf = Buffer.isBuffer(zipBuf) ? zipBuf : Buffer.from(zipBuf.buffer, zipBuf.byteOffset, zipBuf.byteLength);
  if (buf.length < 22) throw new Error('Invalid ZIP: file too short');

  let eocdOffset = -1;
  const minEocd = Math.max(0, buf.length - 65557);
  for (let i = buf.length - 22; i >= minEocd; i--) {
    if (buf.readUInt32LE(i) === 0x06054b50) {
      eocdOffset = i;
      break;
    }
  }
  if (eocdOffset < 0) throw new Error('Invalid ZIP: EOCD not found');

  const totalEntries = buf.readUInt16LE(eocdOffset + 10);
  const centralOffset = buf.readUInt32LE(eocdOffset + 16);
  const out = [];
  let ptr = centralOffset;

  for (let i = 0; i < totalEntries && ptr + 46 <= buf.length; i++) {
    if (buf.readUInt32LE(ptr) !== 0x02014b50) break;
    const flags = buf.readUInt16LE(ptr + 8);
    const method = buf.readUInt16LE(ptr + 10);
    const dosTime = buf.readUInt16LE(ptr + 12);
    const dosDate = buf.readUInt16LE(ptr + 14);
    const compSize = buf.readUInt32LE(ptr + 20);
    const nameLen = buf.readUInt16LE(ptr + 28);
    const extraLen = buf.readUInt16LE(ptr + 30);
    const commentLen = buf.readUInt16LE(ptr + 32);
    const localOffset = buf.readUInt32LE(ptr + 42);

    const nameSlice = buf.subarray(ptr + 46, ptr + 46 + nameLen);
    ptr += 46 + nameLen + extraLen + commentLen;

    let entryName;
    if (flags & 0x0800) {
      entryName = nameSlice.toString('utf8');
    } else {
      entryName = decodeTextBuffer(nameSlice);
    }
    entryName = entryName.replace(/\\/g, '/');
    if (entryName.endsWith('/')) continue;
    const ext = path.posix.extname(entryName).toLowerCase();
    if (!SUPPORTED_KIFU_EXTS.has(ext)) continue;
    if (opts.filterEntryName && !opts.filterEntryName(entryName)) continue;

    if (localOffset + 30 > buf.length || buf.readUInt32LE(localOffset) !== 0x04034b50) continue;
    const localNameLen = buf.readUInt16LE(localOffset + 26);
    const localExtraLen = buf.readUInt16LE(localOffset + 28);
    const dataStart = localOffset + 30 + localNameLen + localExtraLen;
    if (dataStart + compSize > buf.length) continue;
    const compSlice = buf.subarray(dataStart, dataStart + compSize);

    let dataBuf;
    if (method === 0) {
      dataBuf = Buffer.from(compSlice);
    } else if (method === 8) {
      dataBuf = zlib.inflateRawSync(compSlice);
    } else {
      continue;
    }

    out.push({
      entryName,
      buffer: dataBuf,
      mtimeMs: dosToEpochMs(dosTime, dosDate),
    });
  }
  return out;
}

/** SFEN を PackedSfen 往復で正準形 (手数=1) に正規化する */
function normalizePositionSfen(sfen) {
  return packedSfenToSfen(sfenToPackedSfen(sfen), 1);
}

// =====================================================================
// 盤面状態 & 合法移動ヘルパー (81マス配列: index = rank*9 + fileIdx, file = 9 - fileIdx)
// =====================================================================

const CSA_TO_BASE = {
  FU: { type: 'P', promoted: false },
  KY: { type: 'L', promoted: false },
  KE: { type: 'N', promoted: false },
  GI: { type: 'S', promoted: false },
  KI: { type: 'G', promoted: false },
  KA: { type: 'B', promoted: false },
  HI: { type: 'R', promoted: false },
  OU: { type: 'K', promoted: false },
  TO: { type: 'P', promoted: true },
  NY: { type: 'L', promoted: true },
  NK: { type: 'N', promoted: true },
  NG: { type: 'S', promoted: true },
  UM: { type: 'B', promoted: true },
  RY: { type: 'R', promoted: true },
};

const PIECE_MAX_COUNTS = { P: 18, L: 4, N: 4, S: 4, G: 4, B: 2, R: 2 };

const HANDICAP_SFENS = {
  '平手': HIRATE_SFEN,
  '香落ち': 'lnsgkgsn1/1r5b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL w - 1',
  '右香落ち': '1nsgkgsnl/1r5b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL w - 1',
  '角落ち': 'lnsgkgsnl/1r7/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL w - 1',
  '飛車落ち': 'lnsgkgsnl/7b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL w - 1',
  '飛香落ち': 'lnsgkgsn1/7b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL w - 1',
  '二枚落ち': 'lnsgkgsnl/9/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL w - 1',
  '四枚落ち': '1nsgkgsn1/9/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL w - 1',
  '六枚落ち': '2sgkgs2/9/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL w - 1',
  '八枚落ち': '3gkg3/9/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL w - 1',
  '十枚落ち': '4k4/9/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL w - 1',
};

function createEmptyHands() {
  return {
    b: { P: 0, L: 0, N: 0, S: 0, G: 0, B: 0, R: 0 },
    w: { P: 0, L: 0, N: 0, S: 0, G: 0, B: 0, R: 0 },
  };
}

function createStateFromSfen(sfen = HIRATE_SFEN) {
  const parts = String(sfen || HIRATE_SFEN).trim().split(/\s+/);
  const { board } = parseBoard(parts[0]);
  const turn = parts[1] === 'w' ? 'w' : 'b';
  const hands = parseHands(parts[2] || '-');
  return { board, turn, hands, lastTo: -1 };
}

function cloneState(state) {
  return {
    board: state.board.map((p) => (p ? { ...p } : undefined)),
    turn: state.turn,
    hands: {
      b: { ...state.hands.b },
      w: { ...state.hands.w },
    },
    lastTo: state.lastTo,
  };
}

function stateToSfen(state) {
  return `${boardToSFEN(state.board)} ${state.turn} ${handsToSFEN(state.hands)} 1`;
}

function sqIndex(file, rank) {
  if (file < 1 || file > 9 || rank < 1 || rank > 9) return -1;
  return (rank - 1) * 9 + (9 - file);
}

function indexToFileRank(idx) {
  const rank = Math.trunc(idx / 9) + 1;
  const file = 9 - (idx % 9);
  return { file, rank };
}

function fileRankToUsi(file, rank) {
  return `${file}${String.fromCharCode(96 + rank)}`;
}

function applyUsiMoveOnState(state, usi) {
  const mover = state.turn;
  if (usi[1] === '*') {
    const type = usi[0];
    const file = usi.charCodeAt(2) - 48;
    const rank = usi.charCodeAt(3) - 96;
    const to = sqIndex(file, rank);
    if (to < 0 || state.board[to]) return false;
    if (!state.hands[mover][type] || state.hands[mover][type] <= 0) return false;
    state.hands[mover][type]--;
    state.board[to] = { type, color: mover, promoted: false };
    state.lastTo = to;
    state.turn = mover === 'b' ? 'w' : 'b';
    return true;
  }

  const fromFile = usi.charCodeAt(0) - 48;
  const fromRank = usi.charCodeAt(1) - 96;
  const toFile = usi.charCodeAt(2) - 48;
  const toRank = usi.charCodeAt(3) - 96;
  const promote = usi.length === 5 && usi[4] === '+';
  const from = sqIndex(fromFile, fromRank);
  const to = sqIndex(toFile, toRank);
  if (from < 0 || to < 0) return false;
  const piece = state.board[from];
  if (!piece || piece.color !== mover) return false;
  if (promote && (piece.promoted || piece.type === 'K' || piece.type === 'G')) return false;
  const target = state.board[to];
  if (target) {
    if (target.color === mover) return false;
    if (target.type !== 'K') state.hands[mover][target.type]++;
  }
  state.board[from] = undefined;
  state.board[to] = { type: piece.type, color: mover, promoted: piece.promoted || promote };
  state.lastTo = to;
  state.turn = mover === 'b' ? 'w' : 'b';
  return true;
}

/** 駒の利き判定 (KI2 の移動元解決用) */
function canPieceReach(board, fromIdx, toIdx, piece) {
  if (fromIdx === toIdx) return false;
  const from = indexToFileRank(fromIdx);
  const to = indexToFileRank(toIdx);
  // 先手: rank が減る方向が前(dy = to.rank - from.rank === -1)。盤上の file は左が9、右が1
  const forward = piece.color === 'b' ? -1 : 1;
  const df = to.file - from.file;
  const dr = to.rank - from.rank;
  const adf = Math.abs(df);
  const adr = Math.abs(dr);

  const isPathClear = () => {
    const sf = Math.sign(df);
    const sr = Math.sign(dr);
    let cf = from.file + sf;
    let cr = from.rank + sr;
    while (cf !== to.file || cr !== to.rank) {
      if (board[sqIndex(cf, cr)]) return false;
      cf += sf;
      cr += sr;
    }
    return true;
  };

  const goldLike = () =>
    (adr <= 1 && adf <= 1) && !(dr === -forward && adf === 1);

  if (piece.promoted) {
    if (piece.type === 'B') {
      return (adf === adr && isPathClear()) || (adf + adr === 1);
    }
    if (piece.type === 'R') {
      return ((df === 0 || dr === 0) && isPathClear()) || (adf === 1 && adr === 1);
    }
    return goldLike();
  }

  switch (piece.type) {
    case 'P':
      return df === 0 && dr === forward;
    case 'L':
      return df === 0 && Math.sign(dr) === forward && isPathClear();
    case 'N':
      return adf === 1 && dr === 2 * forward;
    case 'S':
      return (dr === forward && adf <= 1) || (dr === -forward && adf === 1);
    case 'G':
      return goldLike();
    case 'K':
      return adf <= 1 && adr <= 1;
    case 'B':
      return adf === adr && isPathClear();
    case 'R':
      return (df === 0 || dr === 0) && isPathClear();
    default:
      return false;
  }
}

function parseLineaRecordTag(text) {
  const m = text.match(/^\s*#\s*Linea-Record:\s*(history|library):([^\s\r\n]+)/m);
  if (!m) return null;
  return { source: m[1], recordId: m[2] };
}

function parseDateToEpochSec(raw) {
  if (!raw) return 0;
  const m = String(raw).trim().match(/^(\d{4})[/-](\d{1,2})[/-](\d{1,2})(?:\s+(\d{1,2}):(\d{1,2})(?::(\d{1,2}))?)?/);
  if (!m) return 0;
  const d = new Date(
    Number(m[1]),
    Number(m[2]) - 1,
    Number(m[3]),
    Number(m[4] || 0),
    Number(m[5] || 0),
    Number(m[6] || 0),
  );
  const ms = d.getTime();
  return Number.isFinite(ms) && ms > 0 ? Math.floor(ms / 1000) : 0;
}

function buildPositionsFromLines(initialSfen, mainUsiMoves, branches) {
  const startSfen = initialSfen || HIRATE_SFEN;
  const childrenByParent = new Map();
  for (const br of branches || []) {
    const parentKey = br.parentBranchId || '';
    if (!childrenByParent.has(parentKey)) childrenByParent.set(parentKey, new Map());
    const byPly = childrenByParent.get(parentKey);
    if (!byPly.has(br.branchPoint)) byPly.set(br.branchPoint, []);
    byPly.get(br.branchPoint).push(br);
  }

  const positions = [];
  const queue = [{ branch: null, startState: createStateFromSfen(startSfen) }];

  for (let q = 0; q < queue.length; q++) {
    const { branch, startState } = queue[q];
    const state = cloneState(startState);
    const branchId = branch ? branch.id : null;
    const branchName = branch ? branch.name : '';
    const basePly = branch ? branch.branchPoint : 0;
    const moves = branch ? branch.usiMoves : mainUsiMoves;
    const childMap = childrenByParent.get(branchId || '');

    for (let i = 0; i <= moves.length; i++) {
      const ply = basePly + i;
      if (childMap && childMap.has(ply)) {
        for (const child of childMap.get(ply)) {
          queue.push({ branch: child, startState: cloneState(state) });
        }
      }

      const sfen = stateToSfen(state);
      let packedBytes = null;
      try {
        packedBytes = packedSfenToBytes(sfenToPackedSfen(sfen));
      } catch (_) {
        packedBytes = null;
      }
      if (packedBytes) {
        const cont = moves.slice(i, i + 6);
        positions.push({
          packedBytes,
          sfen,
          branchId,
          branchName,
          ply,
          nextUsi: cont[0] || '',
          nextMove16: cont[0] ? toYaneMove16(cont[0]) : 0,
          continuation: cont.join(' '),
          contMove16s: cont.map((u) => toYaneMove16(u)),
        });
      }

      if (i === moves.length) break;
      if (!applyUsiMoveOnState(state, moves[i])) break;
    }
  }
  return positions;
}

// =====================================================================
// CSA パーサー (Floodgate P1-P9 / PI / P+ / P- / 00AL / レート / 終局対応)
// =====================================================================

const CSA_END_REASON_MAP = {
  TORYO: 'resign',
  TSUMI: 'checkmate',
  TIME_UP: 'timeout',
  ILLEGAL_MOVE: 'foul_lose',
  KACHI: 'nyugyoku',
  SENNICHITE: 'sennichite',
  JISHOGI: 'jishogi',
  CHUDAN: 'interrupt',
};

function parseCsaText(text, fallbackMeta = {}) {
  const tag = parseLineaRecordTag(text);
  let senteName = '';
  let goteName = '';
  let senteRate = null;
  let goteRate = null;
  let event = '';
  let playedAtSec = 0;
  let summaryLine = '';

  const statements = [];
  for (const rawRow of text.split(/\r\n?|\n/)) {
    const trimmedRow = rawRow.trim();
    if (!trimmedRow || trimmedRow.startsWith('#')) continue;
    if (trimmedRow.startsWith("'")) {
      const br = trimmedRow.match(/^'black_rate:.*:(-?\d+(?:\.\d+)?)\s*$/);
      if (br) {
        senteRate = Math.round(Number(br[1]));
        continue;
      }
      const wr = trimmedRow.match(/^'white_rate:.*:(-?\d+(?:\.\d+)?)\s*$/);
      if (wr) {
        goteRate = Math.round(Number(wr[1]));
        continue;
      }
      if (trimmedRow.startsWith("'summary:")) {
        summaryLine = trimmedRow.slice("'summary:".length).trim();
      }
      continue;
    }

    if (trimmedRow.startsWith('$START_TIME:')) {
      playedAtSec = parseDateToEpochSec(trimmedRow.slice('$START_TIME:'.length));
      continue;
    }
    if (trimmedRow.startsWith('$EVENT:')) {
      event = trimmedRow.slice('$EVENT:'.length).trim();
      continue;
    }
    if (trimmedRow.startsWith('N+')) {
      senteName = trimmedRow.slice(2).trim();
      continue;
    }
    if (trimmedRow.startsWith('N-')) {
      goteName = trimmedRow.slice(2).trim();
      continue;
    }

    for (const part of rawRow.split(',')) {
      const tok = part.trim();
      if (tok.startsWith("'")) break;
      if (!tok) continue;
      if (tok.startsWith('N+')) { senteName = tok.slice(2).trim(); continue; }
      if (tok.startsWith('N-')) { goteName = tok.slice(2).trim(); continue; }
      if (tok.startsWith('$START_TIME:')) { playedAtSec = parseDateToEpochSec(tok.slice(12)); continue; }
      if (tok.startsWith('$EVENT:')) { event = tok.slice(7).trim(); continue; }
      statements.push(tok);
    }
  }

  // 初期盤面の構築
  const hirate = createStateFromSfen(HIRATE_SFEN);
  let board = hirate.board;
  const hands = createEmptyHands();
  let turn = 'b';
  let rankGridStarted = false;
  const deferredAllHands = [];
  let moveStartIdx = 0;

  for (let i = 0; i < statements.length; i++) {
    const st = statements[i];
    if (/^[+-]\d{4}[A-Z]{2}/.test(st) || st.startsWith('%')) {
      moveStartIdx = i;
      break;
    }
    moveStartIdx = i + 1;
    if (st === '+' || st === '-') {
      turn = st === '+' ? 'b' : 'w';
      continue;
    }
    if (st.startsWith('PI')) {
      board = createStateFromSfen(HIRATE_SFEN).board;
      rankGridStarted = false;
      const removals = st.slice(2).match(/[1-9][1-9][A-Z]{2}/g) || [];
      for (const rem of removals) {
        const idx = sqIndex(Number(rem[0]), Number(rem[1]));
        if (idx >= 0) board[idx] = undefined;
      }
      continue;
    }
    const rankMatch = /^P([1-9])(.*)$/.exec(st);
    if (rankMatch) {
      if (!rankGridStarted) {
        board = Array.from({ length: 81 }, () => undefined);
        rankGridStarted = true;
      }
      const rank = Number(rankMatch[1]);
      const cells = rankMatch[2].match(/\*|[+-][A-Z]{2}/g);
      if (!cells || cells.length !== 9) throw new Error(`Invalid CSA rank line: ${st}`);
      for (let col = 0; col < 9; col++) {
        const cell = cells[col];
        const idx = (rank - 1) * 9 + col;
        if (cell === '*') {
          board[idx] = undefined;
        } else {
          const info = CSA_TO_BASE[cell.slice(1)];
          if (!info) throw new Error(`Unknown CSA piece: ${cell}`);
          board[idx] = { type: info.type, color: cell[0] === '+' ? 'b' : 'w', promoted: info.promoted };
        }
      }
      continue;
    }
    const sideMatch = /^P([+-])(.*)$/.exec(st);
    if (sideMatch) {
      const color = sideMatch[1] === '+' ? 'b' : 'w';
      const tokens = sideMatch[2].match(/\d\d[A-Z]{2}/g) || [];
      for (const tok of tokens) {
        const fx = Number(tok[0]);
        const fy = Number(tok[1]);
        const code = tok.slice(2);
        if (fx === 0 && fy === 0 && code === 'AL') {
          deferredAllHands.push(color);
          continue;
        }
        const info = CSA_TO_BASE[code];
        if (!info) throw new Error(`Unknown CSA piece: ${code}`);
        if (fx === 0 && fy === 0) {
          if (info.type !== 'K') hands[color][info.type]++;
        } else {
          if (!rankGridStarted) {
            board = Array.from({ length: 81 }, () => undefined);
            rankGridStarted = true;
          }
          const idx = sqIndex(fx, fy);
          if (idx >= 0) board[idx] = { type: info.type, color, promoted: info.promoted };
        }
      }
    }
  }

  if (deferredAllHands.length > 0) {
    const owner = deferredAllHands[0];
    const used = { P: 0, L: 0, N: 0, S: 0, G: 0, B: 0, R: 0 };
    for (const sq of board) {
      if (sq && sq.type !== 'K') used[sq.type]++;
    }
    for (const c of ['b', 'w']) {
      for (const pt of Object.keys(used)) used[pt] += hands[c][pt];
    }
    for (const [pt, max] of Object.entries(PIECE_MAX_COUNTS)) {
      if (max > used[pt]) hands[owner][pt] += max - used[pt];
    }
  }

  const state = { board, hands, turn, lastTo: -1 };
  const rawStartSfen = stateToSfen(state);
  const initialSfen = rawStartSfen === HIRATE_SFEN ? undefined : rawStartSfen;

  const usiMoves = [];
  let endCommand = '';
  let endSide = '';

  for (let i = moveStartIdx; i < statements.length; i++) {
    const st = statements[i];
    if (st.startsWith('%')) {
      const m = /^%([+-])?([A-Z_]+)/.exec(st);
      if (m) {
        endSide = m[1] || '';
        endCommand = m[2];
      }
      break;
    }
    if (!/^[+-]\d{4}[A-Z]{2}/.test(st)) continue;
    const expectedMark = state.turn === 'b' ? '+' : '-';
    if (st[0] !== expectedMark) break;

    const fx = Number(st[1]);
    const fy = Number(st[2]);
    const tx = Number(st[3]);
    const ty = Number(st[4]);
    const code = st.slice(5, 7);
    const info = CSA_TO_BASE[code];
    if (!info) break;

    let usi;
    if (fx === 0 && fy === 0) {
      usi = `${info.type}*${fileRankToUsi(tx, ty)}`;
    } else {
      const fromPiece = state.board[sqIndex(fx, fy)];
      if (!fromPiece) break;
      const promotedNow = !fromPiece.promoted && info.promoted;
      usi = `${fileRankToUsi(fx, fy)}${fileRankToUsi(tx, ty)}${promotedNow ? '+' : ''}`;
    }
    if (!applyUsiMoveOnState(state, usi)) break;
    usiMoves.push(usi);
  }

  // 勝敗・終局理由の判定 ('summary があれば最優先し、無ければ %コマンドから導出)
  let winner = null;
  let endReason = null;
  let abnormal = false;

  if (summaryLine) {
    const parts = summaryLine.split(':');
    const reasonText = (parts[0] || '').trim().toLowerCase();
    const blackRes = (parts[1] || '').trim().split(/\s+/).pop();
    const whiteRes = (parts[2] || '').trim().split(/\s+/).pop();
    if (blackRes === 'win' && whiteRes === 'lose') winner = 'sente';
    else if (blackRes === 'lose' && whiteRes === 'win') winner = 'gote';
    else if (blackRes === 'draw' && whiteRes === 'draw') winner = 'draw';

    if (reasonText === 'toryo') endReason = 'resign';
    else if (reasonText === 'time up') endReason = 'timeout';
    else if (reasonText === 'kachi') endReason = 'nyugyoku';
    else if (reasonText === 'sennichite') endReason = 'sennichite';
    else if (reasonText === 'jishogi') endReason = 'jishogi';
    else if (reasonText.includes('illegal')) endReason = 'foul_lose';
    else if (reasonText === 'abnormal' || reasonText === 'chudan' || reasonText === 'max_moves') {
      abnormal = true;
    }
  }

  if (!endReason && endCommand) {
    if (endCommand === 'ILLEGAL_ACTION' && endSide) {
      const offender = endSide === '+' ? 'b' : 'w';
      winner = offender === 'b' ? 'gote' : 'sente';
      endReason = offender === state.turn ? 'foul_lose' : 'foul_win';
    } else {
      endReason = CSA_END_REASON_MAP[endCommand] || null;
      if (endCommand === 'CHUDAN') abnormal = true;
      if (!winner) {
        if (endCommand === 'TORYO' || endCommand === 'TSUMI' || endCommand === 'TIME_UP' || endCommand === 'ILLEGAL_MOVE') {
          winner = state.turn === 'b' ? 'gote' : 'sente';
        } else if (endCommand === 'KACHI') {
          winner = state.turn === 'b' ? 'sente' : 'gote';
        } else if (endCommand === 'SENNICHITE' || endCommand === 'JISHOGI' || endCommand === 'HIKIWAKE') {
          winner = 'draw';
        }
      }
    }
  }

  const source = tag?.source || fallbackMeta.source || 'history';
  const recordId = tag?.recordId || fallbackMeta.recordId || event || fallbackMeta.fileName || 'csa';
  if (!playedAtSec && fallbackMeta.mtimeMs) {
    playedAtSec = Math.floor(fallbackMeta.mtimeMs / 1000);
  }
  const title =
    fallbackMeta.title ||
    (senteName || goteName ? `${senteName || '先手'} vs ${goteName || '後手'}` : (fallbackMeta.fileName || 'CSA'));

  const includePositions = fallbackMeta.includePositions !== false;
  const positions = includePositions ? buildPositionsFromLines(initialSfen, usiMoves, []) : [];

  return {
    format: 'csa',
    source,
    recordId,
    title,
    senteName,
    goteName,
    senteRate,
    goteRate,
    event,
    winner,
    endReason,
    abnormal,
    playedAtSec,
    initialSfen,
    usiMoves,
    branches: [],
    comments: {},
    positions,
  };
}

// =====================================================================
// KIF / KI2 パーサー (BOD・駒落ち・変化：N手 ネスト分岐・KI2 移動元推論対応)
// =====================================================================

const ZEN_DIGITS = { '１': 1, '２': 2, '３': 3, '４': 4, '５': 5, '６': 6, '７': 7, '８': 8, '９': 9 };
const KANJI_DIGITS = { '一': 1, '二': 2, '三': 3, '四': 4, '五': 5, '六': 6, '七': 7, '八': 8, '九': 9, '十': 10 };

const KIF_PIECE_TOKENS = [
  ['成銀', 'S', true],
  ['成桂', 'N', true],
  ['成香', 'L', true],
  ['王', 'K', false],
  ['玉', 'K', false],
  ['飛', 'R', false],
  ['龍', 'R', true],
  ['竜', 'R', true],
  ['角', 'B', false],
  ['馬', 'B', true],
  ['金', 'G', false],
  ['銀', 'S', false],
  ['全', 'S', true],
  ['桂', 'N', false],
  ['圭', 'N', true],
  ['香', 'L', false],
  ['杏', 'L', true],
  ['歩', 'P', false],
  ['と', 'P', true],
];

const KIF_TERMINALS = {
  '投了': { reason: 'resign', loserIsTurn: true },
  '詰み': { reason: 'checkmate', loserIsTurn: true },
  '切れ負け': { reason: 'timeout', loserIsTurn: true },
  '時間切れ': { reason: 'timeout', loserIsTurn: true },
  '反則負け': { reason: 'foul_lose', loserIsTurn: true },
  '反則勝ち': { reason: 'foul_win', winnerIsTurn: true },
  '入玉勝ち': { reason: 'nyugyoku', winnerIsTurn: true },
  '千日手': { reason: 'sennichite', draw: true },
  '持将棋': { reason: 'jishogi', draw: true },
  '中断': { reason: 'interrupt', abnormal: true },
};

function parseKanjiCount(str) {
  if (!str) return 1;
  let val = 0;
  for (const ch of str.trim()) {
    if (ch === '十') val = val === 0 ? 10 : val * 10;
    else if (KANJI_DIGITS[ch]) val += KANJI_DIGITS[ch];
    else if (ch >= '0' && ch <= '9') val = val * 10 + Number(ch);
  }
  return val || 1;
}

function parseBodHand(line, handObj) {
  const idx = line.indexOf('：') >= 0 ? line.indexOf('：') : line.indexOf(':');
  if (idx < 0) return;
  const body = line.slice(idx + 1).trim();
  if (!body || body.startsWith('なし')) return;
  for (const token of body.split(/[\s　]+/)) {
    if (!token) continue;
    for (const [kanji, type] of KIF_PIECE_TOKENS) {
      if (token.startsWith(kanji) && type !== 'K') {
        handObj[type] += parseKanjiCount(token.slice(kanji.length));
        break;
      }
    }
  }
}

function parseBodInitialSfen(lines) {
  const rankLines = new Map();
  const hands = createEmptyHands();
  let turn = 'b';

  for (const raw of lines) {
    const line = raw.trim();
    if (/^(?:後手|上手)の持駒[：:]/.test(line)) {
      parseBodHand(line, hands.w);
      continue;
    }
    if (/^(?:先手|下手)の持駒[：:]/.test(line)) {
      parseBodHand(line, hands.b);
      continue;
    }
    if (line === '後手番' || line === '上手番') {
      turn = 'w';
      continue;
    }
    if (line === '先手番' || line === '下手番') {
      turn = 'b';
      continue;
    }
    const rm = /^\|(.+)\|([一二三四五六七八九])$/.exec(line);
    if (rm) {
      rankLines.set(KANJI_DIGITS[rm[2]], rm[1]);
    }
  }

  if (rankLines.size !== 9) return null;
  const board = Array.from({ length: 81 }, () => undefined);
  for (let rank = 1; rank <= 9; rank++) {
    const rowStr = rankLines.get(rank);
    let pos = 0;
    for (let col = 0; col < 9; col++) {
      let color = 'b';
      if (rowStr[pos] === 'v' || rowStr[pos] === 'V') {
        color = 'w';
        pos++;
      } else if (rowStr[pos] === ' ' || rowStr[pos] === '　') {
        pos++;
      }
      const ch = rowStr[pos++];
      if (!ch || ch === '・' || ch === '.' || ch === ' ') {
        board[(rank - 1) * 9 + col] = undefined;
      } else {
        const hit = KIF_PIECE_TOKENS.find(([k]) => k.length === 1 && k === ch);
        if (hit) {
          board[(rank - 1) * 9 + col] = { type: hit[1], color, promoted: hit[2] };
        }
      }
    }
  }
  return stateToSfen({ board, hands, turn, lastTo: -1 });
}

function parseCoordPair(text, offset = 0) {
  const c1 = text[offset];
  const c2 = text[offset + 1];
  const file = ZEN_DIGITS[c1] || (c1 >= '1' && c1 <= '9' ? Number(c1) : 0);
  const rank = KANJI_DIGITS[c2] || (c2 >= '1' && c2 <= '9' ? Number(c2) : 0);
  if (file >= 1 && file <= 9 && rank >= 1 && rank <= 9) {
    return { file, rank, len: 2 };
  }
  return null;
}

/** KIF 指し手本文 (例: "７六歩(77)" / "同　銀成(43)" / "５五角打") → USI */
function parseKifMoveBodyToUsi(movePart, state) {
  const clean = movePart.trim().split(/[\s　(（]/)[0] || '';
  const parenMatch = movePart.match(/\((\d)(\d)\)/);

  let cursor = 0;
  let toFile = 0;
  let toRank = 0;

  if (movePart.trim().startsWith('同')) {
    if (state.lastTo < 0) return null;
    const prev = indexToFileRank(state.lastTo);
    toFile = prev.file;
    toRank = prev.rank;
    const trimmed = movePart.trim();
    cursor = 1;
    while (trimmed[cursor] === ' ' || trimmed[cursor] === '　') cursor++;
    return resolveKifOrKi2PieceAndSource(trimmed.slice(cursor), toFile, toRank, parenMatch, state);
  }

  const trimmed = movePart.trim();
  const coord = parseCoordPair(trimmed, 0);
  if (!coord) return null;
  toFile = coord.file;
  toRank = coord.rank;
  return resolveKifOrKi2PieceAndSource(trimmed.slice(coord.len), toFile, toRank, parenMatch, state);
}

function resolveKifOrKi2PieceAndSource(restText, toFile, toRank, parenMatch, state) {
  // 時間表記など空白以降を切り落とす
  const head = restText.split(/[\s　(（]/)[0] || '';
  let matched = null;
  for (const tok of KIF_PIECE_TOKENS) {
    if (head.startsWith(tok[0])) {
      matched = tok;
      break;
    }
  }
  if (!matched) return null;
  const [pieceKanji, pieceType, pieceAlreadyPromoted] = matched;
  const modifiers = head.slice(pieceKanji.length);

  if (parenMatch) {
    const fromFile = Number(parenMatch[1]);
    const fromRank = Number(parenMatch[2]);
    const promote = modifiers.includes('成') && !modifiers.includes('不成');
    return `${fileRankToUsi(fromFile, fromRank)}${fileRankToUsi(toFile, toRank)}${promote ? '+' : ''}`;
  }

  if (modifiers.includes('打')) {
    return `${pieceType}*${fileRankToUsi(toFile, toRank)}`;
  }

  // KI2 (または座標省略 KIF): 盤上の合法候補と持ち駒から一意特定
  const toIdx = sqIndex(toFile, toRank);
  const mover = state.turn;
  const promote = modifiers.includes('成') && !modifiers.includes('不成');
  const candidates = [];

  for (let idx = 0; idx < 81; idx++) {
    const p = state.board[idx];
    if (!p || p.color !== mover) continue;
    if (p.type !== pieceType || p.promoted !== pieceAlreadyPromoted) continue;
    if (canPieceReach(state.board, idx, toIdx, p)) {
      candidates.push(idx);
    }
  }

  if (candidates.length === 0) {
    // 盤上から動ける駒がなければ持ち駒からの打ち (KI2 では「打」が省略される)
    if (!pieceAlreadyPromoted && state.hands[mover][pieceType] > 0 && !state.board[toIdx]) {
      return `${pieceType}*${fileRankToUsi(toFile, toRank)}`;
    }
    return null;
  }

  let chosen = candidates[0];
  if (candidates.length > 1) {
    const forward = mover === 'b' ? -1 : 1;
    // 先手から見て右=小さい筋(file小), 左=大きい筋(file大); 後手はその逆
    const filtered = candidates.filter((idx) => {
      const f = indexToFileRank(idx);
      const dr = toRank - f.rank; // forward と同符号なら「上/行」、逆符号なら「引」、0なら「寄」
      const df = toFile - f.file;
      if (modifiers.includes('直') && !(f.file === toFile && dr === forward)) return false;
      if ((modifiers.includes('上') || modifiers.includes('行')) && Math.sign(dr) !== forward) return false;
      if (modifiers.includes('引') && Math.sign(dr) !== -forward) return false;
      if (modifiers.includes('寄') && dr !== 0) return false;
      if (modifiers.includes('右')) {
        // 先手: 右から動く = 移動元の file が他の候補より小さい (mover==='b' ? f.file < toFile or min file)
        const isRightSide = mover === 'b' ? f.file < toFile || df > 0 : f.file > toFile || df < 0;
        if (!isRightSide && candidates.some((o) => (mover === 'b' ? indexToFileRank(o).file < f.file : indexToFileRank(o).file > f.file))) {
          return false;
        }
      }
      if (modifiers.includes('左')) {
        const isLeftSide = mover === 'b' ? f.file > toFile || df < 0 : f.file < toFile || df > 0;
        if (!isLeftSide && candidates.some((o) => (mover === 'b' ? indexToFileRank(o).file > f.file : indexToFileRank(o).file < f.file))) {
          return false;
        }
      }
      return true;
    });
    if (filtered.length > 0) chosen = filtered[0];
  }

  const from = indexToFileRank(chosen);
  return `${fileRankToUsi(from.file, from.rank)}${fileRankToUsi(toFile, toRank)}${promote ? '+' : ''}`;
}

function parseKifText(text, fallbackMeta = {}) {
  const tag = parseLineaRecordTag(text);
  const rawLines = text.split(/\r\n?|\n/);

  let senteName = '';
  let goteName = '';
  let titleHeader = '';
  let event = '';
  let handicap = '';
  let playedAtSec = 0;

  for (const raw of rawLines) {
    const line = raw.trim();
    if (!line || line.startsWith('#') || line.startsWith('*')) continue;
    if (/^\d+\s+/.test(line) || /^[▲△☗☖]/.test(line)) break;
    const sep = line.indexOf('：') >= 0 ? line.indexOf('：') : line.indexOf(':');
    if (sep < 0) continue;
    const key = line.slice(0, sep).trim();
    const val = line.slice(sep + 1).trim();
    if (key === '先手' || key === '下手') senteName = val;
    else if (key === '後手' || key === '上手') goteName = val;
    else if (key === '表題') titleHeader = val;
    else if (key === '棋戦') event = val;
    else if (key === '手合割') handicap = val;
    else if (key === '開始日時') playedAtSec = parseDateToEpochSec(val);
  }

  const bodSfen = parseBodInitialSfen(rawLines);
  const startSfen = bodSfen || HANDICAP_SFENS[handicap] || HIRATE_SFEN;
  const initialSfen = startSfen === HIRATE_SFEN ? undefined : startSfen;

  const mainUsiMoves = [];
  const branches = [];
  const comments = {};
  let winner = null;
  let endReason = null;
  let abnormal = false;

  // ネスト分岐対応の履歴スタック: branchId -> Map<ply, stateBeforePly>
  const stateAtPlyByLine = new Map();
  let currentBranch = null; // null = mainLine, else branch object
  let currentState = createStateFromSfen(startSfen);
  let currentPly = 0;
  const mainStates = new Map([[0, cloneState(currentState)]]);
  stateAtPlyByLine.set('main', mainStates);
  // 出現順のライン履歴 (変化：N手 で直近の親ラインを探す)
  const lineStack = [{ id: null, startPly: 0, states: mainStates }];

  const addComment = (lineKey, ply, commentLine) => {
    if (!comments[lineKey]) comments[lineKey] = {};
    comments[lineKey][ply] = comments[lineKey][ply]
      ? `${comments[lineKey][ply]}\n${commentLine}`
      : commentLine;
  };

  let hasNumberedMoves = false;
  const ki2Chunks = [];

  for (const raw of rawLines) {
    const trimmed = raw.trim();
    if (!trimmed || trimmed.startsWith('#')) continue;

    if (trimmed.startsWith('*')) {
      const lineKey = currentBranch ? currentBranch.id : 'main';
      addComment(lineKey, currentPly, trimmed.slice(1));
      continue;
    }

    const branchHeader = /^変化[：:]\s*(\d+)手/.exec(trimmed);
    if (branchHeader) {
      const targetMoveNum = Number(branchHeader[1]);
      const branchPoint = Math.max(0, targetMoveNum - 1);
      // lineStack の末尾から branchPoint の局面を持つ親ラインを探す
      let parentEntry = lineStack[0];
      for (let s = lineStack.length - 1; s >= 0; s--) {
        if (lineStack[s].states.has(branchPoint)) {
          parentEntry = lineStack[s];
          break;
        }
      }
      // 深い子ラインをポップ
      while (lineStack.length > 1 && lineStack[lineStack.length - 1] !== parentEntry) {
        lineStack.pop();
      }

      const branchId = `b_${branches.length + 1}`;
      const startBranchState = cloneState(parentEntry.states.get(branchPoint));
      const branchStates = new Map([[branchPoint, cloneState(startBranchState)]]);
      const br = {
        id: branchId,
        name: `変化${targetMoveNum}手`,
        branchPoint,
        parentBranchId: parentEntry.id,
        usiMoves: [],
      };
      branches.push(br);
      currentBranch = br;
      currentState = startBranchState;
      currentPly = branchPoint;
      stateAtPlyByLine.set(branchId, branchStates);
      lineStack.push({ id: branchId, startPly: branchPoint, states: branchStates });
      continue;
    }

    // まとめ行: "まで85手で先手の勝ち" 等
    const summaryMatch = /^まで\d+手で(.+)$/.exec(trimmed);
    if (summaryMatch && !currentBranch) {
      const outcome = summaryMatch[1];
      if (outcome.includes('先手の勝ち') || outcome.includes('下手の勝ち')) winner = 'sente';
      else if (outcome.includes('後手の勝ち') || outcome.includes('上手の勝ち')) winner = 'gote';
      else if (outcome.includes('千日手')) { winner = 'draw'; endReason = endReason || 'sennichite'; }
      else if (outcome.includes('持将棋')) { winner = 'draw'; endReason = endReason || 'jishogi'; }
      continue;
    }

    const moveMatch = /^(\d+)\s+(.+)$/.exec(trimmed);
    if (moveMatch) {
      hasNumberedMoves = true;
      const body = moveMatch[2].trim();
      const firstWord = body.split(/[\s　(（]/)[0];
      if (KIF_TERMINALS[firstWord]) {
        if (!currentBranch) {
          const term = KIF_TERMINALS[firstWord];
          endReason = term.reason;
          if (term.abnormal) abnormal = true;
          if (!winner) {
            if (term.draw) winner = 'draw';
            else if (term.loserIsTurn) winner = currentState.turn === 'b' ? 'gote' : 'sente';
            else if (term.winnerIsTurn) winner = currentState.turn === 'b' ? 'sente' : 'gote';
          }
        }
        continue;
      }

      const usi = parseKifMoveBodyToUsi(body, currentState);
      if (!usi || !applyUsiMoveOnState(currentState, usi)) continue;
      currentPly += 1;
      if (currentBranch) {
        currentBranch.usiMoves.push(usi);
        stateAtPlyByLine.get(currentBranch.id).set(currentPly, cloneState(currentState));
      } else {
        mainUsiMoves.push(usi);
        mainStates.set(currentPly, cloneState(currentState));
      }
      continue;
    }

    if (!hasNumberedMoves && /[▲△☗☖]/.test(trimmed)) {
      ki2Chunks.push(trimmed);
    }
  }

  // KI2 指し手列のフォールバック処理
  if (!hasNumberedMoves && ki2Chunks.length > 0) {
    const tokens = ki2Chunks.join(' ').match(/[▲△☗☖][^▲△☗☖\s　]+/g) || [];
    const state = createStateFromSfen(startSfen);
    for (const tok of tokens) {
      const mark = tok[0];
      const expectedBlack = state.turn === 'b';
      const isBlackMark = mark === '▲' || mark === '☗';
      if (isBlackMark !== expectedBlack) break;
      const body = tok.slice(1);
      const usi = parseKifMoveBodyToUsi(body, state);
      if (!usi || !applyUsiMoveOnState(state, usi)) break;
      mainUsiMoves.push(usi);
    }
  }

  // 空分岐は除外
  const validBranches = branches.filter((b) => b.usiMoves.length > 0);

  // デフォルト source 判定: 分岐があれば研究('library')の可能性が高いが、
  // # Linea-Record タグまたは fallbackMeta.source を優先し、無ければ分岐有無で推定
  const source =
    tag?.source ||
    fallbackMeta.source ||
    (validBranches.length > 0 ? 'library' : 'history');
  const recordId = tag?.recordId || fallbackMeta.recordId || fallbackMeta.fileName || 'kif';
  if (!playedAtSec && fallbackMeta.mtimeMs) {
    playedAtSec = Math.floor(fallbackMeta.mtimeMs / 1000);
  }
  const stem = fallbackMeta.fileName ? path.basename(fallbackMeta.fileName, path.extname(fallbackMeta.fileName)) : '';
  const title =
    fallbackMeta.title ||
    titleHeader ||
    (source === 'library' && stem ? stem : '') ||
    (senteName || goteName ? `${senteName || '先手'} vs ${goteName || '後手'}` : '') ||
    event ||
    stem ||
    '棋譜';

  const includePositions = fallbackMeta.includePositions !== false;
  const positions = includePositions
    ? buildPositionsFromLines(initialSfen, mainUsiMoves, validBranches)
    : [];

  return {
    format: hasNumberedMoves ? 'kif' : (ki2Chunks.length > 0 ? 'ki2' : 'kif'),
    source,
    recordId,
    title,
    senteName,
    goteName,
    senteRate: null,
    goteRate: null,
    event,
    winner,
    endReason,
    abnormal,
    playedAtSec,
    initialSfen,
    usiMoves: mainUsiMoves,
    branches: validBranches,
    comments,
    positions,
  };
}

function looksLikeCsaContent(text) {
  return /^(?:PI(?:[1-9]{2}[A-Z]{2})*\s*(?:,|$)|P[1-9](?:\s*\*|[+-][A-Z]{2})|P[+-](?:00AL|\d{2}[A-Z]{2})|N[+-]|\$EVENT:|[+-]\d{4}[A-Z]{2}|V\d+(?:\.\d+)?\s*(?:,|$))/m.test(
    text,
  );
}

function parseKifuContent(text, fileName = '', fallbackMeta = {}) {
  const ext = path.extname(String(fileName || '')).toLowerCase();
  const meta = { ...fallbackMeta, fileName };
  if (ext === '.csa' || (!ext && looksLikeCsaContent(text))) {
    return parseCsaText(text, meta);
  }
  return parseKifText(text, meta);
}

module.exports = {
  HIRATE_SFEN,
  SUPPORTED_KIFU_EXTS,
  decodeTextBuffer,
  extractZipBuffers,
  normalizePositionSfen,
  parseLineaRecordTag,
  parseCsaText,
  parseKifText,
  parseKifuContent,
  createStateFromSfen,
  applyUsiMoveOnState,
  stateToSfen,
};
