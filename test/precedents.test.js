'use strict';
// 単体テスト: kifu-reader / precedent-format (.lpd) / PrecedentsManager

const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('fs');
const os = require('os');
const path = require('path');
const http = require('http');
const zlib = require('zlib');

const {
  HIRATE_SFEN,
  parseCsaText,
  parseKifText,
  extractZipBuffers,
} = require('../kifu-reader');
const { LpdPackBuilder, LpdPackReader } = require('../precedent-format');
const { PrecedentsManager } = require('../precedents');

const POS_AFTER_76FU = 'lnsgkgsnl/1r5b1/ppppppppp/9/9/2P6/PP1PPPPPP/1B5R1/LNSGKGSNL w - 1';
const POS_AFTER_76FU_34FU = 'lnsgkgsnl/1r5b1/pppppp1pp/6p2/9/2P6/PP1PPPPPP/1B5R1/LNSGKGSNL b - 1';

function buildMinimalZip(entries) {
  const localParts = [];
  const centralParts = [];
  let localOffset = 0;

  for (const entry of entries) {
    const nameBuf = Buffer.from(entry.name, 'utf8');
    const rawBuf = Buffer.from(entry.data, 'utf8');
    const compBuf = zlib.deflateRawSync(rawBuf);

    // CRC32
    let crc = 0xffffffff;
    for (let i = 0; i < rawBuf.length; i++) {
      let c = (crc ^ rawBuf[i]) & 0xff;
      for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
      crc = (c ^ (crc >>> 8)) >>> 0;
    }
    crc = (crc ^ 0xffffffff) >>> 0;

    const lh = Buffer.alloc(30 + nameBuf.length);
    lh.writeUInt32LE(0x04034b50, 0);
    lh.writeUInt16LE(20, 4);
    lh.writeUInt16LE(0x0800, 6);
    lh.writeUInt16LE(8, 8);
    lh.writeUInt32LE(crc, 14);
    lh.writeUInt32LE(compBuf.length, 18);
    lh.writeUInt32LE(rawBuf.length, 22);
    lh.writeUInt16LE(nameBuf.length, 26);
    nameBuf.copy(lh, 30);

    const ch = Buffer.alloc(46 + nameBuf.length);
    ch.writeUInt32LE(0x02014b50, 0);
    ch.writeUInt16LE(20, 4);
    ch.writeUInt16LE(20, 6);
    ch.writeUInt16LE(0x0800, 8);
    ch.writeUInt16LE(8, 10);
    ch.writeUInt32LE(crc, 16);
    ch.writeUInt32LE(compBuf.length, 20);
    ch.writeUInt32LE(rawBuf.length, 24);
    ch.writeUInt16LE(nameBuf.length, 28);
    ch.writeUInt32LE(localOffset, 42);
    nameBuf.copy(ch, 46);

    localParts.push(lh, compBuf);
    centralParts.push(ch);
    localOffset += lh.length + compBuf.length;
  }

  const centralBuf = Buffer.concat(centralParts);
  const eocd = Buffer.alloc(22);
  eocd.writeUInt32LE(0x06054b50, 0);
  eocd.writeUInt16LE(entries.length, 8);
  eocd.writeUInt16LE(entries.length, 10);
  eocd.writeUInt32LE(centralBuf.length, 12);
  eocd.writeUInt32LE(localOffset, 16);

  return Buffer.concat([...localParts, centralBuf, eocd]);
}

const SAMPLE_FLOODGATE_CSA_1 = [
  'V2',
  'N+Suisho_Test',
  'N-DLShogi_Test',
  "'black_rate:Suisho_Test+abc:3812.5",
  "'white_rate:DLShogi_Test+def:3740.0",
  '$EVENT:wdoor+floodgate-300-10F+Suisho+DLShogi+20260415120000',
  '$START_TIME:2026/04/15 12:00:00',
  'P1-KY-KE-GI-KI-OU-KI-GI-KE-KY',
  'P2 * -HI *  *  *  *  * -KA * ',
  'P3-FU-FU-FU-FU-FU-FU-FU-FU-FU',
  'P4 *  *  *  *  *  *  *  *  * ',
  'P5 *  *  *  *  *  *  *  *  * ',
  'P6 *  *  *  *  *  *  *  *  * ',
  'P7+FU+FU+FU+FU+FU+FU+FU+FU+FU',
  'P8 * +KA *  *  *  *  * +HI * ',
  'P9+KY+KE+GI+KI+OU+KI+GI+KE+KY',
  '+',
  '+7776FU',
  'T1',
  '-3334FU',
  'T2',
  '+8822UM',
  'T1',
  '-3122GI',
  'T1',
  '+0045KA',
  'T3',
  '%TORYO',
  "'summary:toryo:Suisho_Test win:DLShogi_Test lose",
].join('\n');

const SAMPLE_FLOODGATE_CSA_2 = [
  'V2',
  'N+YaneuraOu_A',
  'N-YaneuraOu_B',
  "'black_rate:YaneuraOu_A+111:3420.0",
  "'white_rate:YaneuraOu_B+222:3310.0",
  '$EVENT:wdoor+floodgate-300-10F+A+B+20251010090000',
  '$START_TIME:2025/10/10 09:00:00',
  'PI',
  '+',
  '+2726FU,T1',
  '-8384FU,T1',
  '+2625FU,T1',
  '%TORYO',
  "'summary:toryo:YaneuraOu_A lose:YaneuraOu_B win",
].join('\n');

test('kifu-reader: Floodgate CSA (P1-P9 / レート / summary / 成り・打ち) を正しく解析する', () => {
  const parsed = parseCsaText(SAMPLE_FLOODGATE_CSA_1, { source: 'floodgate' });
  assert.equal(parsed.senteName, 'Suisho_Test');
  assert.equal(parsed.goteName, 'DLShogi_Test');
  assert.equal(parsed.senteRate, 3813);
  assert.equal(parsed.goteRate, 3740);
  assert.equal(parsed.winner, 'sente');
  assert.equal(parsed.endReason, 'resign');
  assert.equal(parsed.initialSfen, undefined);
  assert.deepEqual(parsed.usiMoves, ['7g7f', '3c3d', '8h2b+', '3a2b', 'B*4e']);
  assert.equal(parsed.positions.length, 6); // 初期局面 + 5手
});

test('kifu-reader: KIF (# Linea-Record タグ・変化：N手 分岐・コメント) を正しく解析する', () => {
  const kif = [
    '# Linea-Record: library:study_self_99',
    '手合割：平手',
    '表題：角換わり研究ノート',
    '先手：研究先手',
    '後手：研究後手',
    '手数----指手---------消費時間--',
    '   1 ７六歩(77)   ( 0:01/00:00:01)',
    '*初手のメモ',
    '   2 ３四歩(33)   ( 0:01/00:00:01)',
    '   3 ２六歩(27)   ( 0:01/00:00:02)',
    '',
    '変化：3手',
    '   3 ２二角成(88)   ( 0:01/00:00:02)',
    '   4 同　銀(31)   ( 0:01/00:00:02)',
  ].join('\n');

  const parsed = parseKifText(kif);
  assert.equal(parsed.source, 'library');
  assert.equal(parsed.recordId, 'study_self_99');
  assert.equal(parsed.title, '角換わり研究ノート');
  assert.deepEqual(parsed.usiMoves, ['7g7f', '3c3d', '2g2f']);
  assert.equal(parsed.branches.length, 1);
  assert.equal(parsed.branches[0].branchPoint, 2);
  assert.deepEqual(parsed.branches[0].usiMoves, ['8h2b+', '3a2b']);
  assert.equal(parsed.comments.main[1], '初手のメモ');
});

test('LpdPackBuilder & LpdPackReader: 二分探索・勝敗集計・Move16 全手順復元', async () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'linea-lpd-test-'));
  const lpdPath = path.join(tmp, 'test.lpd');
  try {
    const builder = new LpdPackBuilder();
    assert.equal(builder.addParsedGame(parseCsaText(SAMPLE_FLOODGATE_CSA_1, { source: 'floodgate' })), true);
    assert.equal(builder.addParsedGame(parseCsaText(SAMPLE_FLOODGATE_CSA_2, { source: 'floodgate' })), true);
    const written = builder.writeToFile(lpdPath, {
      id: 'fg-test',
      name: 'Floodgate Test',
      years: [2025, 2026],
      minRating: 3000,
    });
    assert.ok(written.fileByteLength > 200);

    const reader = await LpdPackReader.open(lpdPath);
    try {
      assert.equal(reader.gameCount, 2);
      assert.deepEqual(reader.meta.years, [2025, 2026]);
      assert.equal(reader.meta.minRating, 3000);

      // 初期局面: 2局とも通過 (7g7f: 先手1勝, 2g2f: 後手1勝)
      const rootHit = await reader.searchPosition(HIRATE_SFEN);
      assert.ok(rootHit);
      assert.equal(rootHit.totalGames, 2);
      assert.equal(rootHit.moves.length, 2);
      const m76 = rootHit.moves.find((m) => m.usi === '7g7f');
      const m26 = rootHit.moves.find((m) => m.usi === '2g2f');
      assert.deepEqual(m76, { usi: '7g7f', games: 1, sente: 1, gote: 0, draws: 0 });
      assert.deepEqual(m26, { usi: '2g2f', games: 1, sente: 0, gote: 1, draws: 0 });
      assert.equal(rootHit.hits.length, 2);
      // 最新日時順なので 2026/04/15 の Suisho_Test 局が先頭
      assert.equal(rootHit.hits[0].senteName, 'Suisho_Test');
      assert.equal(rootHit.hits[0].senteRate, 3813);

      // 76歩直後の局面 (手数番号が 99 でも正規化されてヒットする)
      const after76 = await reader.searchPosition(POS_AFTER_76FU.replace(/ 1$/, ' 99'));
      assert.ok(after76);
      assert.equal(after76.totalGames, 1);
      assert.equal(after76.moves[0].usi, '3c3d');

      // 存在しない局面は null
      const miss = await reader.searchPosition('4k4/9/9/9/9/9/9/9/4K4 b - 1');
      assert.equal(miss, null);

      // 全手順復元
      const fullGame = await reader.readGame(0, true);
      assert.deepEqual(fullGame.mainLineUsi, ['7g7f', '3c3d', '8h2b+', '3a2b', 'B*4e']);
      assert.equal(fullGame.endReason, 'resign');
    } finally {
      await reader.close();
    }
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test('PrecedentsManager: ZIP + 自分自身(excludeRecordId)除外 + フィルタ + Floodgate .lpd.gz DL + loadHit', async () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'linea-prec-mgr-'));
  const baseDir = path.join(tmp, 'precedents');

  // 1. テスト用 .lpd.gz をローカル HTTP サーバーで配信
  const packBuilder = new LpdPackBuilder();
  packBuilder.addParsedGame(parseCsaText(SAMPLE_FLOODGATE_CSA_1, { source: 'floodgate' }));
  const rawLpdTmp = path.join(tmp, 'server.lpd');
  packBuilder.writeToFile(rawLpdTmp, { id: 'fg-5y', name: 'Floodgate R3000+', years: [2022, 2026], minRating: 3000 });
  const gzPayload = zlib.gzipSync(fs.readFileSync(rawLpdTmp));

  const server = http.createServer((req, res) => {
    if (req.url === '/redirect') {
      res.writeHead(302, { Location: '/floodgate.lpd.gz' });
      res.end();
      return;
    }
    res.writeHead(200, {
      'Content-Type': 'application/octet-stream',
      'Content-Length': String(gzPayload.length),
    });
    res.end(gzPayload);
  });
  const port = await new Promise((resolve) => server.listen(0, '127.0.0.1', () => resolve(server.address().port)));

  const mgr = new PrecedentsManager({ baseDir });
  try {
    await mgr.init({ floodgatePackUrl: `http://127.0.0.1:${port}/redirect` });
    assert.equal(mgr.getStatus().floodgateGames, 0);

    // 2. マイページ一括エクスポート相当の ZIP (対局1件 + 研究2件) を user/ に配置
    const userZip = buildMinimalZip([
      {
        name: 'my_game.kif',
        data: [
          '# Linea-Record: history:game_001',
          '手合割：平手',
          '開始日時：2026/05/01 20:00:00',
          '先手：自分',
          '後手：相手',
          '   1 ７六歩(77)',
          '   2 ３四歩(33)',
          '   3 ２六歩(27)',
          '   4 投了',
          'まで3手で先手の勝ち',
        ].join('\n'),
      },
      {
        name: 'study_open_now.kif',
        data: [
          '# Linea-Record: library:study_open',
          '手合割：平手',
          '表題：今開いている研究',
          '   1 ７六歩(77)',
          '   2 ３四歩(33)',
          '   3 ６六歩(67)',
        ].join('\n'),
      },
      {
        name: 'study_other.kif',
        data: [
          '# Linea-Record: library:study_other',
          '手合割：平手',
          '表題：別の保存済み研究',
          '   1 ７六歩(77)',
          '   2 ３四歩(33)',
          '   3 ７五歩(76)',
        ].join('\n'),
      },
    ]);
    assert.equal(extractZipBuffers(userZip).length, 3);
    fs.writeFileSync(path.join(mgr.userDir, 'linea-export.zip'), userZip);

    await mgr.rescan();
    assert.equal(mgr.getStatus().userGames, 1);
    assert.equal(mgr.getStatus().userStudies, 2);

    // 3. Floodgate パックをダウンロード (302 リダイレクト + gunzip + アトミック配置)
    const dl = await mgr.downloadFloodgatePack();
    assert.equal(dl.ok, true);
    assert.equal(mgr.getStatus().floodgateGames, 1);

    // 4. 76歩→34歩 の局面で検索:
    //    excludeRecordId='study_open' を渡すと「今開いている研究」自身が除外され、myStudies=1 になる！
    const resExcluded = await mgr.searchPosition({
      sfen: POS_AFTER_76FU_34FU,
      filter: 'all',
      excludeRecordId: 'study_open',
    });
    assert.equal(resExcluded.ok, true);
    assert.deepEqual(resExcluded.totals, {
      myGames: 1,
      myStudies: 1,
      floodgateGames: 1,
    });
    assert.ok(!resExcluded.hits.some((h) => h.recordId === 'study_open'), '開いている研究自身がヒット一覧から除外される');
    assert.ok(!resExcluded.moves.some((m) => m.usi === '6g6f'), '除外した研究固有の次手も集計に混ざらない');

    // excludeRecordId 無しなら研究2件ともヒットする
    const resAll = await mgr.searchPosition({
      sfen: POS_AFTER_76FU_34FU,
      filter: 'all',
    });
    assert.equal(resAll.totals.myStudies, 2);

    // filter='floodgate' なら Floodgate のみ
    const resFgOnly = await mgr.searchPosition({
      sfen: POS_AFTER_76FU_34FU,
      filter: 'floodgate',
    });
    assert.deepEqual(resFgOnly.totals, { myGames: 0, myStudies: 0, floodgateGames: 1 });
    assert.equal(resFgOnly.hits.length, 1);
    assert.equal(resFgOnly.hits[0].source, 'floodgate');

    // 5. loadHit: Floodgate パック局と ZIP 内の自分の研究の両方を完全復元できる
    const fgLoaded = await mgr.loadHit({ hitKey: resFgOnly.hits[0].hitKey });
    assert.equal(fgLoaded.ok, true);
    assert.equal(fgLoaded.kind, 'usi_lines');
    assert.deepEqual(fgLoaded.mainLineUsi, ['7g7f', '3c3d', '8h2b+', '3a2b', 'B*4e']);

    const myStudyHit = resExcluded.hits.find((h) => h.recordId === 'study_other');
    assert.ok(myStudyHit);
    const userLoaded = await mgr.loadHit({ hitKey: myStudyHit.hitKey });
    assert.equal(userLoaded.ok, true);
    assert.equal(userLoaded.kind, 'kifu_text');
    assert.ok(userLoaded.rawText.includes('表題：別の保存済み研究'));
  } finally {
    await mgr.close();
    server.close();
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});
