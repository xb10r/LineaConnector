// E2E: 実Electronのmainプロセス ⇄ ローカルSocket.IOサーバー ⇄ モックUSIエンジン(.bat経由)
// 通信仕様(イベント名・payload形状)の全経路を検証する。
'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const path = require('path');
const fs = require('fs');
const os = require('os');
const http = require('http');
const { spawn, execSync } = require('child_process');
const { Server } = require('socket.io');

const STARTPOS = 'lnsgkgsnl/1r5b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL b - 1';
const POS_A = 'lnsgkgsnl/1r5b1/ppppppppp/9/9/2P6/PP1PPPPPP/1B5R1/LNSGKGSNL w - 2';
const POS_B = 'lnsgkgsnl/1r5b1/pppppppp1/8p/9/2P6/PP1PPPPPP/1B5R1/LNSGKGSNL b - 3';

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

test('E2E: request_analysis / batch / set_engine_option / reset_engine の全経路', { timeout: 90000 }, async () => {
  // --- 一時設定ディレクトリ + .bat ラッパー(bat起動経路も同時に検証) ---
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'linea-connector-e2e-'));
  const mockPath = path.join(__dirname, 'mock-usi-engine.js');
  const batPath = path.join(tmp, 'engine.bat');
  const tracePath = path.join(tmp, 'commands.log');
  const trace = () => fs.readFileSync(tracePath, 'utf8').trim().split('\n');
  fs.writeFileSync(batPath, `@echo off\r\nnode "${mockPath}" slow-readyok %*\r\n`);

  // --- モックサーバー ---
  const httpServer = http.createServer();
  const ioServer = new Server(httpServer);
  const port = await new Promise((res) => httpServer.listen(0, '127.0.0.1', () => res(httpServer.address().port)));

  const events = [];
  function push(name, data) { events.push({ name, data }); }
  function countOf(name, pred = () => true) {
    return events.filter((e) => e.name === name && pred(e)).length;
  }
  function waitEvent(pred, timeoutMs, label) {
    const start = Date.now();
    return new Promise((resolve, reject) => {
      const timer = setInterval(() => {
        const hit = events.find(pred);
        if (hit) { clearInterval(timer); resolve(hit); return; }
        if (Date.now() - start > timeoutMs) {
          clearInterval(timer);
          reject(new Error(`timeout: ${label}\n--- events so far ---\n${events.map((e) => e.name).join(', ')}`));
        }
      }, 25);
    });
  }

  let connSocket = null;
  ioServer.on('connection', (s) => {
    if (s.handshake.auth?.type !== 'connector') { s.disconnect(); return; }
    connSocket = s;
    push('connected', s.handshake.auth);
    for (const ev of ['connector_ready', 'connector_analysis_update', 'connector_engine_settings', 'connector:analysis_result',
      'connector:match_ready', 'connector:match_result', 'connector:match_error']) {
      s.on(ev, (data) => push(ev, data));
    }
  });

  // 定跡フィクスチャ(STARTPOS のみ収録)
  const bookPath = path.join(tmp, 'test-book.db');
  fs.writeFileSync(bookPath, [
    '#YANEURAOU-DB2016 1.00',
    `sfen ${STARTPOS}`,
    '2g2f 3c3d 63 27 935',
    '7g7f none 20 25 600',
    '',
  ].join('\n'));

  fs.writeFileSync(path.join(tmp, 'config.json'), JSON.stringify({
    serverUrl: `http://127.0.0.1:${port}`,
    apiKey: 'sk_live_' + '0'.repeat(48),
    enginePath: batPath.replace(/\\/g, '/'),
    bookPath: bookPath.replace(/\\/g, '/'),
    useBook: false,
    engineMode: 'always',
    engineOptions: { Threads: 2, MultiPV: 1, USI_Hash: 16 },
  }, null, 2));

  // --- Electron 起動(非表示・自動更新なし・設定は一時ディレクトリ) ---
  const electronPath = require('electron'); // plain node からはバイナリパス文字列が返る
  const appDir = path.join(__dirname, '..');
  const proc = spawn(electronPath, [appDir], {
    env: {
      ...process.env,
      LINEA_CONNECTOR_CONFIG_DIR: tmp,
      LINEA_CONNECTOR_HIDDEN: '1',
      LINEA_CONNECTOR_TEST: '1',
      MOCK_USI_TRACE: tracePath,
    },
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  let mainLog = '';
  proc.stdout.on('data', (d) => { mainLog += d.toString(); });
  proc.stderr.on('data', (d) => { mainLog += d.toString(); });

  try {
    // 接続 + identity
    const conn = await waitEvent((e) => e.name === 'connected', 30000, 'connector connects');
    assert.equal(conn.data.type, 'connector');
    assert.match(String(conn.data.version), /^v\d+\./);
    assert.ok(conn.data.deviceName.length > 0);
    assert.match(conn.data.deviceId, /^[a-f0-9-]{36}$/);
    assert.equal(conn.data.capabilities.connectorMatchV1, true);
    assert.equal(conn.data.capabilities.matchEngineRecovery, true);
    assert.equal(conn.data.capabilities.batchLoopV2, true);
    assert.equal(conn.data.capabilities.precedentsV1, true);
    assert.equal(conn.data.protocolVersion, 1);
    await waitEvent((e) => e.name === 'connector_ready', 5000, 'connector_ready');

    // 対話解析
    connSocket.emit('request_analysis', { sfen: STARTPOS, turn: 'b' });
    const upd = await waitEvent((e) => e.name === 'connector_analysis_update', 20000, 'analysis update');
    assert.equal(upd.data.sfen, STARTPOS);
    assert.equal(upd.data.turn, 'b');
    assert.ok(String(upd.data.info).startsWith('info '), `info行が生で届く: ${upd.data.info}`);
    // v2構造化フィールド(Phase B): 旧クライアント互換のためinfoと並存する
    assert.ok(upd.data.v2, 'v2フィールドが載る');
    assert.equal(typeof upd.data.v2.depth, 'number');
    assert.equal(typeof upd.data.v2.scoreCP, 'number');
    assert.ok(Array.isArray(upd.data.v2.pv) && upd.data.v2.pv.length > 0);
    assert.equal(typeof upd.data.v2.nps, 'number');

    // 対話解析中に届いたバッチは待たされる
    connSocket.emit('connector:analyze_batch', {
      jobId: 'job1',
      positions: [{ sfen: POS_A }, { sfen: POS_B }],
      secondsPerMove: 1,
      doneCount: 0,
      totalCount: 2,
    });
    await sleep(1500);
    assert.equal(countOf('connector:analysis_result'), 0, '対話解析中はバッチ結果が出ない');

    // 停止 → バッチが流れる
    connSocket.emit('stop_analysis', {});
    await waitEvent(() => countOf('connector:analysis_result') >= 2, 25000, '2 batch results');
    const results = events.filter((e) => e.name === 'connector:analysis_result').map((e) => e.data);
    assert.deepEqual(new Set(results.map((r) => r.sfen)), new Set([POS_A, POS_B]));
    for (const r of results) {
      assert.equal(r.jobId, 'job1');
      assert.equal(r.bestMove, '7g7f');
      assert.equal(r.scoreCp, 55);
      assert.equal(r.depth, 20);
      assert.equal(r.nodes, 12345);
      assert.deepEqual(r.pv, ['7g7f', '3c3d']);
    }

    // オプション変更 → 設定同期が返る
    connSocket.emit('set_engine_option', { name: 'MultiPV', value: 2 });
    await waitEvent((e) => e.name === 'connector_engine_settings' && e.data?.MultiPV === 2, 10000, 'settings sync MultiPV=2');

    // MultiPV>1 での連続バッチ + 完了直後の次ジョブ到着レース(slow-readyok 150ms 窓で検証)
    const onChainedBatchResult = (data) => {
      if (data?.jobId === 'job2' && data?.sfen === POS_A) {
        connSocket.emit('connector:analyze_batch', {
          jobId: 'job2',
          positions: [{ sfen: POS_B }],
          secondsPerMove: 1,
          doneCount: 1,
          totalCount: 2,
        });
      } else if (data?.jobId === 'job2' && data?.sfen === POS_B) {
        // job2 完走(=ensureEngineMultiPV(2) の isready 150ms 待ち突入)と同時に次ジョブを投入
        connSocket.emit('connector:analyze_batch', {
          jobId: 'job3',
          positions: [{ sfen: STARTPOS }],
          secondsPerMove: 1,
          doneCount: 0,
          totalCount: 1,
        });
      }
    };
    connSocket.on('connector:analysis_result', onChainedBatchResult);
    connSocket.emit('connector:analyze_batch', {
      jobId: 'job2',
      positions: [{ sfen: POS_A }],
      secondsPerMove: 1,
      doneCount: 0,
      totalCount: 2,
    });
    await waitEvent(
      () => countOf('connector:analysis_result', (e) => e.data?.jobId === 'job3') >= 1,
      25000,
      'chained multi-batch + MultiPV restore race completes without stalling',
    );
    connSocket.off('connector:analysis_result', onChainedBatchResult);
    assert.equal(countOf('connector:analysis_result', (e) => e.data?.jobId === 'job2'), 2);

    // 再解析 → reset_engine 後も解析が再開される
    connSocket.emit('request_analysis', { sfen: POS_A, turn: 'w' });
    await waitEvent((e) => e.name === 'connector_analysis_update' && e.data.sfen === POS_A, 15000, 'second analysis');
    const before = countOf('connector_analysis_update', (e) => e.data.sfen === POS_A);
    const rewind = trace().length;
    connSocket.emit('reset_engine');
    connSocket.emit('request_analysis', { sfen: POS_B, turn: 'b' });
    await waitEvent(() => countOf('connector_analysis_update', e => e.data.sfen === POS_B) > 0, 5000, 'rewind');
    assert.deepEqual(trace().slice(rewind), ['stop', 'gameover draw', 'setoption name ClearHash',
      'isready', 'usinewgame', 'position sfen ' + POS_B, 'go infinite']);

    // reset と設定の適用待ちに停止した場合、遅れて解析を再開しない。
    const stopStart = trace().length;
    connSocket.emit('reset_engine');
    connSocket.emit('set_engine_option', { name: 'Threads', value: 3 });
    connSocket.emit('stop_analysis', {});
    await waitEvent((e) => e.name === 'connector_engine_settings' && e.data.Threads === 3, 5000, 'option applied');
    await sleep(100);
    assert.ok(!trace().slice(stopStart).includes('go infinite'));
    connSocket.emit('request_analysis', { sfen: POS_A, turn: 'w' });
    await waitEvent(() => countOf('connector_analysis_update', e => e.data.sfen === POS_A) > before, 5000, 'resume A');
    connSocket.emit('reset_engine');
    await waitEvent(
      () => countOf('connector_analysis_update', (e) => e.data.sfen === POS_A) > before + 2,
      15000, 'analysis resumes after reset');

    // --- 定跡フロー ---
    // UseBook ON → 設定同期に定跡状態が載る
    connSocket.emit('set_engine_option', { name: 'UseBook', value: 'true' });
    await waitEvent(
      (e) => e.name === 'connector_engine_settings' && e.data?.UseBook === true && e.data?.bookStatus === 'ok',
      10000, 'UseBook sync with book ok');

    // 定跡ヒット局面 → 候補手がMultiPV行として届く(エンジンではなく定跡から)
    const beforeBook = events.length;
    connSocket.emit('request_analysis', { sfen: STARTPOS, turn: 'b' });
    const bookRow = await waitEvent(
      (e, i) => e.name === 'connector_analysis_update' && e.data?.v2?.book === true,
      10000, 'book move rows');
    assert.equal(bookRow.data.sfen, STARTPOS);
    await waitEvent(
      () => countOf('connector_analysis_update', (e) => e.data?.v2?.book === true) >= 2,
      5000, 'both book rows');
    const bookRows = events.slice(beforeBook)
      .filter((e) => e.name === 'connector_analysis_update' && e.data?.v2?.book === true)
      .map((e) => e.data);
    const row1 = bookRows.find((r) => r.v2.multipv === 1);
    const row2 = bookRows.find((r) => r.v2.multipv === 2);
    assert.deepEqual(row1.v2.pv, ['2g2f', '3c3d']);
    assert.equal(row1.v2.scoreCP, 63);
    assert.equal(row1.v2.bookCount, 935);
    assert.deepEqual(row2.v2.pv, ['7g7f']);
    assert.ok(String(row1.info).includes('score cp 63'), '旧クライアント互換のinfo行');

    // 定跡外の局面 → 通常のエンジン解析に戻る
    const beforeEngine = events.length;
    connSocket.emit('request_analysis', { sfen: POS_B, turn: 'b' });
    const engineRow = await waitEvent(
      (e) => e.name === 'connector_analysis_update' && e.data?.sfen === POS_B && !e.data?.v2?.book,
      15000, 'engine analysis resumes off-book');
    assert.equal(typeof engineRow.data.v2.depth, 'number');
    void beforeEngine;

    // UseBook OFF → 同期が返る
    connSocket.emit('set_engine_option', { name: 'UseBook', value: 'false' });
    await waitEvent(
      (e) => e.name === 'connector_engine_settings' && e.data?.UseBook === false,
      10000, 'UseBook off sync');

    // 最後にもう一度停止(後片付け)
    connSocket.emit('stop_analysis', {});
    await sleep(300);

    const command = (name, data) => new Promise((resolve, reject) => {
      connSocket.timeout(20000).emit(name, data, (error, response) => error ? reject(error) : resolve(response));
    });
    const probe = await new Promise((resolve, reject) => connSocket.timeout(1000).emit('latency_probe',
      (error) => error ? reject(error) : resolve(true)));
    assert.equal(probe, true);

    // --- 前例（局面照合）RPC フロー (v7.2.0〜) ---
    const userPrecDir = path.join(tmp, 'precedents', 'user');
    fs.mkdirSync(userPrecDir, { recursive: true });
    fs.writeFileSync(path.join(userPrecDir, 'e2e_study.kif'), [
      '# Linea-Record: library:e2e_study_1',
      '手合割：平手',
      '表題：E2E前例テスト研究',
      '   1 ７六歩(77)',
      '   2 ８四歩(83)',
    ].join('\n'));
    fs.writeFileSync(path.join(userPrecDir, 'e2e_game.kif'), [
      '# Linea-Record: history:e2e_game_1',
      '手合割：平手',
      '先手：先手E2E',
      '後手：後手E2E',
      '   1 ７六歩(77)',
      '   2 ３四歩(33)',
      '   3 投了',
      'まで2手で先手の勝ち',
    ].join('\n'));
    const rescanAck = await command('connector:precedents_rescan', {});
    assert.equal(rescanAck.ok, true);
    assert.equal(rescanAck.status.userGames, 1);
    assert.equal(rescanAck.status.userStudies, 1);

    const precSearch = await command('connector:precedents_search', {
      sfen: POS_A,
      filter: 'all',
      excludeRecordId: 'e2e_study_1',
    });
    assert.equal(precSearch.ok, true);
    assert.equal(precSearch.totals.myGames, 1);
    assert.equal(precSearch.totals.myStudies, 0, 'excludeRecordId で開いている研究自身が除外される');
    assert.equal(precSearch.hits.length, 1);
    const precLoad = await command('connector:precedents_load', { hitKey: precSearch.hits[0].hitKey });
    assert.equal(precLoad.ok, true);
    assert.equal(precLoad.recordId, 'e2e_game_1');
    connSocket.emit('request_engine_settings');
    await sleep(150);
    const settings = events.filter((e) => e.name === 'connector_engine_settings').at(-1).data;
    assert.equal(settings.deviceId, conn.data.deviceId);
    const prepared = { sessionId: 'match1', epoch: 1, engineUri: settings.activeEngineUri, protocolVersion: 1 };

    // Pause an active batch before acquiring the match lease; ACK includes final option restoration.
    connSocket.emit('connector:analyze_batch', { jobId: 'matchPausedJob', positions: [{ sfen: POS_A }], secondsPerMove: 3 });
    await sleep(120);
    assert.equal((await command('connector:analyze_stop', { jobId: 'matchPausedJob', reason: 'connector_match' })).ok, true);
    assert.equal((await command('connector:match_prepare', prepared)).ok, true);
    const matchLaunch = trace().slice(trace().lastIndexOf('usi'));
    assert.equal(matchLaunch.filter(l => l === 'isready').length, 1);
    assert.equal(matchLaunch.filter(l => l === 'usinewgame').length, 1);
    assert.ok(matchLaunch.includes('setoption name MultiPV value 1'));
    assert.ok(matchLaunch.includes('setoption name Threads value 3'));
    assert.ok(matchLaunch.includes('setoption name USI_Ponder value false'));
    assert.ok(!matchLaunch.includes('setoption name MultiPV value 2'));
    const ready = await waitEvent((e) => e.name === 'connector:match_ready' && e.data?.sessionId === 'match1', 1000, 'match ready');
    assert.equal(ready.data.deviceId, conn.data.deviceId);
    for (const [name, data] of [['request_analysis', { sfen: STARTPOS, turn: 'b' }], ['stop_analysis', {}],
      ['reset_engine', {}], ['set_engine_option', { name: 'MultiPV', value: 9 }],
      ['connector:analyze_batch', { jobId: 'blocked', positions: [{ sfen: POS_A }], secondsPerMove: 1 }]]) {
      assert.equal((await command(name, data)).ok, false, `${name} is rejected during match`);
    }
    const search = { sessionId: 'match1', epoch: 1, requestId: 'request1', ply: 2, positionHash: 'hash2',
      rootInitialSfen: STARTPOS, moves: ['7g7f', '3c3d'], clock: { btime: 5000, wtime: 5000, byoyomi: 1000 }, timeoutMs: 1000 };
    assert.equal((await command('connector:match_search', search)).ok, true);
    const move = await waitEvent((e) => e.name === 'connector:match_result' && e.data?.requestId === 'request1', 2000, 'match bestmove');
    assert.equal(move.data.bestmove, '7g7f');
    assert.equal(move.data.positionHash, 'hash2');
    assert.equal((await command('connector:match_search', { ...search, requestId: 'cancelled' })).ok, true);
    assert.equal((await command('connector:match_cancel', { ...prepared, requestId: 'cancelled' })).ok, true);
    await sleep(150);
    assert.equal(countOf('connector:match_result', (e) => e.data.requestId === 'cancelled'), 0);
    assert.equal((await command('connector:match_prepare', { ...prepared, epoch: 2 })).ok, true);
    assert.equal((await command('connector:match_search', search)).ok, false, 'old epoch rejected');
    const finish = { ...prepared, epoch: 2, result: 'win' };
    assert.equal((await command('connector:match_finish', finish)).ok, true);
    assert.equal((await command('connector:match_finish', finish)).ok, true, 'finish ACK is repeatable');

    // 実際の子プロセスを終了させ、サーバーからの再準備でのみ同じ対局を続行できることを確認する。
    for (const ponder of [false, true]) {
      const sessionId = ponder ? 'crashPonder' : 'crashSearch';
      fs.writeFileSync(batPath, `@echo off\r\nnode "${mockPath}" crash-on-go %*\r\n`);
      const start = { ...prepared, sessionId };
      assert.equal((await command('connector:match_prepare', start)).ok, true);
      const work = { ...search, sessionId, requestId: 'beforeCrash' };
      if (ponder) connSocket.emit('connector:match_ponder', work);
      else assert.equal((await command('connector:match_search', work)).ok, true);
      const failure = await waitEvent(e => e.name === 'connector:match_error' && e.data.sessionId === sessionId, 5000, 'process exit');
      assert.equal(failure.data.failure, 'process_exit');
      assert.equal(failure.data.epoch, 1);
      assert.equal(failure.data.ply, 2);
      assert.equal(failure.data.requestId, ponder ? undefined : 'beforeCrash');
      assert.equal((await command('connector:match_cancel', start)).ok, true);
      fs.writeFileSync(batPath, `@echo off\r\nnode "${mockPath}" slow-readyok %*\r\n`);
      assert.equal((await command('connector:match_prepare', { ...start, epoch: 3 })).ok, true);
      assert.equal((await command('connector:match_search', { ...work, epoch: 3, requestId: 'afterCrash' })).ok, true);
      await waitEvent(e => e.name === 'connector:match_result' && e.data.sessionId === sessionId && e.data.epoch === 3, 5000, 'fresh result');
      assert.equal(countOf('connector:match_error', e => e.data.sessionId === sessionId), 1);
      assert.equal(countOf('connector:match_result', e => e.data.sessionId === sessionId), 1);
      assert.equal((await command('connector:match_finish', { ...start, epoch: 3, result: null })).ok, true);
    }
    connSocket.emit('request_engine_settings');
    await sleep(150);
    assert.equal(events.filter((e) => e.name === 'connector_engine_settings').at(-1).data.MultiPV, 2);
    const beforeRestored = countOf('connector_analysis_update');
    connSocket.emit('request_analysis', { sfen: STARTPOS, turn: 'b' });
    await waitEvent(() => countOf('connector_analysis_update') > beforeRestored, 15000, 'analysis resumes after match');

    // --- 多重起動防止: 同じ設定ディレクトリで2つ目を起動しても接続・エンジンを増やさず即終了する ---
    const dupProc = spawn(electronPath, [appDir], {
      env: {
        ...process.env,
        LINEA_CONNECTOR_CONFIG_DIR: tmp,
        LINEA_CONNECTOR_HIDDEN: '1',
        LINEA_CONNECTOR_TEST: '1',
      },
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    const dupExitCode = await new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error('duplicate instance exit timeout')), 15000);
      dupProc.once('exit', (code) => { clearTimeout(timer); resolve(code); });
    });
    assert.equal(dupExitCode, 0, 'duplicate instance exits cleanly');
    const waitMainLog = async (needle, timeoutMs = 5000) => {
      const start = Date.now();
      while (Date.now() - start < timeoutMs) {
        if (mainLog.includes(needle)) return;
        await sleep(25);
      }
      throw new Error(`mainLog missing "${needle}"`);
    };
    await waitMainLog('多重起動を検知');
    assert.equal(countOf('connected'), 1, 'duplicate instance never opened a second socket');

    // --- 同一端末引き継ぎ通知(connector:superseded): エンジンを終了し再接続ループせず切断する ---
    const activeSock = connSocket;
    activeSock.emit('connector:superseded', { bySocketId: 'newer-socket' });
    await waitMainLog('同じ端末の新しい接続に引き継がれたため');
    const discStart = Date.now();
    while (!activeSock.disconnected && Date.now() - discStart < 5000) {
      await sleep(25);
    }
    assert.equal(activeSock.disconnected, true, 'superseded socket disconnected');
    await sleep(400);
    assert.equal(countOf('connected'), 1, 'superseded instance does not reconnect');
    assert.equal(trace().at(-1), 'quit', 'superseded instance quits engine process');
  } catch (err) {
    err.message += `\n--- electron main log ---\n${mainLog.slice(-4000)}`;
    throw err;
  } finally {
    try { execSync(`taskkill /PID ${proc.pid} /T /F`, { stdio: 'ignore' }); } catch (_) { /* already dead */ }
    ioServer.close();
    httpServer.close();
    await sleep(300);
    try { fs.rmSync(tmp, { recursive: true, force: true }); } catch (_) { /* mock engine may hold files briefly */ }
  }
});

test('E2E: 設定済み起動時のレンダラ前例パネル初期化（TDZ・未捕捉エラーなし、.lpd件数描画・再スキャン動作）', { timeout: 30000 }, async () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'linea-connector-renderer-e2e-'));
  const appDir = path.resolve(__dirname, '..');
  const electronPath = require('electron');
  const { LpdPackBuilder } = require('../precedent-format');
  const { parseCsaText } = require('../kifu-reader');

  fs.mkdirSync(path.join(tmp, 'precedents', 'packs'), { recursive: true });
  fs.mkdirSync(path.join(tmp, 'precedents', 'user'), { recursive: true });

  const csa = [
    'V2',
    'N+EngineA',
    'N-EngineB',
    "'black_rate:EngineA+trip:3600.0",
    "'white_rate:EngineB+trip:3500.0",
    '$EVENT:wdoor+floodgate-300-10F+A+B+20260415120000',
    '$START_TIME:2026/04/15 12:00:00',
    'PI',
    '+',
    '+7776FU',
    'T1',
    '-3334FU',
    'T1',
    '%TORYO',
    "'summary:toryo:EngineA lose:EngineB win",
  ].join('\n');
  const builder = new LpdPackBuilder();
  builder.addParsedGame(parseCsaText(csa, { source: 'floodgate', fileName: 'fg.csa' }));
  builder.writeToFile(path.join(tmp, 'precedents', 'packs', 'floodgate-test.lpd'), {
    id: 'fg-test',
    name: 'Floodgate Test',
    years: [2026],
    minRating: 3000,
  });

  const batPath = path.join(tmp, 'noop-engine.bat');
  fs.writeFileSync(batPath, '@echo off\r\nexit /b 0\r\n');
  fs.writeFileSync(
    path.join(tmp, 'config.json'),
    JSON.stringify({
      serverUrl: 'http://127.0.0.1:9',
      apiKey: 'sk_live_' + '0'.repeat(48),
      enginePath: batPath,
      engineMode: 'onDemand',
    }),
  );

  const probePath = path.join(tmp, 'probe.cjs');
  fs.writeFileSync(
    probePath,
    [
      "const { app, BrowserWindow } = require('electron');",
      "const path = require('path');",
      'const rendererErrors = [];',
      "app.on('web-contents-created', (_e, wc) => {",
      "  wc.on('console-message', (_ev, level, msg) => {",
      '    if (level >= 3) rendererErrors.push(msg);',
      '  });',
      "  wc.on('preload-error', (_ev, _p, err) => rendererErrors.push(String(err)));",
      '});',
      `require(${JSON.stringify(path.join(appDir, 'main.js'))});`,
      'app.whenReady().then(async () => {',
      '  const start = Date.now();',
      '  let state = null;',
      '  while (Date.now() - start < 8000) {',
      '    const win = BrowserWindow.getAllWindows()[0];',
      '    if (win && !win.webContents.isLoading()) {',
      '      state = await win.webContents.executeJavaScript(`({',
      "        fg: document.querySelector('#prec-fg-status')?.textContent,",
      "        user: document.querySelector('#prec-user-status')?.textContent,",
      "        btnText: document.querySelector('#btn-prec-download-fg')?.textContent,",
      "        version: document.querySelector('#version')?.textContent,",
      '      })`);',
      "      if (state && state.fg && state.fg !== '確認中...' && state.fg !== '読み込み中...') {",
      "        await win.webContents.executeJavaScript(`document.querySelector('#btn-prec-rescan').click()`);",
      '        await new Promise((r) => setTimeout(r, 200));',
      "        state.fgAfterRescan = await win.webContents.executeJavaScript(`document.querySelector('#prec-fg-status')?.textContent`);",
      '        break;',
      '      }',
      '    }',
      '    await new Promise((r) => setTimeout(r, 100));',
      '  }',
      "  console.log('PROBE_RESULT:' + JSON.stringify({ rendererErrors, state }));",
      '  process.exit(0);',
      '});',
    ].join('\n'),
  );

  try {
    const proc = spawn(electronPath, [probePath], {
      env: {
        ...process.env,
        LINEA_CONNECTOR_CONFIG_DIR: tmp,
        LINEA_CONNECTOR_HIDDEN: '1',
        LINEA_CONNECTOR_TEST: '1',
      },
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    let out = '';
    proc.stdout.on('data', (d) => { out += d.toString(); });
    proc.stderr.on('data', (d) => { out += d.toString(); });
    const code = await new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error(`renderer E2E timeout\n${out}`)), 20000);
      proc.once('exit', (c) => { clearTimeout(timer); resolve(c); });
    });
    assert.equal(code, 0, `probe exited cleanly\n${out}`);
    const match = out.match(/PROBE_RESULT:(\{.*\})/);
    assert.ok(match, `missing PROBE_RESULT\n${out}`);
    const parsed = JSON.parse(match[1]);
    assert.deepEqual(parsed.rendererErrors, [], 'no console errors or TDZ ReferenceError in renderer');
    assert.equal(parsed.state.fg, '1局 (2026–2026 / R3000+)');
    assert.equal(parsed.state.fgAfterRescan, '1局 (2026–2026 / R3000+)');
    assert.equal(parsed.state.btnText, '更新');
  } finally {
    await sleep(200);
    try { fs.rmSync(tmp, { recursive: true, force: true }); } catch (_) { /* ignore */ }
  }
});
