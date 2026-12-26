/* mlcl_music.js - music and the quiet world of the Web build (round 8, lane sound; docs/round8_notes/sound.md).
 * Why not the engine: its Web sample mode restarts a loop from an "ended" event (a hole of 16 ms and more) and keeps every song
 * decoded in memory, twice (140 MB after 35 s). Here a song is played in pieces of 4 seconds: an MP3 without bit reservoir can be cut
 * at every frame, each piece is decoded off the main thread just before it is needed, put on the audio clock to the sample and joined
 * to the one before with a cross-fade of 12 ms over the same notes. No seam, no copy, about 4 MB for a song and 2 MB for a bed.
 * The files come from tools/audio/cozy/encode.py: 0.2 s of the loop's end + the loop + 0.3 s of its beginning, 32 kHz.
 * Little sounds take the same way out (sfx): the game hands over a take once, as its importer packed it (QOA, a tenth of a second is 1.3 KB);
 * the page unpacks it, keeps the last 7 MB ready and plays it at once. The engine would keep every take for ever, as two channels of 48 kHz.
 * A sound may come from one side (sfx with `side`), and things that go on sounding in the world (falling water, a fire) stand in near(): rounds without
 * a seam whose loudness and side follow the place of the thing on the screen (round 10, lane steps).
 * Nothing here knows about the game. The page gives window.MLCL_MUSIC = {base, tracks} (tools/web, lane delivery); the game talks
 * through AudioManager.gd. Nothing is loaded before the first touch, nothing at all while the music is switched off. */
window.MLCLMusic = (function () {
  'use strict';
  const RATE = 32000, FRAME = 1152, PRE = 0.2, WARM = 3, XF = 0.012, CHUNK = 4;
  const AHEAD_BUSY = 26, AHEAD = 10, AHEAD_BED = 4;      // seconds of sound that lie ready (busy = the engine is starting: the page may stand still for 12 s on a slow phone)
  const KEEP_PLACE = 240;                                // back in the same place within this time (s): the piece goes on where it was
  const FX_MB = 9, VOICES = 12;                          // little sounds: how much of them lies ready, how many may sound together
  const N = 48, UP = new Float32Array(N), DOWN = new Float32Array(N);
  for (let i = 0; i < N; i++) { UP[i] = Math.sin(i / (N - 1) * Math.PI / 2); DOWN[i] = Math.cos(i / (N - 1) * Math.PI / 2); }
  const lin = (db) => Math.pow(10, db / 20), now = () => ctx.currentTime;

  let ctx = null, deco = null, out = null, tone = null, talk = null, room = null, amb = null, fx = null, fxMb = 0, woke = -1e9, book = { base: '', tracks: {} };
  let vol = 0.6, on = true, ambVol = 0.7, ambOn = true, silent = false, busy = true, clock = 0;
  let cur = null, list = null, job = 0, bedsWant = {}, bedJob = 0, hushDb = 0, asleep = false, touched = false;
  const beds = {}, places = {}, layers = {}, log = [], takes = new Map(), voices = new Set(), leaving = new Set();
  const note = (o) => { log.push(o); if (log.length > 60) log.shift(); };

  // ------------------------------------------------------------------ start
  function setup(manifest) {
    const m = typeof manifest === 'string' ? JSON.parse(manifest) : manifest;
    if (m && m.tracks) book = m;
  }
  function make(given) {                                 // given: an OfflineAudioContext (tools/audio/cozy/check_player.mjs)
    if (ctx) return true;
    try { ctx = given || new (window.AudioContext || window.webkitAudioContext)({ latencyHint: 'interactive' }); } catch (e) { note({ error: 'no audio: ' + e }); return false; }
    tone = ctx.createBiquadFilter(); tone.type = 'lowpass'; tone.frequency.value = asleep ? 1100 : 18000; tone.Q.value = 0.5;
    const shelf = () => { const f = ctx.createBiquadFilter(); f.type = 'highshelf'; f.frequency.value = 8500; f.gain.value = given ? 0 : 4; return f; }, air = shelf();   // browsers read a 32 kHz buffer with straight lines between the samples (-1.8 dB at 8 kHz, -4.2 dB at 12 kHz): give it back
    const last = net();
    talk = ctx.createGain(); out = ctx.createGain(); out.gain.value = vol;
    room = ctx.createBiquadFilter(); room.type = 'peaking'; room.frequency.value = 1500; room.Q.value = 0.5; room.gain.value = 0;      // hush(): a place for a voice
    tone.connect(room); room.connect(air); air.connect(talk); talk.connect(out); out.connect(last);
    amb = ctx.createGain(); amb.gain.value = ambVol; amb.connect(last);
    fx = shelf(); fx.connect(last);
    if (!given) clock = setInterval(pump, 300);
    session();
    return true;
  }
  /* The last thing before the loudspeaker (round 10, lane band): music, beds and little sounds together. Up to -2.5 dBFS nothing is touched (measured: the rest is
   * 70 dB under the sound), above it the tops are bent and never pass -1 dBFS. A compressor in this place is heard: 6 ms late, 2.7 dB louder, and the music sinks
   * by up to 6 dB whenever a door falls shut. */
  function net() {
    const half = ctx.createGain(), bend = ctx.createWaveShaper(), n = 8193, k = new Float32Array(n), A = 0.75, TOP = 0.891;      // the curve reaches from -2 to +2
    for (let i = 0; i < n; i++) { const x = 4 * i / (n - 1) - 2, a = Math.abs(x); k[i] = a <= A ? x : Math.sign(x) * (A + (TOP - A) * Math.tanh((a - A) / (TOP - A))); }
    half.gain.value = 0.5; bend.curve = k; bend.oversample = 'none'; half.connect(bend); bend.connect(ctx.destination); return half;
  }
  function session() {                                   // iPhone (Safari 16.4 and newer): 'ambient' obeys the ring switch and leaves the player's own music on
    try { if (navigator.audioSession) navigator.audioSession.type = silent ? 'playback' : 'ambient'; } catch (e) { /* old browser */ }
  }
  const allowed = () => touched || !!(navigator.userActivation && navigator.userActivation.hasBeenActive);
  function wake() {                                      // every touch: the first one starts the sound, later ones bring it back after a call
    if (document.hidden) return;
    const first = !touched; touched = true; woke = performance.now();
    if (!make()) return;
    if (ctx.state !== 'running') { const p = ctx.resume(); if (p && p.catch) p.catch(() => {}); }
    if (first) {
      if (!list && book.tracks.title) playlist(['title'], { loops: 2, rest: [25, 45] });
      else begin();
      ambience(bedsWant, 2.5);
    }
  }
  for (const e of ['pointerup', 'touchend', 'mousedown', 'keydown']) window.addEventListener(e, wake, { capture: true, passive: true });
  document.addEventListener('visibilitychange', () => {
    if (!ctx) return;
    if (document.hidden) ctx.suspend(); else { const p = ctx.resume(); if (p && p.catch) p.catch(() => {}); }
  });
  window.addEventListener('pagehide', () => { if (ctx) ctx.suspend(); });

  // ------------------------------------------------------------------ files and pieces
  function bytes(url) {                                  // mlclKeep (lane delivery): the browser's own storage first, else the net, and then it is kept
    if (window.mlclKeep && window.mlclKeep.get) return window.mlclKeep.get(url);
    return fetch(url).then((r) => { if (!r.ok) throw new Error(url + ' ' + r.status); return r.arrayBuffer(); });
  }
  function frameBytes(u8) {                              // MPEG 1 layer 3 at 32 kHz: a whole number of bytes, the same for every frame
    const RATES = [0, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320];
    if (u8[0] !== 0xFF || (u8[1] & 0xFE) !== 0xFA || ((u8[2] >> 2) & 3) !== 2) throw new Error('not one of our files');
    return 144 * RATES[u8[2] >> 4] * 1000 / RATE;
  }
  async function load(id) {
    const t = book.tracks[id]; if (!t) throw new Error('no piece ' + id);
    const names = Object.keys(t.stems), t0 = performance.now();
    const files = await Promise.all(names.map((n) => bytes(book.base + t.stems[n])));
    note({ load: id, ms: Math.round(performance.now() - t0), kb: Math.round(files.reduce((a, b) => a + b.byteLength, 0) / 1024) });
    const n = Math.max(1, Math.round(t.sec / CHUNK));
    return { id, sec: t.sec, gain: t.gain || 0, n, C: t.sec / n, stems: names.map((name, i) => {
      const u8 = new Uint8Array(files[i]), fb = frameBytes(u8);
      return { name, data: files[i], fb, frames: Math.floor(u8.length / fb) };
    }) };
  }
  function decode(p, st, i) {                            // piece i of n: [i C, (i + 1) C + cross-fade] and a few frames before it for the decoder to warm up
    const a = PRE + i * p.C, b = a + p.C + XF;
    const f0 = Math.max(0, Math.floor(a * RATE / FRAME) - WARM), f1 = Math.min(st.frames, Math.ceil(b * RATE / FRAME) + 2);
    if (!deco) { try { deco = new OfflineAudioContext(2, 1, RATE); } catch (e) { deco = ctx; } }
    return new Promise((ok, no) => {
      const r = deco.decodeAudioData(st.data.slice(f0 * st.fb, f1 * st.fb), ok, no);
      if (r && r.then) r.then(ok, no);
    }).then((buf) => ({ buf, off: a - f0 * FRAME / RATE }));
  }
  /* Two neighbours hold the same notes at the join. If a decoder ever drops or adds samples (none seen so far), the join would jump: look for the right place. */
  function fit(p, was, d, round) {                       // round = the loop begins again: two encodings of the same notes, they never match closely (wind and water least of all)
    const x = was.buf.getChannelData(0), y = d.buf.getChannelData(0), r = d.buf.sampleRate, w = 384;
    const i = Math.round((was.off + p.C) * r), j = Math.round(d.off * r);
    if (i + w > x.length || j + w > y.length) return;
    const miss = (l) => { let e = 0, s = 1e-7; for (let q = 0; q < w; q++) { const u = x[i + q], v = y[j + l + q] || 0; e += (u - v) * (u - v); s += u * u + v * v; } return e / s; };
    if (miss(0) < (round ? 0.5 : 0.05)) return;
    let best = [miss(0), 0];
    for (let l = -2 * FRAME; l <= 2 * FRAME; l++) { const m = miss(l); if (m < best[0]) best = [m, l]; }
    if (best[0] < 0.05) { d.off += best[1] / r; note({ shifted: p.id, by: best[1] }); } else note({ join: p.id, miss: +best[0].toFixed(3) });
  }

  // ------------------------------------------------------------------ one sounding piece (all its layers on one clock)
  function start(d, fade, to, opt) {
    const g = ctx.createGain(), h = ctx.createGain(), k0 = opt.k || 0;
    g.connect(h); h.connect(to); g.gain.value = 0;       // g only fades in, h only fades out: no curve is ever cancelled (Safari)
    const p = Object.assign(d, { g, h, k0, t0: now() + 0.1 - k0 * d.C, ahead: opt.ahead, bed: !!opt.bed, epoch: 0, dead: false, begun: false, fade, late: 0 });
    for (const st of p.stems) {
      st.g = ctx.createGain(); st.g.gain.value = lin(p.bed ? opt.level : (layers[st.name] || 0)); st.g.connect(g);
      st.k = k0; st.live = new Set(); st.last = null; st.feeding = false;
    }
    return p;
  }
  async function ready(p) {                              // the first piece of every layer, then all of them start on the same sample
    const first = await Promise.all(p.stems.map((st) => decode(p, st, p.k0 % p.n)));
    if (p.dead) return false;
    p.t0 = now() + 0.09 - p.k0 * p.C; p.begun = true;
    p.g.gain.setValueCurveAtTime(UP.map((v) => v * lin(p.gain)), now() + 0.08, Math.max(0.05, p.fade));
    p.stems.forEach((st, i) => { put(p, st, p.k0, first[i]); st.k = p.k0 + 1; });
    feed(p);
    return true;
  }
  function put(p, st, k, d) {
    const T = p.t0 + k * p.C, s = ctx.createBufferSource(), g = ctx.createGain(), gg = g.gain;
    if (st.last && st.last.k === k - 1 && !(p.bed && k % p.n === 0)) fit(p, st.last, d, k % p.n === 0);
    d.k = k; st.last = d; s.buffer = d.buf; s.connect(g); g.connect(st.g);
    if (k > p.k0) { gg.value = 0; gg.setValueAtTime(0, T); gg.linearRampToValueAtTime(1, T + XF); } else gg.setValueAtTime(1, T);
    gg.setValueAtTime(1, T + p.C); gg.linearRampToValueAtTime(0, T + p.C + XF);
    s.start(T, d.off, p.C + XF + 0.004);
    const v = { s, g, end: T + p.C + XF, mb: d.buf.length * d.buf.numberOfChannels * 4 / 1048576 };
    st.live.add(v);
    s.onended = () => { s.disconnect(); g.disconnect(); st.live.delete(v); };
  }
  function feed(p) {
    const ahead = p.bed ? p.ahead : (busy ? AHEAD_BUSY : p.ahead);
    for (const st of p.stems) if (!st.feeding) (async () => {
      st.feeding = true;
      try {
        while (!p.dead && p.t0 + st.k * p.C - now() < ahead) {
          const k = st.k, epoch = p.epoch, d = await decode(p, st, k % p.n);
          if (p.dead) break;
          if (epoch !== p.epoch) continue;               // the page stood still meanwhile and the piece was set anew
          if (p.t0 + k * p.C < now() + 0.02) { again(p, k); continue; }
          put(p, st, k, d); st.k = k + 1;
        }
      } catch (e) { note({ error: p.id + ': ' + e }); p.dead = true; if (cur === p) cur = null; }
      st.feeding = false;
    })();
  }
  function again(p, k) {                                 // too late (a very long standstill): all layers go on together from piece k
    p.epoch++; p.late++; note({ late: p.id, k });
    for (const st of p.stems) { for (const v of st.live) { try { v.s.stop(); } catch (e) { /* not started */ } } st.k = k; st.last = null; }
    p.t0 = now() + 0.3 - k * p.C;
  }
  function drop(p, fade) {                               // equal-power way out; what is not needed any more is let go at once
    if (p.dead) return;
    const t = now() + 0.02, end = t + Math.max(0.05, fade); p.dead = true; if (!p.bed) leaving.add(p);
    if (p.begun) places[p.id] = { k: Math.max(0, Math.floor((t - p.t0) / p.C)), at: Date.now() };
    try { p.h.gain.setValueCurveAtTime(DOWN, t, Math.max(0.05, fade)); } catch (e) { p.h.gain.value = 0; }
    for (const st of p.stems) for (const v of st.live) { try { v.s.stop(Math.min(v.end + 0.01, end + 0.02)); } catch (e) { /* over */ } }
    setTimeout(() => { leaving.delete(p); for (const st of p.stems) { for (const v of st.live) { v.s.disconnect(); v.g.disconnect(); } st.live.clear(); st.g.disconnect(); st.last = null; st.data = null; } p.g.disconnect(); p.h.disconnect(); }, (fade + 0.5) * 1000);
  }

  // ------------------------------------------------------------------ music: a list of pieces for a place, two rounds, then a rest
  function playlist(ids, o) {
    ids = (ids || []).filter((x) => book.tracks[x]);
    const key = ids.join();
    if (list && list.key === key) return;
    const same = list && cur && ids.indexOf(cur.id) >= 0;                          // the piece that plays belongs to the new place too: it goes on
    list = { key, ids, o: o || {}, i: same ? ids.indexOf(cur.id) : 0, rest: 0, same };
    if (!same) begin();
  }
  async function begin() {
    if (!list) return;
    const mine = ++job, id = list.ids[list.i % Math.max(1, list.ids.length)], o = list.o, fade = o.fade || 1.6;
    if (!id || !on) { if (cur) drop(cur, id ? 0.3 : fade); cur = null; return; }
    if (!allowed() || !make()) return;                   // the first touch comes back here
    let d;
    try { d = await load(id); } catch (e) { note({ error: String(e) }); if (mine === job && list) list.rest = now() + 20; return; }
    if (mine !== job || !on) return;                     // the player has already gone somewhere else
    const was = places[id], k = was && !o.fresh && Date.now() - was.at < KEEP_PLACE * 1000 ? was.k % d.n : 0;
    const p = start(d, cur ? fade : (o.first || 0.8), tone, { k, ahead: AHEAD });
    let ok = false; try { ok = await ready(p); } catch (e) { note({ error: id + ': ' + e }); p.dead = true; }
    if (!ok) return;
    if (mine !== job) { drop(p, 0.1); return; }
    const old = cur; cur = p; if (old) drop(old, fade);
    if (hushDb) hush(hushDb);
  }
  function pump() {
    if (!ctx || ctx.state !== 'running') return;
    if (cur) feed(cur);
    for (const id in beds) feed(beds[id]);
    if (!list || !on) return;
    const o = list.o, leave = o.leave === undefined ? 4 : o.leave;
    if (cur && !list.rest && now() > cur.t0 + (cur.k0 + (o.loops || 2) * cur.n) * cur.C - leave) {
      drop(cur, leave || 0.1); places[cur.id] = null; cur = null; job++;
      const [a, b] = o.rest || [35, 70]; list.rest = now() + leave + a + Math.random() * (b - a); list.i++;
    } else if (!cur && list.rest && now() > list.rest) { list.rest = 0; begin(); }
  }

  // ------------------------------------------------------------------ the quiet world: {birds_day: 0, sky_wind: -6} = which beds and how loud (dB)
  async function ambience(set, fade) {
    bedsWant = set || {}; fade = fade || 2.5; const mine = ++bedJob;
    if (!ctx) { if (allowed()) make(); else return; }
    for (const id in beds) if (!ambOn || !(id in bedsWant)) { drop(beds[id], Math.min(fade, 3.5)); delete beds[id]; }   // (4 s lie ready: longer it would break off)
    if (ambOn) for (const id of Object.keys(bedsWant)) {
      if (beds[id]) { for (const st of beds[id].stems) st.g.gain.setTargetAtTime(lin(bedsWant[id]), now(), fade / 3); continue; }
      let d; try { d = await load(id); } catch (e) { note({ error: String(e) }); continue; }
      if (mine !== bedJob) return;                       // already somewhere else
      const p = start(d, fade, amb, { level: bedsWant[id], bed: true, ahead: AHEAD_BED, k: Math.floor(Math.random() * d.n) }); beds[id] = p;
      ready(p).catch((e) => { note({ error: id + ': ' + e }); p.dead = true; if (beds[id] === p) delete beds[id]; });
    }
  }

  // ------------------------------------------------------------------ little sounds
  const DEQ = [1, 7, 21, 45, 84, 138, 211, 304, 421, 562, 731, 928, 1157, 1419, 1715, 2048].map((f) => [0.75, -0.75, 2.5, -2.5, 4.5, -4.5, 7, -7].map((q) => (q < 0 ? -1 : 1) * Math.floor(Math.abs(f * q) + 0.5)));
  function qoa(u8) {                                     // "Quite OK Audio" (qoaformat.org): slices of 20 samples in 8 bytes, predicted from the last four; one channel
    const v = new DataView(u8.buffer, u8.byteOffset, u8.byteLength), n = v.getUint32(4);
    if (v.getUint32(0) !== 0x716F6166 || u8[8] !== 1) throw new Error('not a little sound');
    const x = new Float32Array(n), h = [0, 0, 0, 0], w = [0, 0, 0, 0]; let at = 8, o = 0;
    while (o < n) {
      const count = v.getUint16(at + 4); at += 8;
      for (let i = 0; i < 4; i++) { h[i] = v.getInt16(at + 2 * i); w[i] = v.getInt16(at + 8 + 2 * i); }
      at += 16;
      for (let done = 0; done < count; done += 20, at += 8) {
        const a = v.getUint32(at), b = v.getUint32(at + 4), q = DEQ[a >>> 28], m = Math.min(20, count - done);
        for (let i = 0; i < m; i++) {
          const r = q[i < 9 ? (a >>> (25 - 3 * i)) & 7 : i === 9 ? ((a & 1) << 2) | (b >>> 30) : (b >>> (57 - 3 * i)) & 7];
          let y = ((h[0] * w[0] + h[1] * w[1] + h[2] * w[2] + h[3] * w[3]) >> 13) + r; y = y < -32768 ? -32768 : y > 32767 ? 32767 : y;
          const d = r >> 4; for (let j = 0; j < 4; j++) w[j] += h[j] < 0 ? -d : d;
          h[0] = h[1]; h[1] = h[2]; h[2] = h[3]; h[3] = y; x[o++] = y / 32768;
        }
      }
    }
    return x;
  }
  /* file = one take ("tap_3"), data = base64 of the packed sound */
  function give(file, data, rate) {
    if (takes.has(file) || !(ctx || (allowed() && make()))) return;
    try {
      const x = qoa(Uint8Array.from(atob(data), (c) => c.charCodeAt(0))), b = ctx.createBuffer(1, x.length, rate); b.getChannelData(0).set(x);
      takes.set(file, b); fxMb += x.length / 262144;
      for (const [f, old] of takes) { if (fxMb <= FX_MB || f === file) break; takes.delete(f); fxMb -= old.length / 262144; }
    } catch (e) { note({ error: file + ': ' + e }); }
  }
  /* from one side, -1 left .. 1 right (null = from the middle, or a browser without it). The node takes 3 dB in the middle: the gain before it gives them back */
  const aside = (side) => { if (!side || !ctx.createStereoPanner) return null; const p = ctx.createStereoPanner(); p.pan.value = side; p.connect(fx); return p; };
  /* 1 = it sounds (or nothing may sound now), 0 = this take is not here: give() it first. fam = its family, most = how many of the family at once */
  function sfx(file, fam, db, speed, most, side) {
    if (!ctx || ctx.state !== 'running') {
      if (performance.now() - woke > 600) return 1;      // no touch yet, or the page sleeps: nothing is kept for later
      if (!ctx && !make()) return 1;
    }
    const b = takes.get(file); if (!b) return 0;
    takes.delete(file); takes.set(file, b);              // the last one used is the last one to go
    const own = [...voices].filter((v) => v.fam === fam);
    if (own.length >= most) quiet(own[0], 0.012); else if (voices.size >= VOICES) quiet(voices.values().next().value, 0.012);
    const s = ctx.createBufferSource(), g = ctx.createGain(), p = aside(side), v = { fam, s, g }; s.buffer = b; s.playbackRate.value = speed; g.gain.value = lin(db) * (p ? Math.SQRT2 : 1); s.connect(g); g.connect(p || fx);
    s.onended = () => { voices.delete(v); s.disconnect(); g.disconnect(); if (p) p.disconnect(); };
    voices.add(v); s.start();
    return 1;
  }
  function quiet(v, sec) { voices.delete(v); const t = now(); v.g.gain.setValueAtTime(v.g.gain.value, t); v.g.gain.linearRampToValueAtTime(0, t + sec); try { v.s.stop(t + sec + 0.01); } catch (e) { /* over */ } }
  const sfxStop = (fam, sec) => { for (const v of [...voices]) if (!fam || v.fam === fam) quiet(v, sec || 0.03); if (!fam) near([]); };
  /* A take as a round without a seam. Its ends are soft (takes that were made to overlap): the end lies over the beginning. A jump at the join: a short
     cross-fade. Else it is a round already. */
  const rounds = new Map(), endless = new WeakMap();
  function round(b) {
    if (endless.has(b)) return endless.get(b);
    const x = b.getChannelData(0), n = x.length, r = b.sampleRate, w = Math.min(n >> 2, Math.round(0.015 * r)), level = (i, m) => { let e = 1e-12; for (let q = i; q < i + m; q++) e += x[q] * x[q]; return Math.sqrt(e / m); };
    const all = level(0, n), soft = level(0, w) < 0.35 * all && level(n - w, w) < 0.35 * all; let step = 0; for (let q = 1; q < n; q += 7) step += Math.abs(x[q] - x[q - 1]);
    const jump = Math.abs(x[0] - x[n - 1]) > 8 * step / Math.ceil((n - 1) / 7), f = Math.min(n >> 2, Math.round((soft ? 0.25 : 0.08) * r));
    let o = b;
    if (soft || jump) {
      o = ctx.createBuffer(1, n - f, r); const y = o.getChannelData(0); y.set(x.subarray(0, n - f));
      for (let q = 0; q < f; q++) { const u = q / f * Math.PI / 2; y[q] = soft ? x[q] + x[n - f + q] : x[q] * Math.sin(u) + x[n - f + q] * Math.cos(u); }
    }
    endless.set(b, o); return o;
  }
  /* All that goes on sounding in the world now: [[key, file, dB, side], ...] (or as text). Who is not in the list fades out, who is new fades in, both within
     0.4 s. -> "" = done; "a,b" = these takes are not here: give() them and ask again; "-" = no sound yet (no touch), ask again. */
  function near(text) {
    if (!ctx || ctx.state !== 'running') return '-';
    const want = typeof text === 'string' ? JSON.parse(text) : text, t = now(), keep = new Set(), lack = [];
    for (const [key, file, db, side] of want) {
      let v = rounds.get(key); keep.add(key);
      if (!v) {
        const b = takes.get(file); if (!b) { lack.push(file); continue; }
        const s = ctx.createBufferSource(), g = ctx.createGain(), p = aside(side || 1e-4); s.buffer = round(b); s.loop = true; g.gain.value = 0; s.connect(g); g.connect(p || fx);
        v = { s, g, p }; rounds.set(key, v); s.start(t, Math.random() * s.buffer.duration);
      }
      v.g.gain.setTargetAtTime(lin(db) * (v.p ? Math.SQRT2 : 1), t, 0.12); if (v.p) v.p.pan.setTargetAtTime(side, t, 0.12);
    }
    for (const [key, v] of rounds) if (!keep.has(key)) {
      rounds.delete(key); v.g.gain.setTargetAtTime(0, t, 0.09); v.s.stop(t + 0.45);
      v.s.onended = () => { v.s.disconnect(); v.g.disconnect(); if (v.p) v.p.disconnect(); };
    }
    return lack.join();
  }

  // ------------------------------------------------------------------ hands of the game
  const glide = (param, v, sec) => { if (param) param.setTargetAtTime(v, now(), sec); };
  const volume = (v, sec) => { vol = v; if (out) { out.gain.cancelScheduledValues(now()); glide(out.gain, v, sec || 0.08); } };
  const dip = (db, hold) => { if (!out) return; const t = now(); out.gain.cancelScheduledValues(t); out.gain.setTargetAtTime(vol * lin(db), t, 0.06); out.gain.setTargetAtTime(vol, t + hold, 0.4); };
  const muffle = (yes) => { asleep = yes; if (tone) glide(tone.frequency, yes ? 1100 : 18000, yes ? 0.5 : 0.25); };       // asleep under a blanket: the music steps behind a door
  const layer = (n, db, sec) => { layers[n] = db; if (cur) for (const st of cur.stems) if (st.name === n) glide(st.g.gain, lin(db), (sec || 0.6) / 3); };
  /* Somebody talks: the melody of a piece with layers steps back; a piece in one file opens a place where a voice sits (6 dB around 1.5 kHz) and plays 2 dB
   * softer. Between 700 and 3500 Hz that is 1 dB less than two layers with the tune 9 dB down (round 10; it was 4 dB softer as a whole). */
  const hush = (db) => {
    const two = cur && cur.stems.length > 1; hushDb = db; layer('lead', db, 0.6); if (talk) { glide(talk.gain, two ? 1 : lin(db * 0.22), 0.2); glide(room.gain, two ? 0 : db * 0.67, 0.2); }
  };
  const enable = (yes) => { if (on === yes) return; on = yes; if (!yes) { job++; if (cur) drop(cur, 0.3); cur = null; if (list) list.rest = 0; for (const p of leaving) for (const st of p.stems) glide(st.g.gain, 0, 0.08); } else begin(); paint(); };
  const ambVolume = (v) => { ambVol = v; if (amb) glide(amb.gain, v, 0.08); }, ambEnable = (yes) => { if (ambOn === yes) return; ambOn = yes; ambience(bedsWant, 0.6); };
  const silentPlay = (yes) => { silent = yes; session(); };
  const gameReady = () => { busy = false; };             // the engine stands: ten seconds in advance are enough
  const mb = () => { let a = 0; const all = Object.values(beds).concat(cur ? [cur] : []); for (const p of all) for (const st of p.stems) { a += (st.data ? st.data.byteLength : 0) / 1048576; for (const v of st.live) a += v.mb; } return +(a + fxMb).toFixed(1); };
  const state = () => ({ ctx: ctx ? ctx.state : 'none', time: ctx ? +now().toFixed(2) : 0, want: list ? list.key : '', playing: cur ? cur.id : '', at: cur && ctx ? +(((now() - cur.t0) % cur.sec)).toFixed(1) : 0,
    resting: !!(list && list.rest), beds: Object.keys(beds), near: [...rounds.keys()], sfx: voices.size, takes: takes.size, mb: mb(), on, vol, ambOn, ambVol, silent, late: cur ? cur.late : 0, log });

  // ------------------------------------------------------------------ the loading page: a small note, "Tap for music"
  let button = null, choice = '';
  const zh = () => { if (window.mlclZh) return window.mlclZh(); let l = ''; try { l = localStorage.getItem('mlcl_lang') || ''; } catch (e) { /* private window */ } return /^zh/i.test(l || navigator.language || ''); };
  function paint() {
    if (!button) return;
    const going = touched && on;
    button.className = going ? 'on' : (on ? 'ask' : 'off');
    button.setAttribute('aria-label', zh() ? (going ? '关掉音乐' : '打开音乐') : (going ? 'Music off' : 'Music on'));
  }
  document.addEventListener('DOMContentLoaded', () => {
    if (window.MLCL_MUSIC) setup(window.MLCL_MUSIC);
    try { const s = JSON.parse(localStorage.getItem('mlcl_audio') || '{}'); if (s.m !== undefined) vol = +s.m; if (s.on !== undefined) on = !!s.on; if (s.a !== undefined) ambVol = +s.a; if (s.aon !== undefined) ambOn = !!s.aon; silent = !!s.s; } catch (e) { /* first visit */ }
    const st = document.getElementById('status'); if (!st || !book.tracks.title) return;
    const css = document.createElement('style');
    css.textContent = '#mlcl-note{position:absolute;z-index:6;top:max(14px,env(safe-area-inset-top,0px));right:max(16px,env(safe-area-inset-right,0px));height:44px;min-width:44px;padding:0 9px;display:flex;align-items:center;gap:8px;border:3px solid #fff;border-radius:999px;background:#FFF9F0;color:#765744;font:700 15px/1 ui-rounded,"Nunito","PingFang SC",sans-serif;box-shadow:0 3px 10px rgba(120,90,130,.25);cursor:pointer;-webkit-appearance:none}'
      + '#mlcl-note svg{width:22px;height:22px;display:block}#mlcl-note.ask{padding-right:16px}#mlcl-note.on span,#mlcl-note.off span{display:none}#mlcl-note .slash{display:none}#mlcl-note.off .slash{display:inline}#mlcl-note.off .n{opacity:.4}'
      + '#mlcl-note.on .n{animation:mlcl-note 1.36s ease-in-out infinite}@keyframes mlcl-note{0%,100%{transform:translateY(1px)}50%{transform:translateY(-1.5px)}}@media (prefers-reduced-motion:reduce){#mlcl-note.on .n{animation:none}}';
    document.head.appendChild(css);
    button = document.createElement('button'); button.id = 'mlcl-note'; button.type = 'button';
    button.innerHTML = '<svg viewBox="0 0 22 22"><g class="n" fill="#E8789A"><ellipse cx="6.2" cy="17" rx="3.6" ry="2.9"/><ellipse cx="16.2" cy="14.8" rx="3.6" ry="2.9"/><path d="M8.2 17V5.2L19.8 2.6V14.8H18V7L10 8.8V17Z"/></g><path class="slash" d="M3 3L19 19" stroke="#765744" stroke-width="2.4" stroke-linecap="round"/></svg><span></span>';
    button.querySelector('span').textContent = zh() ? '点一下，听音乐' : 'Tap for music';
    let was = false;
    button.addEventListener('pointerdown', () => { was = touched && on; });       // the touch that started the music must not switch it off again
    button.addEventListener('click', () => { enable(!was); choice = was ? 'off' : 'on'; paint(); });
    st.appendChild(button); paint();
    for (const e of ['pointerup', 'touchend', 'keydown']) window.addEventListener(e, () => setTimeout(paint, 0), { passive: true });
  });

  return { setup, playlist, ambience, volume, dip, muffle, layer, hush, enable, ambVolume, ambEnable, silentPlay, gameReady, give, sfx, sfxStop, near, state, mb, choice: () => choice,
    _: { make, load, start, ready, feed, put, decode, drop, qoa, round, takes, get ctx() { return ctx; }, get cur() { return cur; }, get out() { return out; }, get tone() { return tone; }, get talk() { return talk; }, get room() { return room; }, beds, set busy(v) { busy = v; }, set touched(v) { touched = v; } } };
})();
