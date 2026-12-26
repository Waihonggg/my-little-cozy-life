/* packs.js - the game's one big file (index.pck) in parts. Design and measurements: docs/round8/audit_speed.md 8; written for the web
   export of Godot 4.7.2 without threads. make_site.py puts it into the page BEFORE the engine's script, together with the list of parts:
     window.MLCL_PACKS = {total, dir: [place, size], parts: [{n: file, g: stage, o: place in the pack, s: size}], base: 'packs/',
                          wasm: {n, s, br: {n, s}}, disk: [stages], sw: false}

   - The engine opens "index.pck" in its in-memory file system. mount() gives it a file of the full size whose bytes come from the
     parts. The parts of the stage "boot" hold the list of files and everything the title needs.
   - The other parts arrive while the player reads and plays. A worker loads them, so neither the engine's start nor the game waits.
   - A file that is asked for before its part is here is fetched on the spot with one blocking request for just that file: the picture
     stands still for a moment, but the game never sees a missing file (and never keeps a placeholder).
   - A saved home shows pictures out of many parts. When these are new (first visit after an update), the game names them at the title
     (gather) and just these files come side by side, without stopping the page.
   - Parts of the stages in "disk" stay in the browser's storage: the page only holds a handle (Blob) and reads single files from it
     when the game asks (1 to 3 ms each), so half of the pack never takes memory.
   - Every part is kept in Cache Storage under a name that contains its content's hash: a later visit loads nothing, an update only
     what changed. index.html always comes from the site when the site answers: nobody can be locked into an old build.
   - A picture that the game will need in a moment can be decoded beside it, by the browser in a worker (decode, put;
     scripts/managers/WebPics.gd): the engine has one thread, a picture of an isle held it for 40 ms on a new phone and for 160 on a slow one.
   - A line that breaks or goes silent for STALL ms is asked again from the byte where it stopped. While it is gone and parts are missing
     the page says so and the game stands still (line(), mlclGuard.line): nobody taps into a page whose files cannot come. */
(function () {
	'use strict';
	var M = window.MLCL_PACKS;
	if (!M) { return; }
	var CACHE = 'mlcl-parts-v1';
	var HERE = new URL('./', document.baseURI).href;
	var net = window.fetch.bind(window);
	var parts = M.parts.map(function (p, i) { return { i: i, n: p.n, g: p.g, o: p.o, s: p.s, got: 0, data: null, done: false, blob: null, extra: [], near: [], whole: false }; });
	var first = parts.filter(function (p) { return p.g === 'boot'; });
	var fileO = null, fileS = null, fileN = null;  // the list of files: place, size (and name, when tracing), sorted by place
	var imports = {}, asked = {};                  // "assets/x.webp" -> its .import file; split_pack.py puts the picture itself right behind it
	var rigs = {}, jobs = [];                      // "assets/pets/rig/x.rig" -> the file itself; what gather() asks for
	var pics = {}, made = {}, eye = null, cannot = false;      // "assets/x.webp" -> the picture itself, a plain WebP; what decode() works on, its worker
	var kept = {}, known = Promise.resolve();      // parts that lie in the browser's storage: they come first, and gather() does not ask the net for them
	var trace = M.trace ? { read: {}, step: 'title', order: [] } : null;   // which files each step of a visit loads (make_traces.sh)
	var queue = [], later = [], fails = 0, worker = null;
	var bad = 0, lost = false, covered = false, look = 0;    // tries that failed in a row; the line is gone; the card says so
	var engineHere = null, engineGate = new Promise(function (ok) { engineHere = ok; });   // the background parts never share the line with the engine
	var S = { disk_reads: 0, disk_ms: 0, disk_bytes: 0, gathered: 0, misses: 0, miss_ms: 0, miss_bytes: 0, cache_parts: 0, net_parts: 0, bad_ranges: 0, again: 0, t: {}, last_miss: '', wasm: '', disk: true };

	try { known = caches.open(CACHE).then(function (c) { return c.keys(); }).then(function (l) { l.forEach(function (q) { kept[q.url] = 1; }); }).catch(function () {}); } catch (e) { /* a private window may have none */ }

	function zh() { return /^zh/.test(document.documentElement.lang || navigator.language || ''); }
	function url(n) { return new URL((M.base || 'packs/') + n, HERE).href; }
	function find(at) {                            // part that holds pack place "at"
		var a = 0, b = parts.length - 1;
		while (a < b) { var m = (a + b + 1) >> 1; if (parts[m].o <= at) { a = m; } else { b = m - 1; } }
		return parts[a];
	}

	/* ---- one part from Cache Storage, else from the net. Runs in the page (stage boot) and in the worker (all others): it must not
	   use anything from outside. o = {url, size, hash, cache, first, disk, stall, tries}; tell(bytes so far) */
	async function get(o, tell) {
		var c = null, r = null, hit = false, whole = false, got = 0, d = null, bell = 0, again = 0;
		try { c = await caches.open(o.cache); r = await c.match(o.url); hit = !!r; } catch (e) { r = null; }   // private windows may have no Cache Storage
		for (var tries = 0; ; tries++) {
			var stop = new AbortController();
			var alive = function () { clearTimeout(bell); bell = setTimeout(function () { stop.abort(); }, o.stall); };
			try {
				if (hit) {
					if (o.disk) {
						var b0 = await r.blob();
						if (b0.size !== o.size) { throw new Error('cached part is damaged'); }
						return { blob: b0, hit: true, again: again };
					}
					d = new Uint8Array(await r.arrayBuffer()); got = d.length;
					if (got !== o.size) { throw new Error('cached part is damaged'); }
					tell(got);
					break;
				}
				alive();
				r = await fetch(o.url, { cache: 'no-store', headers: got && !whole ? { Range: 'bytes=' + got + '-' } : {}, priority: o.first ? 'high' : 'low', signal: stop.signal });
				if (r.status === 404) { clearTimeout(bell); return { gone: true }; }
				if (r.status === 200) { got = 0; } else if (r.status !== 206) { throw new Error('HTTP ' + r.status); } else {
					/* GitHub Pages cuts the gzip form of a file when the browser offers gzip: then the total is not the part's size */
					var m = /^bytes (\d+)-\d+\/(\d+)$/.exec(r.headers.get('content-range') || '');
					if (!m || Number(m[1]) !== got || Number(m[2]) !== o.size) { whole = true; got = 0; throw new Error('range'); }
				}
				if (!d || d.length !== o.size) { d = new Uint8Array(o.size); }
				var rd = r.body.getReader();
				for (;;) {
					alive();
					var x = await rd.read();
					if (x.done) { break; }
					if (got + x.value.length > o.size) { whole = true; got = 0; throw new Error('too long'); }
					d.set(x.value, got); got += x.value.length; tell(got);
				}
				if (got !== o.size) { throw new Error('too short'); }
				if (o.hash && self.crypto && crypto.subtle) {      // a damaged part must never get into the cache
					var q = new Uint8Array(await crypto.subtle.digest('SHA-256', d)), h = '';
					for (var i = 0; i < 5; i++) { h += (q[i] + 256).toString(16).slice(1); }
					if (h !== o.hash) { whole = true; got = 0; throw new Error('damaged'); }
				}
				break;
			} catch (e) {
				clearTimeout(bell); r = null;
				if (hit) { hit = false; got = 0; d = null; c.delete(o.url).catch(function () {}); continue; }
				tell(-1);
				if (tries >= o.tries) { throw e; }
				again++;
				await new Promise(function (ok) { setTimeout(ok, 500 * Math.pow(2, Math.min(tries, 3))); });
			}
		}
		clearTimeout(bell);
		if (!hit && c) {
			var put = c.put(o.url, new Response(d, { headers: { 'content-type': 'application/octet-stream' } })).catch(function () {});   // full disk: play on without
			if (!o.first) { await put; }
			if (o.disk) { try { var b1 = await (await c.match(o.url)).blob(); if (b1.size === o.size) { return { blob: b1, hit: false, again: again }; } } catch (e) { /* no room: keep it in memory */ } }
		}
		return { data: d, hit: hit, again: again };
	}

	/* ---- the worker has the whole list and goes through it alone: the engine's start blocks the page for 3 to 12 seconds, and exactly
	   then the line is free */
	try {
		worker = new Worker(URL.createObjectURL(new Blob(['var get=' + get.toString() + ',line=[],busy=false,front="";'
			+ 'function order(){line.sort(function(a,b){return(b.g===front)-(a.g===front)||a.r-b.r;});}'
			+ 'async function run(){if(busy){return;}busy=true;while(line.length){var j=line.shift(),t=0;try{'
			+ 'var r=await get(j.o,function(n){var now=Date.now();if(n<0){postMessage({i:j.i,bad:1});}else if(now-t>200){t=now;postMessage({i:j.i,got:n});}});'
			+ 'if(r.gone){postMessage({i:j.i,gone:true});}else if(r.blob){postMessage({i:j.i,blob:r.blob,hit:r.hit,again:r.again});}else{postMessage({i:j.i,data:r.data,hit:r.hit,again:r.again},[r.data.buffer]);}'
			+ '}catch(e){postMessage({i:j.i,error:String(e)});}}busy=false;}'
			+ 'onmessage=function(m){var d=m.data;if(d.front){front=d.front;}else{line=line.concat(d.add);}order();run();};'], { type: 'text/javascript' })));
		worker.onmessage = function (m) {
			var d = m.data, p = parts[d.i];
			if (d.bad) { line(false); } else if (d.got) { p.got = d.got; line(true); } else if (d.error) { failed(p, d.error); } else { arrived(p, d); }
		};
		worker.onerror = function () {             // no worker (an old browser, a strict setting): the page does it
			worker = null; queue = parts.filter(function (p) { return !p.done && first.indexOf(p) < 0; }); background();
		};
	} catch (e) { worker = null; }
	function job(p) {
		return { i: p.i, g: p.g, r: p.bad > 3 ? 1e6 + p.i : p.r, o: { url: url(p.n), size: p.s, hash: (/-([0-9a-f]{10})\./.exec(p.n) || [])[1], cache: CACHE, stall: 15000, tries: 3,
			disk: S.disk && (M.disk || []).indexOf(p.g) >= 0 } };
	}
	function arrived(p, r) {
		if (r.gone) { updated().catch(function () { failed(p, 'gone'); }); return; }
		p.data = r.data || null; p.blob = r.blob || null; p.got = p.s; p.done = true; p.extra = []; p.near = []; S.again += r.again || 0;
		if (r.hit) { S.cache_parts++; } else { S.net_parts++; }
		if (API.has(p.g)) { S.t[p.g] = Math.round(performance.now()); console.log('PACKS stage ' + p.g + ' is here at ' + S.t[p.g] + ' ms (' + (r.hit ? 'cache' : 'net') + ')'); }
		if (parts.every(function (q) { return q.done; })) { tidy(); }
	}
	function send(p) { if (worker) { worker.postMessage({ add: [job(p)] }); } else { queue.push(p); background(); } }
	function failed(p, e) {                        // the others go on while it waits, then it has its old place in the line again; a part that fails for the fourth time stands behind all others
		console.warn('PACKS ' + p.n + ' ' + e); p.got = 0; fails++; p.bad = (p.bad || 0) + 1;
		var w = { p: p, t: setTimeout(function () { later.splice(later.indexOf(w), 1); send(p); }, Math.min(8000, 1000 * fails)) };
		later.push(w);
	}
	/* a byte came (ok) or a try failed. The card stands only over the game itself: a loading screen waits quietly on its own */
	function line(ok) {
		if (ok) {
			bad = 0; lost = false; clearInterval(look); look = 0;
			if (covered) { covered = false; window.mlclGuard.line(false); }
			return;
		}
		bad++;
		if (lost || (navigator.onLine !== false && bad < 2) || parts.every(function (p) { return p.done; })) { return; }
		lost = true;
		var say = function () { if (lost && !covered && window.mlclGuard && window.mlclGuard.line) { covered = window.mlclGuard.line(true); } };
		say(); look = setInterval(say, 500);
	}
	window.addEventListener('offline', function () { line(false); });
	function awake() {                             // the line is back, or somebody looks again: do not wait for the clock
		if (document.hidden) { return; }
		fails = 0; later.splice(0).forEach(function (w) { clearTimeout(w.t); w.p.bad = 0; send(w.p); });
	}
	window.addEventListener('online', awake);
	document.addEventListener('visibilitychange', awake);
	var busy = false;
	async function background() {                  // the parts behind the first ones, in the order of the list
		if (worker) { worker.postMessage({ add: queue.map(job) }); queue = []; return; }
		if (busy) { return; }
		busy = true;
		while (queue.length) { var p = queue.shift(); if (!p.done) { try { arrived(p, await get(job(p).o, function (n) { if (n < 0) { line(false); } else { p.got = n; line(true); } })); } catch (e) { failed(p, e); } } }
		busy = false;
	}
	/* a part is gone from the site = a new build went online while this page was loading: start again with the new index.html, once */
	function updated() {
		var k = 'mlcl_gone', was = '';
		try { was = sessionStorage.getItem(k) || ''; sessionStorage.setItem(k, parts[0].n); } catch (e) { was = parts[0].n; }
		if (was === parts[0].n) { return Promise.reject(new Error('gone')); }
		return net(HERE, { cache: 'reload' }).then(function () { location.reload(); return new Promise(function () {}); });
	}
	async function tidy() {                        // parts of older builds go away once this build is complete
		console.log('PACKS all here at ' + Math.round(performance.now()) + ' ms');
		if (!window.caches) { return; }
		var keep = {}, c = await caches.open(CACHE).catch(function () { return null; }); if (!c) { return; }
		parts.forEach(function (p) { keep[url(p.n)] = 1; }); keep[url(M.wasm.n)] = 1; if (M.wasm.br) { keep[url(M.wasm.br.n)] = 1; }
		(await c.keys()).forEach(function (q) { if (!keep[q.url]) { c.delete(q); } });
		if (M.sw) { shell().catch(function (e) { console.warn('PACKS offline start not ready: ' + e); }); }
	}
	/* offline start: the small files of exactly THIS build, stored only when all its parts are here; then the worker that uses them */
	async function shell() {
		if (!navigator.serviceWorker) { return; }
		var page = await (await net(HERE, { cache: 'no-cache' })).text();
		if (page.indexOf(parts[0].n) < 0) { return; }       // the site has a newer page by now: next visit
		var names = M.sw;
		var files = await Promise.all(names.map(function (n) { return net(n, { cache: 'force-cache' }); }));
		await caches.delete('mlcl-shell'); var c = await caches.open('mlcl-shell');
		for (var i = 0; i < names.length; i++) { if (files[i].ok) { await c.put(names[i], files[i]); } }
		await c.put('./', new Response(page, { headers: { 'content-type': 'text/html; charset=utf-8' } }));
		await navigator.serviceWorker.register('sw.js');
		console.log('PACKS ready for an offline start');
	}
	if (!M.sw && navigator.serviceWorker) {        // switched off: our own worker goes away, never one of another page of this address
		navigator.serviceWorker.getRegistrations().then(function (l) {
			l = l.filter(function (r) { return r.scope === HERE; });
			l.forEach(function (r) { r.unregister(); }); if (l.length) { caches.delete('mlcl-shell'); }
		}).catch(function () {});
	}

	/* ---- the engine's file */
	function directory(d) {                        // the list of files at M.dir (inside the first part)
		var v = new DataView(d.buffer, d.byteOffset), base = Number(v.getBigUint64(24, true)), p = M.dir[0], n = v.getUint32(p, true), a = [], text = new TextDecoder(); p += 4;
		for (var i = 0; i < n; i++) {
			var l = v.getUint32(p, true), name = text.decode(d.subarray(p + 4, p + 4 + l)).replace(/\0+$/, ''); p += 4 + l;
			a.push([Number(v.getBigUint64(p, true)) + base, Number(v.getBigUint64(p + 8, true)), name]); p += 36;
		}
		a.sort(function (x, y) { return x[0] - y[0]; });
		fileO = new Float64Array(n); fileS = new Float64Array(n); fileN = trace ? a.map(function (x) { return x[2]; }) : null;
		a.forEach(function (x, k) {
			fileO[k] = x[0]; fileS[k] = x[1]; var name = x[2].replace(/^res:\/\//, '');
			if (name.slice(-5) === '.mtex' && k && a[k - 1][2].slice(-7) === '.import') { pics[a[k - 1][2].replace(/^res:\/\//, '').slice(0, -7)] = k; }
			if (name.slice(-7) === '.import') { imports[name.slice(0, -7)] = k; } else if (name.slice(-4) === '.rig') { rigs[name] = k; }
		});
	}
	function fileAt(at) { var a = 0, b = fileO.length - 1; while (a < b) { var m = (a + b + 1) >> 1; if (fileO[m] <= at) { a = m; } else { b = m - 1; } } return a; }
	function keep(p, g) {                          // the engine reads a file in several steps: the last few stay in memory
		p.extra.push(g); var sum = 0; p.extra.forEach(function (q) { sum += q.d.length; });
		while (p.extra.length > 1 && sum > 3e6) { sum -= p.extra.shift().d.length; }
		return g;
	}
	function bytes(text) { var d = new Uint8Array(text.length); for (var i = 0; i < d.length; i++) { d[i] = text.charCodeAt(i) & 255; } return d; }
	function blobText(b) {                         // the bytes of a Blob at once; '' = this browser cannot
		var u = URL.createObjectURL(b), x = new XMLHttpRequest(), s = '';
		try { x.open('GET', u, false); x.overrideMimeType('text/plain; charset=x-user-defined'); x.send(); s = x.responseText; } catch (err) { s = ''; }
		URL.revokeObjectURL(u); return s;
	}
	function disk(p, a, e) {                       // one file out of a part in the browser's storage; null = it did not work, ask the net
		var t = performance.now(), s = blobText(p.blob.slice(a, e));
		if (s.length !== e - a) { inMemory(); return null; }
		S.disk_reads++; S.disk_bytes += s.length; var g = keep(p, { a: a, d: bytes(s) }); S.disk_ms += performance.now() - t; return g;
	}
	function inMemory() {                          // reading from the storage failed: from now on the parts live in memory
		if (S.disk) { console.warn('PACKS reads from memory'); }
		S.disk = false;
		parts.forEach(function (p) {
			var b = p.blob; if (!b) { return; }
			p.blob = null; b.arrayBuffer().then(function (d) { p.data = new Uint8Array(d); p.extra = []; }).catch(function (e) { p.done = false; failed(p, e); });
		});
	}
	/* what gather() has noted, six files side by side */
	function gatherNext() {
		var j = null; while (jobs.length && !j) { j = jobs.shift(); if (j.p.done || S.bad_ranges) { j.left = false; j = null; } }
		if (!j) { return; }
		net(url(j.p.n), { cache: 'no-store', priority: 'high', headers: { Range: 'bytes=' + j.a + '-' + (j.e - 1) } }).then(function (r) {
			var m = /^bytes (\d+)-\d+\/(\d+)$/.exec(r.headers.get('content-range') || '');
			if (r.status === 206 && m && Number(m[1]) === j.a && Number(m[2]) === j.p.s) { return r.arrayBuffer(); }
			if (r.status === 206 || r.status === 200) { S.bad_ranges++; }        // this browser and this server cannot do single files: then whole parts
			throw new Error('HTTP ' + r.status);
		}).then(function (b) {
			if (b.byteLength === j.e - j.a && !j.p.done) { j.p.near.push({ a: j.a, d: new Uint8Array(b) }); S.gathered++; }
			line(true); return false;
		}).catch(function (e) {
			console.warn('PACKS gather ' + e);
			if (S.bad_ranges || /HTTP/.test(e)) { return false; }
			line(false); j.t = (j.t || 0) + 1; return j.t < 60;      // the line is gone: the title waits for this file, it is asked for again
		}).then(function (again) {
			if (again) { setTimeout(function () { jobs.unshift(j); gatherNext(); }, 1500); return; }
			j.left = false; gatherNext();
		});
	}
	var gathers = [];
	function alone(k, z) {                         // file k (up to z: behind an .import lies its picture) on its own, ahead of its part. null = not necessary or not possible
		var p = find(fileO[k]), e = Math.min(p.s, fileO[z] + fileS[z] + 1024 - p.o);
		if (p.done || p.whole || find(fileO[z]) !== p) { return null; }
		var j = { p: p, a: fileO[k] - p.o, e: e, left: true, kept: !!kept[url(p.n)] };
		if (!j.kept) { jobs.push(j); }
		return j;
	}
	/* the title wears the season (TitleScene.gd), and its two pictures of every season lie in a part that arrives just behind the title: those of today
	   come on their own while the engine is on its way. Without this the game stood still for them (0.5 s at 10 Mbit/s) */
	function today() {
		var m = new Date().getMonth(), s = m === 11 || m < 2 ? '_winter' : (m > 7 ? '_autumn' : ''), like = new RegExp('^assets/ui/title/isle_(main|blossom)' + s + '\\.webp$');
		Object.keys(imports).forEach(function (n) { if (like.test(n) && alone(imports[n], imports[n] + 1)) { gatherNext(); } });
	}

	/* blocking request for the one file at "at" (synchronous XHR: the engine's read() cannot wait) */
	function miss(p, at, len) {
		var t = performance.now(), k = fileAt(at), a = Math.max(0, Math.min(at, fileO[k]) - p.o), z = k + (fileS[k] < 1024 && k + 1 < fileO.length && fileS[k + 1] < 6e5 ? 1 : 0);   // behind a tiny .import lies its picture: both at once
		var e = Math.min(p.s, Math.max(at + len, fileO[z] + fileS[z] + 1024) - p.o);
		if (p.blob) { var f = disk(p, a, e); if (f) { return f; } }
		for (var blinks = 6; ;) {
			var x = new XMLHttpRequest(), st = 0, m = null;
			try {
				x.open('GET', url(p.n), false); x.overrideMimeType('text/plain; charset=x-user-defined');
				if (!p.whole) { x.setRequestHeader('Range', 'bytes=' + a + '-' + (e - 1)); }
				x.send(); st = x.status;
			} catch (err) { st = 0; }
			if (st === 200 && x.responseText.length === p.s) { break; }
			if (st === 206) {
				m = /^bytes (\d+)-\d+\/(\d+)$/.exec(x.getResponseHeader('Content-Range') || '');
				if (m && Number(m[1]) === a && Number(m[2]) === p.s && x.responseText.length === e - a) { break; }
				p.whole = true; S.bad_ranges++; continue;      // the server cut the gzip form: ask for the whole part instead
			}
			if (st === 404) {
				window.alert(zh() ? '游戏有新版本了，点“好”更新。你的进度都在。' : 'The game has a new version. Tap OK to load it. Your progress is safe.');
				location.reload(); throw new Error('updated');
			}
			if (blinks-- > 0) { var w = performance.now() + 350; while (performance.now() < w) { /* the engine waits for this file */ } continue; }      // a line that only blinked: nobody needs to know
			console.warn('PACKS no line for ' + p.g + ' offset ' + (p.o + a)); line(false); blinks = 2;
			window.alert(zh() ? '网络好像断开了。连上网以后点“好”，继续玩。' : 'The connection is gone for a moment. Tap OK when you are online again.');
		}
		var d = bytes(x.responseText), g = { a: st === 200 ? 0 : a, d: d };
		if (st === 200) { p.data = d; } else { keep(p, g); }      // the whole part is here now
		S.misses++; S.miss_ms += performance.now() - t; S.miss_bytes += d.length; S.last_miss = p.g + '@' + at;
		console.log('PACKS MISS ' + p.g + ' offset ' + (p.o + a) + ' ' + d.length + ' bytes ' + Math.round(performance.now() - t) + ' ms');
		return g;
	}
	function note(at, n) {                         // tracing: a file counts for the step in which 90 % of its bytes were read
		for (var k = fileAt(at); k < fileO.length && fileO[k] < at + n; k++) {
			var part = Math.min(at + n, fileO[k] + fileS[k]) - Math.max(at, fileO[k]); if (part <= 0) { continue; }
			var was = trace.read[k] || 0; trace.read[k] = was + part;
			if (was < 0.9 * fileS[k] && was + part >= 0.9 * fileS[k]) { trace.order.push([trace.step, fileN[k], fileS[k]]); }
		}
	}
	function read(stream, buffer, offset, length, position) {
		var n = Math.min(M.total - position, length), done = 0;
		if (n <= 0) { return 0; }
		if (trace) { note(position, n); }
		if (window.mlclWarm) { mlclWarm.tick(); }      // the engine starts or builds a home: no timer comes through, the drawing programs go on here (shaders.js)
		while (done < n) {
			var at = position + done, p = find(at), i = at - p.o, take = Math.min(n - done, p.s - i), src = p.data, sh = 0;
			if (!src) {
				var g = null;
				for (var k = p.extra.length - 1; k >= 0 && !g; k--) { var q = p.extra[k]; if (q.a <= i && i + take <= q.a + q.d.length) { g = q; } }
				for (var l = p.near.length - 1; l >= 0 && !g; l--) { var h = p.near[l]; if (h.a <= i && i + take <= h.a + h.d.length) { g = h; } }
				g = g || miss(p, at, take); src = g.d; sh = g.a; take = Math.min(take, g.d.length - (i - sh));
			}
			buffer.set(src.subarray(i - sh, i - sh + take), offset + done); done += take;
		}
		return n;
	}

	/* ---- pictures decoded beside the game. In a worker, down to plain bytes: Safari decodes in the thread that asks, and to hand it an ImageBitmap
	   took as long as the engine's own way (21 to 27 ms; bytes: 2 to 4). An old browser without OffscreenCanvas says so once, then the engine reads all by itself */
	function blind(why) {
		if (!cannot) { console.warn('PACKS decode ' + why); }
		cannot = true; Object.keys(made).forEach(function (n) { if (!made[n].size) { made[n].size = -1; } });
	}
	function openEye() {
		try {
			eye = new Worker(URL.createObjectURL(new Blob(['onmessage=async function(m){var d=m.data;try{'
				+ 'var b=await createImageBitmap(d.blob,{premultiplyAlpha:"none",colorSpaceConversion:"none"}),w=b.width,h=b.height;'
				+ 'var c=new OffscreenCanvas(w,h),x=c.getContext("2d",{willReadFrequently:true});x.drawImage(b,0,0);b.close();'
				+ 'var p=x.getImageData(0,0,w,h).data.buffer;c.width=c.height=0;postMessage({n:d.n,j:d.j,w:w,h:h,p:p},[p]);'
				+ '}catch(e){postMessage({n:d.n,j:d.j,e:String(e)});}};'], { type: 'text/javascript' })));
			eye.onmessage = function (m) {
				var d = m.data, job = made[d.n];
				if (d.e) { blind(d.n + ' ' + d.e); } else if (job && job.j === d.j) { job.p = d.p; job.w = d.w; job.h = d.h; job.size = d.w * 65536 + d.h; }
			};
			eye.onerror = function () { blind('no worker'); };
		} catch (e) { blind(e); }
	}

	/* ---- what the engine's loader asks for. Its answer to "index.pck" only moves the loading bar: read() gets the bytes from the parts */
	function boot() {
		var ctl = null, body = new ReadableStream({ start: function (k) { ctl = k; } }), told = 0;
		function bar() {
			var sum = 0; first.forEach(function (p) { sum += p.got; });
			if (sum > told) { ctl.enqueue(new Uint8Array(sum - told)); told = sum; }
		}
		Promise.all(first.map(function (p) {
			if (p.done) { return null; }           // after an error the engine's loader asks again
			var o = job(p).o; o.first = true; o.tries = 5; p.got = 0;
			return get(o, function (n) { p.got = Math.max(p.got, n); bar(); }).then(function (r) {
				if (r.gone) { return updated(); }
				arrived(p, r); bar(); return null;
			});
		})).then(function () {
			if (!fileO) { directory(first[0].data); }
			ctl.close();
			S.disk = blobText(new Blob([new Uint8Array([7, 200, 0, 129])])).length === 4;
			return known;
		}).then(function () {
			var here = function (p) { return kept[url(p.n)] ? 0 : 1; };
			queue = parts.filter(function (p) { return !p.done; }).sort(function (x, y) { return here(x) - here(y); }); queue.forEach(function (p, k) { p.r = k; }); engineGate.then(background);
			today();
		}).catch(function (e) { ctl.error(e); });
		return Promise.resolve(new Response(body, { headers: { 'content-type': 'application/octet-stream' } }));
	}
	/* a stream that lives through a broken or silent line: it asks again and goes on behind the last byte */
	function steady(u, size, ranges, one) {
		var got = 0, skip = 0, tries = 0, rd = one ? one.body.getReader() : null, stop = null;
		async function open() {
			stop = new AbortController();
			var bell = setTimeout(function () { stop.abort(); }, 20000);
			var r = await net(u, { cache: 'no-store', priority: 'high', signal: stop.signal, headers: got && ranges ? { Range: 'bytes=' + got + '-' } : {} });
			clearTimeout(bell);
			if (r.status === 404) { await updated(); }
			if (r.status === 206 && !new RegExp('^bytes ' + got + '-\\d+/' + size + '$').test(r.headers.get('content-range') || '')) { ranges = false; throw new Error('range'); }
			if (r.status !== 200 && r.status !== 206) { throw new Error('HTTP ' + r.status); }
			skip = r.status === 200 ? got : 0; rd = r.body.getReader();
		}
		return new ReadableStream({
			pull: async function (ctl) {
				for (;;) {
					var bell = 0;
					try {
						if (!rd) { await open(); }
						bell = setTimeout(function () { if (stop) { stop.abort(); } }, 20000);
						var x = await rd.read(); clearTimeout(bell);
						if (x.done) {
							if (size && got !== size) { throw new Error('too short'); }
							ctl.close(); return;
						}
						var v = x.value;
						if (skip) { var cut = Math.min(skip, v.length); skip -= cut; v = v.subarray(cut); }
						if (v.length) { got += v.length; ctl.enqueue(v); return; }
					} catch (e) {
						clearTimeout(bell); rd = null; S.again++;
						if (++tries > 6 || /gone/.test(e)) { ctl.error(e); return; }
						await new Promise(function (ok) { setTimeout(ok, 500 * Math.min(tries, 6)); });
					}
				}
			}
		});
	}
	async function engine() {
		var w = M.wasm, br = !!w.br, c = null, r = null;
		if (br) { try { new DecompressionStream('brotli'); } catch (e) { br = false; } }      // Safari 18.4+ and Firefox 147+: 6.9 instead of 10.1 MB
		var f = br ? w.br : w, key = url(f.n), body = null;
		try { c = await caches.open(CACHE); r = await c.match(key); } catch (e) { r = null; }
		S.wasm = (r ? 'cache ' : 'net ') + (br ? 'br' : 'plain');
		if (r) { engineHere(); body = r.body; } else {
			body = steady(key, f.s, br);
			if (c) { var two = body.tee(); body = two[0]; c.put(key, new Response(two[1], { headers: { 'content-type': 'application/octet-stream' } })).catch(function () {}); }
		}
		/* its last byte opens the line for the background parts, in the same moment: from the next moment on the engine's start keeps the page busy for seconds */
		body = body.pipeThrough(new TransformStream({ flush: function () { engineHere(); } }));
		return new Response(br ? body.pipeThrough(new DecompressionStream('brotli')) : body, { headers: { 'content-type': 'application/wasm' } });
	}

	var API = window.mlclPacks = {
		state: S,
		/* called by the patched copyToFS of index.js (make_site.py) */
		mount: function (FS, path) {
			if (!/(^|\/)index\.pck$/.test(path)) { return false; }
			FS.writeFile(path, new Uint8Array(0));
			var node = FS.lookupPath(path).node;
			node.usedBytes = M.total;
			node.stream_ops = Object.assign({}, node.stream_ops, { read: read });
			return true;
		},
		/* for the game (scripts/managers/WebPacks.gd) */
		has: function (stage) { return parts.every(function (p) { return p.g !== stage || p.done; }); },
		progress: function (stage) { var a = 0, b = 0; parts.forEach(function (p) { if (p.g === stage) { a += p.got; b += p.s; } }); return b ? a / b : 1; },
		/* 0 = the part with this picture is on its way (and now next), 1 = here, 2 = every part is here */
		here: function (path) {
			if (parts.every(function (q) { return q.done; })) { return 2; }
			var k = imports[path]; if (k === undefined) { return 1; }
			var p = find(fileO[k]), q = find(fileO[Math.min(k + 1, fileO.length - 1)]);
			if (p.done && q.done) { return 1; }
			if (!asked[p.g]) { asked[p.g] = 1; API.want(p.g); }
			return 0;
		},
		want: function (stage) { if (worker) { worker.postMessage({ front: stage }); } queue.sort(function (x, y) { return (y.g === stage) - (x.g === stage); }); },
		/* ids = "sofa_pink,puppy_corgi,hair_bob": the files of these pieces, pets and clothes whose part is not here yet */
		gather: function (ids) {
			var want = {}; ids.split(',').forEach(function (x) { if (x) { want[x] = 1; } });
			API.want('home');
			[imports, rigs].forEach(function (list) {
				Object.keys(list).forEach(function (n) {
					var m = /^assets\/(?:furniture|pets\/(?:rig|wear)|characters\/rig)\/(parts\/)?([^\/]+)\.\w+$/.exec(n), s = m ? m[2] : '';
					while (s && !want[s]) { s = m[1] || /_base$/.test(s) ? s.slice(0, Math.max(0, s.lastIndexOf('_'))) : ''; }      // parts/sofa_pink_front2 belongs to sofa_pink
					if (!s) { return; }
					var k = list[n], j = alone(k, list === imports ? k + 1 : k);
					if (j) { gathers.push(j); }
				});
			});
			for (var i = 0; i < 6; i++) { gatherNext(); }
			return gathers.length;
		},
		/* how many of them are missing. No single files from this server: how many still wait for their whole part */
		gathering: function () {
			if (!S.bad_ranges) { return gathers.filter(function (j) { return j.left && !j.p.done; }).length; }      // the whole part is here: nobody waits for a single file of it any more
			var l = gathers.filter(function (j) { return !j.p.done; });
			l.forEach(function (j) { if (!asked[j.p.g]) { asked[j.p.g] = 1; API.want(j.p.g); } });
			return l.length;
		},
		/* the browser starts to decode this picture. false = not possible (its part is not here, an old browser): the game reads it itself */
		decode: function (path) {
			var k = pics[path], p = k === undefined ? null : find(fileO[k]);
			if (cannot || !p || !(p.data || p.blob) || !window.mlclGL) { return false; }
			if (!eye) { openEye(); if (cannot) { return false; } }
			var a = fileO[k] - p.o, e = a + fileS[k], job = made[path] = { size: 0, p: null, j: performance.now() };
			eye.postMessage({ n: path, j: job.j, blob: p.blob ? p.blob.slice(a, e, 'image/webp') : new Blob([p.data.subarray(a, e)], { type: 'image/webp' }) });
			return true;
		},
		/* 0 = not ready, -1 = it did not work, else width * 65536 + height */
		decoded: function (path) { return made[path] ? made[path].size : -1; },
		/* the picture goes into the engine's texture number "id", with all its smaller copies. id 0 = nobody wants it any more */
		put: function (path, id) {
			var job = made[path], G = window.mlclGL, c = G.currentContext && G.currentContext.GLctx, t = G.textures[id], ok = false;
			delete made[path];
			if (job && job.p && c && t && !c.isContextLost()) {
				var old = c.getParameter(c.TEXTURE_BINDING_2D);
				c.bindTexture(c.TEXTURE_2D, t);
				c.texImage2D(c.TEXTURE_2D, 0, c.RGBA8, job.w, job.h, 0, c.RGBA, c.UNSIGNED_BYTE, new Uint8Array(job.p));
				c.generateMipmap(c.TEXTURE_2D);
				c.texParameteri(c.TEXTURE_2D, c.TEXTURE_MAX_LEVEL, 1000);
				c.bindTexture(c.TEXTURE_2D, old);
				ok = true; S.decoded = (S.decoded || 0) + 1;
			}
			return ok;
		},
		info: function () { return JSON.stringify(Object.assign({ parts: parts.map(function (p) { return [p.n, p.s, p.got]; }) }, S)); },
		step: function (name) { if (trace) { trace.step = name; } },
		traced: function () { return trace ? trace.order : []; }
	};

	/* both downloads begin now, while the browser still fetches the engine's script */
	var early = { 'index.pck': boot(), 'index.wasm': engine() };
	early['index.wasm'].catch(function () {});
	window.fetch = function (u, o) {
		var e = early[u];
		if (e) { delete early[u]; return e; }
		if (u === 'index.pck') { return boot(); }
		if (u === 'index.wasm') { return engine(); }
		return net(u, o);
	};
})();
