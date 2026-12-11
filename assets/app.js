/* 내 사진첩 정리함 — 사진은 서버로 전송되지 않고 브라우저 안에서만 처리됩니다. */
(function () {
  'use strict';

  var MB = 1024 * 1024;
  var THUMB_MAX = 640;           // 썸네일 긴 변(px) — 아이폰 메모리 보호
  var MAX_ITEMS = 1500;          // 한 번에 다루는 최대 항목 수
  var SIM_HAMMING = 12;          // dHash 유사 판정 (64비트 중 다른 비트 수)
  var SIM_WINDOW_MS = 3 * 60 * 1000;

  /* ---------------- helpers ---------------- */
  function $(sel, root) { return (root || document).querySelector(sel); }
  function $$(sel, root) { return Array.prototype.slice.call((root || document).querySelectorAll(sel)); }
  function pad2(n) { return (n < 10 ? '0' : '') + n; }

  function trimNum(s) {
    if (s.indexOf('.') < 0) return s;
    return s.replace(/0+$/, '').replace(/\.$/, '');
  }
  function fmtSize(bytes) {
    if (!bytes || isNaN(bytes)) return '0 MB';
    if (bytes < 1024) return bytes + ' B';
    if (bytes < MB) return Math.round(bytes / 1024) + ' KB';
    if (bytes < 1024 * MB) return trimNum((bytes / MB).toFixed(1)) + ' MB';
    return trimNum((bytes / (1024 * MB)).toFixed(2)) + ' GB';
  }
  function fmtDate(ms) {
    var d = new Date(ms);
    if (isNaN(d.getTime())) return '날짜 없음';
    return d.getFullYear() + '.' + pad2(d.getMonth() + 1) + '.' + pad2(d.getDate());
  }
  function fmtTime(ms) {
    var d = new Date(ms);
    if (isNaN(d.getTime())) return '';
    var h = d.getHours(), ap = h < 12 ? '오전' : '오후';
    var hh = h % 12; if (hh === 0) hh = 12;
    return ap + ' ' + hh + ':' + pad2(d.getMinutes());
  }
  function fmtMonth(ms) {
    var d = new Date(ms);
    return d.getFullYear() + '년 ' + (d.getMonth() + 1) + '월';
  }
  function monthKey(ms) {
    var d = new Date(ms);
    return d.getFullYear() + '-' + pad2(d.getMonth() + 1);
  }
  function fmtRes(w, h) { return w && h ? w + '×' + h : '해상도 정보 없음'; }
  function fmtDuration(sec) {
    if (!sec || !isFinite(sec)) return '';
    var s = Math.round(sec);
    return Math.floor(s / 60) + ':' + pad2(s % 60);
  }
  function ext(name) {
    var m = /\.([A-Za-z0-9]{1,5})$/.exec(name || '');
    return m ? m[1].toUpperCase() : '';
  }

  var toastTimer = null;
  function toast(text, ms) {
    var el = $('#toast');
    el.textContent = text;
    el.hidden = false;
    if (toastTimer) clearTimeout(toastTimer);
    toastTimer = setTimeout(function () { el.hidden = true; toastTimer = null; }, ms || 2200);
  }
  function hideToast() {
    if (toastTimer) clearTimeout(toastTimer);
    toastTimer = null;
    $('#toast').hidden = true;
  }

  function show(name) {
    $$('.screen').forEach(function (s) { s.classList.toggle('on', s.id === 'scr-' + name); });
    try { window.scrollTo(0, 0); } catch (e) {}
  }

  /* ---------------- state ---------------- */
  var state = {
    items: [],
    cats: { shot: [], video: [], burst: [], months: [], monthKeys: [] },
    listCat: null,
    listSel: {},
    swipe: { queue: [], idx: 0, hist: [], scope: '', locked: false },
    nextId: 1,
    busy: false
  };

  function allBytes(items) {
    var t = 0;
    for (var i = 0; i < items.length; i++) t += items[i].size || 0;
    return t;
  }
  function byDecision(kind) {
    return state.items.filter(function (it) { return it.decision === kind; });
  }

  /* ---------------- EXIF (JPEG) ---------------- */
  function parseTiff(dv, base) {
    if (base + 8 > dv.byteLength) return null;
    var tag1 = dv.getUint16(base, false);
    var le;
    if (tag1 === 0x4949) le = true;        // "II"
    else if (tag1 === 0x4D4D) le = false;  // "MM"
    else return null;
    function u16(o) { return dv.getUint16(o, le); }
    function u32(o) { return dv.getUint32(o, le); }
    if (u16(base + 2) !== 42) return null;
    var ifd0 = base + u32(base + 4);
    var exifIfd = 0;
    var dateStr = null;

    function readIFD(off) {
      if (off + 2 > dv.byteLength) return;
      var count = u16(off);
      if (count > 512) return;
      for (var i = 0; i < count; i++) {
        var e = off + 2 + i * 12;
        if (e + 12 > dv.byteLength) return;
        var tag = u16(e), type = u16(e + 2), cnt = u32(e + 4);
        if (tag === 0x8769) { exifIfd = base + u32(e + 8); }
        else if ((tag === 0x0132 || tag === 0x9003) && type === 2 && cnt >= 19) {
          var vo = base + u32(e + 8);
          var s = '';
          for (var k = 0; k < 19; k++) {
            if (vo + k >= dv.byteLength) break;
            var ch = dv.getUint8(vo + k);
            if (!ch) break;
            s += String.fromCharCode(ch);
          }
          if (!dateStr || tag === 0x9003) dateStr = s;
        }
      }
    }
    readIFD(ifd0);
    if (exifIfd) readIFD(exifIfd);
    if (!dateStr) return null;
    var m = /^(\d{4}):(\d{2}):(\d{2})[ T](\d{2}):(\d{2}):(\d{2})/.exec(dateStr);
    if (!m) return null;
    var t = new Date(+m[1], +m[2] - 1, +m[3], +m[4], +m[5], +m[6]).getTime();
    return isNaN(t) ? null : t;
  }

  function readExifDate(file) {
    return new Promise(function (resolve) {
      var isJpeg = /jpeg|jpg/i.test(file.type || '') || /\.jpe?g$/i.test(file.name || '');
      if (!isJpeg) { resolve(null); return; }
      var slice = file.slice(0, 192 * 1024);
      var reader = (slice.arrayBuffer ? slice.arrayBuffer() : null);
      if (!reader) { resolve(null); return; }
      reader.then(function (buf) {
        try {
          var dv = new DataView(buf);
          if (dv.byteLength < 4 || dv.getUint16(0, false) !== 0xFFD8) { resolve(null); return; }
          var off = 2, guard = 0;
          while (off + 4 <= dv.byteLength && guard++ < 80) {
            var marker = dv.getUint16(off, false);
            if ((marker & 0xFF00) !== 0xFF00) break;
            if (marker === 0xFFDA || marker === 0xFFD9) break;
            var size = dv.getUint16(off + 2, false);
            if (marker === 0xFFE1) {
              if (dv.getUint32(off + 4, false) === 0x45786966) resolve(parseTiff(dv, off + 10));
              else resolve(null);
              return;
            }
            if (size < 2) break;
            off += 2 + size;
          }
          resolve(null);
        } catch (e) { resolve(null); }
      }, function () { resolve(null); });
    });
  }

  /* ---------------- thumbnails & hash ---------------- */
  function lumAt(data, i) { return 0.299 * data[i] + 0.587 * data[i + 1] + 0.114 * data[i + 2]; }

  function dHashFromSource(source) {
    var out = { dh: null, ah: null };
    try {
      var c = document.createElement('canvas');
      c.width = 9; c.height = 8;
      var g = c.getContext('2d');
      g.drawImage(source, 0, 0, 9, 8);
      var d = g.getImageData(0, 0, 9, 8).data;
      var bits = '';
      for (var y = 0; y < 8; y++) {
        for (var x = 0; x < 8; x++) {
          var l = lumAt(d, (y * 9 + x) * 4);
          var r = lumAt(d, (y * 9 + x + 1) * 4);
          bits += (l > r ? '1' : '0');
        }
      }
      out.dh = bits;
      c.width = 8; c.height = 8;
      g.drawImage(source, 0, 0, 8, 8);
      var d2 = g.getImageData(0, 0, 8, 8).data;
      var vals = [], sum = 0;
      for (var i = 0; i < 64; i++) {
        var v = lumAt(d2, i * 4);
        vals.push(v);
        sum += v;
      }
      var mean = sum / 64;
      var abits = '';
      for (var j = 0; j < 64; j++) abits += (vals[j] > mean ? '1' : '0');
      out.ah = abits;
      c.width = 1; c.height = 1;
    } catch (e) { /* 해시를 못 만들면 null (연사 묶음에서만 제외) */ }
    return out;
  }

  function hamming(a, b) {
    if (!a || !b || a.length !== b.length) return 64;
    var n = 0;
    for (var i = 0; i < a.length; i++) if (a[i] !== b[i]) n++;
    return n;
  }

  function makeImageThumb(file) {
    return new Promise(function (resolve) {
      var url = URL.createObjectURL(file);
      var img = new Image();
      var done = false;
      function finish(res) {
        if (done) return;
        done = true;
        try { URL.revokeObjectURL(url); } catch (e) {}
        resolve(res);
      }
      var timer = setTimeout(function () { finish({ thumb: null, w: 0, h: 0, hash: null, ahash: null }); }, 20000);
      img.onload = function () {
        try {
          var w = img.naturalWidth || img.width;
          var h = img.naturalHeight || img.height;
          var scale = Math.min(1, THUMB_MAX / Math.max(w, h));
          var tw = Math.max(1, Math.round(w * scale));
          var th = Math.max(1, Math.round(h * scale));
          var c = document.createElement('canvas');
          c.width = tw; c.height = th;
          var g = c.getContext('2d');
          g.drawImage(img, 0, 0, tw, th);
          var thumb = null;
          try { thumb = c.toDataURL('image/jpeg', 0.68); } catch (e) { thumb = null; }
          var hash = dHashFromSource(img);
          c.width = 1; c.height = 1;   // 캔버스 메모리 바로 해제
          clearTimeout(timer);
          finish({ thumb: thumb, w: w, h: h, hash: hash.dh, ahash: hash.ah });
        } catch (e) {
          clearTimeout(timer);
          finish({ thumb: null, w: 0, h: 0, hash: null, ahash: null });
        }
      };
      img.onerror = function () { clearTimeout(timer); finish({ thumb: null, w: 0, h: 0, hash: null, ahash: null }); };
      img.src = url;
    });
  }

  function makeVideoThumb(file) {
    return new Promise(function (resolve) {
      var url = URL.createObjectURL(file);
      var v = document.createElement('video');
      var done = false;
      v.muted = true;
      v.playsInline = true;
      v.setAttribute('playsinline', '');
      v.preload = 'auto';

      function finish(res) {
        if (done) return;
        done = true;
        try { URL.revokeObjectURL(url); } catch (e) {}
        resolve(res);
      }
      function grab(w, h, dur) {
        var thumb = null;
        try {
          var scale = Math.min(1, THUMB_MAX / Math.max(w, h));
          var c = document.createElement('canvas');
          c.width = Math.max(1, Math.round(w * scale));
          c.height = Math.max(1, Math.round(h * scale));
          c.getContext('2d').drawImage(v, 0, 0, c.width, c.height);
          thumb = c.toDataURL('image/jpeg', 0.68);
          c.width = 1; c.height = 1;
        } catch (e) { thumb = null; }
        finish({ thumb: thumb, w: w, h: h, duration: (isFinite(dur) ? dur : null) });
      }
      var timer = setTimeout(function () {
        var w = v.videoWidth || 0, h = v.videoHeight || 0;
        var dur = v.duration;
        if (w && h && v.readyState >= 2) grab(w, h, dur);
        else finish({ thumb: null, w: w, h: h, duration: (isFinite(dur) ? dur : null) });
      }, 6000);

      v.onloadeddata = function () {
        var w = v.videoWidth, h = v.videoHeight, dur = v.duration;
        try {
          v.currentTime = Math.min(0.12, (isFinite(dur) ? dur / 2 : 0.12));
        } catch (e) { clearTimeout(timer); grab(w, h, dur); return; }
        v.onseeked = function () { clearTimeout(timer); grab(w, h, dur); };
        setTimeout(function () {
          if (done) return;
          clearTimeout(timer);
          grab(w, h, dur);
        }, 2500);
      };
      v.onerror = function () {
        clearTimeout(timer);
        finish({ thumb: null, w: v.videoWidth || 0, h: v.videoHeight || 0, duration: null });
      };
      v.src = url;
      v.load();
    });
  }

  /* ---------------- classification ---------------- */
  var SHOT_SIZES = [
    [1179, 2556], [1170, 2532], [1284, 2778], [1290, 2796], [1125, 2436],
    [1242, 2688], [828, 1792], [750, 1334], [1080, 1920], [1080, 2340],
    [1080, 2400], [1440, 2560], [1440, 3120], [2048, 2732], [1668, 2388],
    [1640, 2360], [1536, 2048], [1620, 2160]
  ];

  function detectScreenshot(item) {
    if (item.isVideo) return false;
    var name = item.name || '';
    if (/screenshot|screen ?shot|스크린샷|화면 ?캡처|화면캡처/i.test(name)) return true;
    var isPng = /png/i.test(item.mime || '') || /\.png$/i.test(name);
    if (!isPng || !item.w || !item.h) return false;
    var long = Math.max(item.w, item.h);
    var short = Math.min(item.w, item.h);
    for (var i = 0; i < SHOT_SIZES.length; i++) {
      if (Math.abs(SHOT_SIZES[i][0] - long) <= 2 && Math.abs(SHOT_SIZES[i][1] - short) <= 2) return true;
    }
    var ratio = long / short;
    return ratio >= 1.75 && ratio <= 2.4 && long >= 700;
  }

  function similarEnough(a, b) {
    if (!a.hash || !b.hash) return false;
    if (hamming(a.hash, b.hash) > SIM_HAMMING) return false;
    if (a.ahash && b.ahash && hamming(a.ahash, b.ahash) > 8) return false;
    return true;
  }

  function clusterSimilar(items) {
    // 연사·중복 후보: 해시가 있는 사진만, 스크린샷은 제외(연사가 아님)
    var pool = items.filter(function (it) { return it.hash && !it.isVideo && !it.shot; })
      .sort(function (a, b) { return a.date - b.date; });
    var groups = [];
    for (var i = 0; i < pool.length; i++) {
      var it = pool[i];
      var placed = false;
      for (var g = groups.length - 1; g >= 0 && g >= groups.length - 8; g--) {
        var grp = groups[g];
        var last = grp.items[grp.items.length - 1];
        if (Math.abs(it.date - last.date) > SIM_WINDOW_MS) continue;
        // 사진 비율이 비슷해야 같은 장면의 연사로 본다
        var arA = it.w && it.h ? it.w / it.h : 0;
        var arB = last.w && last.h ? last.w / last.h : 0;
        if (arA && arB && Math.abs(arA - arB) > Math.max(arA, arB) * 0.06) continue;
        var hit = false;
        for (var k = 0; k < grp.items.length; k++) {
          if (similarEnough(grp.items[k], it)) { hit = true; break; }
        }
        if (hit) {
          grp.items.push(it);
          it.burstGroup = grp.idx;
          placed = true;
          break;
        }
      }
      if (!placed) {
        var ng = { idx: groups.length, items: [it] };
        it.burstGroup = ng.idx;
        groups.push(ng);
      }
    }
    var multi = groups.filter(function (grp) { return grp.items.length >= 2; });
    multi.sort(function (a, b) { return b.items.length - a.items.length || b.items[0].date - a.items[0].date; });
    return multi;
  }

  function recompute() {
    var items = state.items;
    state.cats.shot = items.filter(function (it) { return it.shot; })
      .sort(function (a, b) { return b.date - a.date; });
    state.cats.video = items.filter(function (it) { return it.isVideo; })
      .sort(function (a, b) { return (b.size || 0) - (a.size || 0); });
    state.cats.burst = clusterSimilar(items);
    var map = {};
    items.forEach(function (it) {
      var key = monthKey(it.date);
      (map[key] = map[key] || []).push(it);
    });
    var keys = Object.keys(map).sort().reverse();
    state.cats.monthKeys = keys;
    state.cats.months = keys.map(function (k) {
      return { key: k, items: map[k].sort(function (a, b) { return b.date - a.date; }) };
    });
  }

  /* ---------------- home ---------------- */
  function renderHome() {
    var items = state.items;
    $('#stat-count').textContent = items.length + '장';
    $('#stat-size').textContent = fmtSize(allBytes(items));

    var shot = state.cats.shot.length;
    var vid = state.cats.video.length;
    var burst = state.cats.burst.length;
    $('#badge-shot').textContent = shot + '장 ›';
    $('#badge-video').textContent = vid + '개 ›';
    $('#badge-burst').textContent = burst + '묶음 ›';
    $('#badge-month').textContent = '전체 ›';

    var keys = state.cats.monthKeys;
    if (keys.length) {
      var first = keys[keys.length - 1].replace('-', '.');
      var last = keys[0].replace('-', '.');
      $('#month-range').textContent = (first === last ? last : first + ' ~ ' + last);
    } else {
      $('#month-range').textContent = '날짜별로 모아 보기';
    }

    var has = items.length > 0;
    $$('.cat').forEach(function (b) { b.disabled = !has; });
    $('#btn-start-all').hidden = !has;
  }

  /* ---------------- list view ---------------- */
  function tileEl(item, selected) {
    var b = document.createElement('button');
    b.type = 'button';
    b.className = 'tile' + (selected ? ' sel' : '');
    b.dataset.id = item.id;
    b.setAttribute('aria-pressed', selected ? 'true' : 'false');

    var ph = document.createElement('div');
    ph.className = 'ph';
    if (item.thumb) {
      var img = document.createElement('img');
      img.src = item.thumb;
      img.alt = '';
      img.loading = 'lazy';
      ph.appendChild(img);
    } else {
      ph.textContent = item.isVideo ? '🎬' : '🖼';
    }
    b.appendChild(ph);

    var chk = document.createElement('span');
    chk.className = 'tcheck';
    chk.textContent = selected ? '✓' : '';
    b.appendChild(chk);

    var meta = document.createElement('div');
    meta.className = 'meta';
    var nm = document.createElement('span');
    nm.className = 'tname';
    nm.textContent = item.name;
    var sz = document.createElement('span');
    sz.className = 'tsize';
    sz.textContent = fmtSize(item.size);
    meta.appendChild(nm);
    meta.appendChild(sz);
    b.appendChild(meta);
    return b;
  }

  function openList(cat) {
    if (!state.items.length) { toast('먼저 사진을 불러와 주세요'); return; }
    state.listCat = cat;
    state.listSel = {};
    var grid = $('#list-grid');
    grid.innerHTML = '';
    var title = '', sub = '', eyebrow = 'STEP 1 · 분류';

    if (cat === 'shot') {
      title = '스크린샷';
      eyebrow = 'STEP 1 · 스크린샷';
      sub = state.cats.shot.length + '장 · ' + fmtSize(allBytes(state.cats.shot)) + ' · 최신순';
      state.cats.shot.forEach(function (it) { grid.appendChild(tileEl(it, false)); });
    } else if (cat === 'video') {
      title = '용량 큰 동영상';
      eyebrow = 'STEP 1 · 동영상';
      sub = state.cats.video.length + '개 · ' + fmtSize(allBytes(state.cats.video)) + ' · 용량 큰 순서';
      state.cats.video.forEach(function (it) { grid.appendChild(tileEl(it, false)); });
    } else if (cat === 'burst') {
      title = '비슷한 연사 사진';
      eyebrow = 'STEP 1 · 연사';
      var groups = state.cats.burst;
      var n = 0;
      groups.forEach(function (g) { n += g.items.length; });
      sub = groups.length + '묶음 · ' + n + '장 · 묶음 제목을 누르면 한 번에 선택';
      groups.forEach(function (g, gi) {
        var head = document.createElement('div');
        head.className = 'group-label';
        head.dataset.group = String(gi);
        head.style.cursor = 'pointer';
        head.textContent = '묶음 ' + (gi + 1) + ' · ' + g.items.length + '장 · ' + fmtDate(g.items[0].date) + ' ' + fmtTime(g.items[0].date);
        grid.appendChild(head);
        g.items.forEach(function (it) { grid.appendChild(tileEl(it, false)); });
      });
    } else {
      title = '월별 전체 보기';
      eyebrow = 'STEP 1 · 월별';
      sub = state.cats.monthKeys.length + '개월 · ' + state.items.length + '장';
      state.cats.months.forEach(function (m) {
        var h = document.createElement('h3');
        h.className = 'month-h';
        var left = document.createElement('span');
        left.textContent = fmtMonth(m.items[0].date);
        var right = document.createElement('span');
        right.textContent = m.items.length + '장';
        h.appendChild(left);
        h.appendChild(right);
        grid.appendChild(h);
        m.items.forEach(function (it) { grid.appendChild(tileEl(it, false)); });
      });
    }
    $('#list-eyebrow').textContent = eyebrow;
    $('#list-title').textContent = title;
    $('#list-sub').textContent = sub;
    show('list');
  }

  function listItems() {
    var cat = state.listCat;
    if (cat === 'shot') return state.cats.shot.slice();
    if (cat === 'video') return state.cats.video.slice();
    if (cat === 'burst') {
      var out = [];
      state.cats.burst.forEach(function (g) { out = out.concat(g.items); });
      return out;
    }
    var all = [];
    state.cats.months.forEach(function (m) { all = all.concat(m.items); });
    return all;
  }

  function toggleTile(btn) {
    var id = btn.dataset.id;
    var item = state.items.filter(function (x) { return x.id === id; })[0];
    if (!item) return;
    if (state.listSel[id]) delete state.listSel[id];
    else state.listSel[id] = true;
    btn.classList.toggle('sel');
    btn.setAttribute('aria-pressed', state.listSel[id] ? 'true' : 'false');
    var chk = $('.tcheck', btn);
    if (chk) chk.textContent = state.listSel[id] ? '✓' : '';
  }

  function toggleGroup(head) {
    var gi = Number(head.dataset.group);
    var grp = state.cats.burst[gi];
    if (!grp) return;
    var allSel = grp.items.every(function (it) { return state.listSel[it.id]; });
    for (var i = 0; i < grp.items.length; i++) {
      var it = grp.items[i];
      if (allSel) delete state.listSel[it.id];
      else state.listSel[it.id] = true;
      var btn = $('#list-grid .tile[data-id="' + it.id + '"]');
      if (btn) {
        btn.classList.toggle('sel', !allSel);
        btn.setAttribute('aria-pressed', allSel ? 'false' : 'true');
        var c = $('.tcheck', btn);
        if (c) c.textContent = allSel ? '' : '✓';
      }
    }
  }

  /* ---------------- swipe ---------------- */
  function startSwipe(items, scope) {
    if (!items.length) { toast('이 목록에는 항목이 없어요'); return; }
    var start = 0;
    while (start < items.length && items[start].decision) start++;
    if (start >= items.length) start = 0;
    state.swipe = { queue: items.slice(), idx: start, hist: [], scope: scope, locked: false };
    renderSwipe();
    show('swipe');
  }

  function buildCard(item, behind) {
    var el = document.createElement('div');
    el.className = 'card';
    el.dataset.id = item.id;
    if (behind) {
      el.style.transform = 'scale(.94) translateY(12px)';
      el.style.opacity = '.5';
      el.style.pointerEvents = 'none';
    }

    var view = document.createElement('div');
    view.className = 'view';
    if (item.thumb) {
      var img = document.createElement('img');
      img.src = item.thumb;
      img.alt = item.name;
      img.draggable = false;
      view.appendChild(img);
    } else {
      var p = document.createElement('div');
      p.className = 'phbig';
      p.textContent = item.isVideo ? '🎬 동영상\n(미리보기를 만들 수 없어요)' : '🖼 미리보기를 만들 수 없어요';
      view.appendChild(p);
    }
    el.appendChild(view);

    var top = document.createElement('div');
    top.className = 'top';
    var pillLeft = document.createElement('span');
    pillLeft.className = 'pill';
    pillLeft.textContent = fmtDate(item.date) + ' · ' + fmtSize(item.size);
    top.appendChild(pillLeft);

    var pillRight = document.createElement('span');
    pillRight.className = 'pill';
    if (item.decision === 'delete') { pillRight.classList.add('pill-del'); pillRight.textContent = '지울 후보'; }
    else if (item.decision === 'keep') { pillRight.classList.add('pill-keep'); pillRight.textContent = '남기기'; }
    else if (item.decision === 'star') { pillRight.classList.add('pill-keep'); pillRight.textContent = '★ 보관'; }
    else { pillRight.textContent = item.isVideo ? '동영상' : '사진'; }
    top.appendChild(pillRight);
    el.appendChild(top);

    var foot = document.createElement('div');
    foot.className = 'foot';
    var left = document.createElement('div');
    left.style.minWidth = '0';
    var nm = document.createElement('div');
    nm.className = 'name';
    nm.textContent = item.name;
    var dim = document.createElement('div');
    dim.className = 'dim';
    var bits = [];
    bits.push(item.isVideo ? '동영상' + (item.duration ? ' ' + fmtDuration(item.duration) : '') : fmtRes(item.w, item.h));
    bits.push(fmtTime(item.date));
    if (item.shot) bits.push('스크린샷');
    dim.textContent = bits.join(' · ');
    left.appendChild(nm);
    left.appendChild(dim);
    foot.appendChild(left);
    el.appendChild(foot);

    if (!behind) {
      var ovd = document.createElement('div');
      ovd.className = 'ov ov-del';
      ovd.textContent = '지울 후보';
      var ovk = document.createElement('div');
      ovk.className = 'ov ov-keep';
      ovk.textContent = '남기기';
      el.appendChild(ovd);
      el.appendChild(ovk);
    }
    return el;
  }

  function doneCard() {
    var d = document.createElement('div');
    d.className = 'done-card';
    var b = document.createElement('b');
    b.textContent = '이 목록 정리 끝!';
    var s = document.createElement('span');
    var del = byDecision('delete').length;
    s.textContent = '지울 후보 ' + del + '장 · 남기기 ' + byDecision('keep').length + '장 · 보관 ' + byDecision('star').length + '장\n아래 “결과 보기”를 눌러 목록을 확인하세요';
    d.appendChild(b);
    d.appendChild(s);
    return d;
  }

  function renderSwipe() {
    var sw = state.swipe;
    var total = sw.queue.length;
    var deck = $('#deck');
    deck.innerHTML = '';
    var shown = Math.min(sw.idx + (sw.idx < total ? 1 : 0), total);
    $('#swipe-count').textContent = (total ? shown : 0) + ' / ' + total;
    $('#swipe-progress').style.width = (total ? (Math.min(sw.idx, total) / total * 100) : 0) + '%';
    $('#swipe-scope').textContent = sw.scope;
    $('#btn-undo').disabled = sw.hist.length === 0;
    var noMore = sw.idx >= total;
    ['#btn-del', '#btn-keep', '#btn-star'].forEach(function (sel) {
      var b = $(sel); if (b) b.disabled = noMore;
    });
    if (noMore) {
      deck.appendChild(doneCard());
      return;
    }
    if (sw.queue[sw.idx + 1]) deck.appendChild(buildCard(sw.queue[sw.idx + 1], true));
    var card = buildCard(sw.queue[sw.idx], false);
    deck.appendChild(card);
    attachDrag(card);
  }

  function decide(kind) {
    var sw = state.swipe;
    var item = sw.queue[sw.idx];
    if (!item) return;
    sw.hist.push({ item: item, prev: item.decision, index: sw.idx });
    item.decision = kind;
    sw.idx++;
    renderSwipe();
  }

  function undo() {
    var sw = state.swipe;
    var h = sw.hist.pop();
    if (!h) { toast('되돌릴 항목이 없어요'); return; }
    h.item.decision = h.prev;
    sw.idx = h.index;
    renderSwipe();
    toast('되돌렸어요 · ' + h.item.name, 1400);
  }

  function attachDrag(card) {
    var startX = 0, startY = 0, dx = 0, active = false, pid = null;
    var ovd = $('.ov-del', card), ovk = $('.ov-keep', card);

    card.addEventListener('pointerdown', function (e) {
      if (state.swipe.locked || (e.pointerType === 'mouse' && e.button !== 0)) return;
      active = true; pid = e.pointerId;
      startX = e.clientX; startY = e.clientY; dx = 0;
      card.classList.remove('settle');
      card.classList.add('dragging');
      try { card.setPointerCapture(pid); } catch (err) {}
    });

    card.addEventListener('pointermove', function (e) {
      if (!active || e.pointerId !== pid) return;
      dx = e.clientX - startX;
      var dy = e.clientY - startY;
      card.style.transform = 'translate(' + dx + 'px,' + (dy * 0.18) + 'px) rotate(' + (dx / 24) + 'deg)';
      var t = Math.min(1, Math.abs(dx) / 110);
      if (ovd) ovd.style.opacity = dx < 0 ? String(t) : '0';
      if (ovk) ovk.style.opacity = dx > 0 ? String(t) : '0';
    });

    function end() {
      if (!active) return;
      active = false;
      card.classList.remove('dragging');
      if (dx <= -80) fly(card, -1);
      else if (dx >= 80) fly(card, 1);
      else {
        card.classList.add('settle');
        card.style.transform = 'translate(0,0) rotate(0deg)';
        if (ovd) ovd.style.opacity = '0';
        if (ovk) ovk.style.opacity = '0';
      }
      dx = 0;
    }
    card.addEventListener('pointerup', end);
    card.addEventListener('pointercancel', end);
    card.addEventListener('lostpointercapture', end);
  }

  function fly(card, dir) {
    if (state.swipe.locked) return;
    state.swipe.locked = true;
    card.classList.add('settle');
    card.style.transform = 'translate(' + (dir * 130) + '%,' + (dir * 18) + 'px) rotate(' + (dir * 16) + 'deg)';
    card.style.opacity = '0';
    setTimeout(function () {
      state.swipe.locked = false;
      decide(dir < 0 ? 'delete' : 'keep');
    }, 190);
  }

  var reduceMotion = false;
  try {
    reduceMotion = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  } catch (e) {}

  /* ---------------- result ---------------- */
  function renderResult() {
    var del = byDecision('delete');
    var keep = byDecision('keep');
    var star = byDecision('star');
    var bytes = allBytes(del);
    $('#res-sum').textContent = del.length + '장 · ' + fmtSize(bytes) + ' 절약';
    $('#res-sub').textContent = '남기기 ' + keep.length + '장 · 보관 ' + star.length + '장 · 전체 ' + state.items.length + '장';

    var grid = $('#res-grid');
    grid.innerHTML = '';
    if (!del.length) {
      var empty = document.createElement('p');
      empty.className = 'hint-line';
      empty.style.gridColumn = '1/-1';
      empty.textContent = '지울 후보가 없어요. 스와이프에서 왼쪽으로 넘긴 항목이 여기에 모여요.';
      grid.appendChild(empty);
      return;
    }
    del.slice().sort(function (a, b) { return (b.size || 0) - (a.size || 0); }).forEach(function (it) {
      var t = tileEl(it, true);
      t.dataset.restore = '1';
      grid.appendChild(t);
    });
  }

  function buildListText(del) {
    var bytes = allBytes(del);
    var lines = [];
    lines.push('내 사진첩 정리함 · 지울 후보 ' + del.length + '장 (' + fmtSize(bytes) + ')');
    lines.push('');
    del.forEach(function (it, i) {
      lines.push(pad2(i + 1) + '. ' + it.name + ' · ' + fmtDate(it.date) + ' · ' + fmtSize(it.size));
    });
    lines.push('');
    lines.push('※ 사진 앱에서 위 항목을 지우면 ' + fmtSize(bytes) + '가 비워져요.');
    lines.push('※ 지운 사진은 사진 앱 > 앨범 > "최근 삭제된 항목"에서 30일 안에 되살릴 수 있어요.');
    return lines.join('\n');
  }

  function baseName(name) {
    return (name || '').replace(/\.[A-Za-z0-9]{1,5}$/, '');
  }

  function copyText(text) {
    return new Promise(function (resolve) {
      var fallback = function () { resolve(fallbackCopy(text)); };
      if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(text).then(function () { resolve(true); }, fallback);
      } else fallback();
    });
  }

  function fallbackCopy(text) {
    try {
      var ta = document.createElement('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.style.position = 'fixed';
      ta.style.top = '-1000px';
      ta.style.opacity = '0';
      document.body.appendChild(ta);
      ta.select();
      ta.setSelectionRange(0, text.length);
      var ok = document.execCommand('copy');
      document.body.removeChild(ta);
      return ok;
    } catch (e) { return false; }
  }

  /* ---------------- ZIP (store, 순수 JS) ---------------- */
  var CRC_TABLE = (function () {
    var t = new Uint32Array(256);
    for (var n = 0; n < 256; n++) {
      var c = n;
      for (var k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
      t[n] = c >>> 0;
    }
    return t;
  })();

  function crc32(u8) {
    var c = 0xFFFFFFFF;
    for (var i = 0; i < u8.length; i++) c = CRC_TABLE[(c ^ u8[i]) & 0xFF] ^ (c >>> 8);
    return (c ^ 0xFFFFFFFF) >>> 0;
  }

  function dosDateTime(ms) {
    var d = new Date(ms);
    if (isNaN(d.getTime())) d = new Date();
    var y = d.getFullYear();
    if (y < 1980) y = 1980;
    var date = ((y - 1980) << 9) | ((d.getMonth() + 1) << 5) | d.getDate();
    var time = (d.getHours() << 11) | (d.getMinutes() << 5) | Math.floor(d.getSeconds() / 2);
    return { date: date & 0xFFFF, time: time & 0xFFFF };
  }

  function uniqueName(used, name) {
    if (!used[name]) { used[name] = 1; return name; }
    used[name]++;
    var dot = name.lastIndexOf('.');
    var base = dot > 0 ? name.slice(0, dot) : name;
    var tail = dot > 0 ? name.slice(dot) : '';
    return base + ' (' + used[name] + ')' + tail;
  }

  function buildZip(entries, onProgress) {
    var enc = new TextEncoder();
    var parts = [];
    var central = [];
    var offset = 0;
    var used = {};
    var i = 0;

    function step() {
      if (i >= entries.length) return null;
      var e = entries[i];
      var name = uniqueName(used, e.name || ('photo_' + (i + 1)));
      return e.blob.arrayBuffer().then(function (buf) {
        var data = new Uint8Array(buf);
        var crc = crc32(data);
        var nameBytes = enc.encode(name);
        var dt = dosDateTime(e.date);

        var lh = new Uint8Array(30 + nameBytes.length);
        var dv = new DataView(lh.buffer);
        dv.setUint32(0, 0x04034b50, true);
        dv.setUint16(4, 20, true);
        dv.setUint16(6, 0x0800, true);   // UTF-8 파일명
        dv.setUint16(8, 0, true);        // stored
        dv.setUint16(10, dt.time, true);
        dv.setUint16(12, dt.date, true);
        dv.setUint32(14, crc, true);
        dv.setUint32(18, data.length, true);
        dv.setUint32(22, data.length, true);
        dv.setUint16(26, nameBytes.length, true);
        dv.setUint16(28, 0, true);
        lh.set(nameBytes, 30);
        parts.push(lh, data);

        var ch = new Uint8Array(46 + nameBytes.length);
        var cdv = new DataView(ch.buffer);
        cdv.setUint32(0, 0x02014b50, true);
        cdv.setUint16(4, 20, true);
        cdv.setUint16(6, 20, true);
        cdv.setUint16(8, 0x0800, true);
        cdv.setUint16(10, 0, true);
        cdv.setUint16(12, dt.time, true);
        cdv.setUint16(14, dt.date, true);
        cdv.setUint32(16, crc, true);
        cdv.setUint32(20, data.length, true);
        cdv.setUint32(24, data.length, true);
        cdv.setUint16(28, nameBytes.length, true);
        cdv.setUint16(30, 0, true);
        cdv.setUint16(32, 0, true);
        cdv.setUint16(34, 0, true);
        cdv.setUint16(36, 0, true);
        cdv.setUint32(38, 0, true);
        cdv.setUint32(42, offset, true);
        ch.set(nameBytes, 46);
        central.push(ch);

        offset += lh.length + data.length;
        i++;
        if (onProgress) onProgress(i, entries.length);
        if (i < entries.length) return step();
        return null;
      });
    }

    return step().then(function () {
      var cdStart = offset;
      var cdSize = 0;
      for (var c = 0; c < central.length; c++) { parts.push(central[c]); cdSize += central[c].length; }
      var eocd = new Uint8Array(22);
      var edv = new DataView(eocd.buffer);
      edv.setUint32(0, 0x06054b50, true);
      edv.setUint16(4, 0, true);
      edv.setUint16(6, 0, true);
      edv.setUint16(8, entries.length, true);
      edv.setUint16(10, entries.length, true);
      edv.setUint32(12, cdSize, true);
      edv.setUint32(16, cdStart, true);
      edv.setUint16(20, 0, true);
      parts.push(eocd);
      return { blob: new Blob(parts, { type: 'application/zip' }), count: entries.length, size: offset };
    });
  }

  function saveBlob(blob, filename) {
    var url = URL.createObjectURL(blob);
    var a = document.createElement('a');
    a.href = url;
    a.download = filename;
    a.rel = 'noopener';
    document.body.appendChild(a);
    a.click();
    setTimeout(function () {
      try { URL.revokeObjectURL(url); } catch (e) {}
      if (a.parentNode) a.parentNode.removeChild(a);
    }, 20000);
  }

  /* ---------------- file loading ---------------- */
  function setScan(on, total) {
    $('#scan-box').hidden = !on;
    if (on) {
      $('#scan-label').textContent = '사진 분석 중…';
      $('#scan-num').textContent = '0 / ' + total;
      $('#scan-bar').style.width = '0%';
    }
  }

  function handleFiles(fileList) {
    if (state.busy) { toast('아직 분석 중이에요'); return; }
    var files = Array.prototype.slice.call(fileList || []);
    if (!files.length) return;

    if (state.items.length + files.length > MAX_ITEMS) {
      toast('한 번에 ' + MAX_ITEMS + '장까지 정리할 수 있어요', 3000);
      files = files.slice(0, Math.max(0, MAX_ITEMS - state.items.length));
      if (!files.length) return;
    }

    var existing = {};
    state.items.forEach(function (it) {
      existing[it.name + '|' + it.size + '|' + it.date] = true;
    });

    state.busy = true;
    setScan(true, files.length);
    $('#btn-pick').disabled = true;

    var added = 0, skipped = 0, done = 0;

    function progress() {
      done++;
      $('#scan-num').textContent = done + ' / ' + files.length;
      $('#scan-bar').style.width = (done / files.length * 100) + '%';
    }

    function chain(idx) {
      if (idx >= files.length) {
        state.busy = false;
        setScan(false);
        $('#btn-pick').disabled = false;
        recompute();
        renderHome();
        if (added) {
          toast(added + '장 불러왔어요' + (skipped ? ' (중복 ' + skipped + '장 제외)' : ''), 2200);
          try { window.scrollTo({ top: 9999, behavior: 'smooth' }); } catch (e) {}
        } else {
          toast(skipped ? '이미 불러온 사진이에요' : '사진을 읽지 못했어요', 2600);
        }
        return;
      }
      var f = files[idx];
      var key = (f.name || '') + '|' + (f.size || 0) + '|' + (f.lastModified || 0);
      if (existing[key]) {
        skipped++;
        progress();
        setTimeout(function () { chain(idx + 1); }, 0);
        return;
      }
      existing[key] = true;

      var isVideo = /^video\//i.test(f.type || '') || /\.(mp4|mov|m4v|3gp|avi|webm|mkv)$/i.test(f.name || '');
      var item = {
        id: 'i' + (state.nextId++),
        file: f,
        name: f.name || ('사진 ' + (state.items.length + idx + 1)),
        size: f.size || 0,
        mime: f.type || '',
        isVideo: isVideo,
        date: f.lastModified || Date.now(),
        dateSrc: 'file',
        thumb: null, w: 0, h: 0, hash: null, ahash: null, duration: null,
        decision: null, burstGroup: -1, shot: false
      };

      var work = isVideo ? makeVideoThumb(f) : makeImageThumb(f);
      var exif = isVideo ? Promise.resolve(null) : readExifDate(f);

      Promise.all([work, exif]).then(function (res) {
        var info = res[0], exifDate = res[1];
        item.thumb = info.thumb || null;
        item.w = info.w || 0;
        item.h = info.h || 0;
        item.hash = info.hash || null;
        item.ahash = info.ahash || null;
        item.duration = info.duration || null;
        if (exifDate && Math.abs(exifDate - Date.now()) < 1000 * 60 * 60 * 24 * 4000) {
          item.date = exifDate;
          item.dateSrc = 'exif';
        }
        item.shot = detectScreenshot(item);
        state.items.push(item);
        added++;
        progress();
        setTimeout(function () { chain(idx + 1); }, 0);
      });
    }

    chain(0);
  }

  /* ---------------- modal helpers ---------------- */
  function openModal(id) { $('#' + id).hidden = false; }
  function closeModal(id) { $('#' + id).hidden = true; }

  /* ---------------- wiring ---------------- */
  function wire() {
    $('#btn-pick').addEventListener('click', function () { $('#file-input').click(); });
    $('#file-input').addEventListener('change', function (e) {
      handleFiles(e.target.files);
      e.target.value = '';
    });

    $$('.cat').forEach(function (b) {
      b.addEventListener('click', function () { openList(b.dataset.cat); });
    });

    $$('[data-go]').forEach(function (b) {
      b.addEventListener('click', function () {
        var target = b.dataset.go;
        if (target === 'home') { renderHome(); show('home'); }
        else show(target);
      });
    });

    $('#btn-start-all').addEventListener('click', function () {
      var all = state.items.slice().sort(function (a, b) { return b.date - a.date; });
      startSwipe(all, '전체 정리');
    });

    $('#list-grid').addEventListener('click', function (e) {
      var head = e.target.closest('[data-group]');
      if (head) { toggleGroup(head); return; }
      var tile = e.target.closest('.tile');
      if (!tile) return;
      toggleTile(tile);
    });

    // 결과 화면: 지울 후보를 누르면 목록에서 뺀다(되살리기)
    $('#res-grid').addEventListener('click', function (e) {
      var tile = e.target.closest('.tile');
      if (!tile) return;
      var it = state.items.filter(function (x) { return x.id === tile.dataset.id; })[0];
      if (!it) return;
      it.decision = null;
      renderResult();
      toast('목록에서 뺐어요 · ' + it.name, 1500);
    });

    $('#btn-list-swipe').addEventListener('click', function () {
      var label = $('#list-title').textContent + ' 정리';
      startSwipe(listItems(), label);
    });

    $('#btn-list-mark').addEventListener('click', function () {
      var ids = Object.keys(state.listSel);
      if (!ids.length) { toast('먼저 아래에서 사진을 골라 주세요'); return; }
      var n = 0;
      ids.forEach(function (id) {
        var it = state.items.filter(function (x) { return x.id === id; })[0];
        if (it) { it.decision = 'delete'; n++; }
      });
      state.listSel = {};
      $$('#list-grid .tile').forEach(function (b) {
        b.classList.remove('sel');
        b.setAttribute('aria-pressed', 'false');
        var c = $('.tcheck', b); if (c) c.textContent = '';
      });
      toast(n + '장을 지울 후보로 담았어요', 2000);
    });

    $('#btn-undo').addEventListener('click', undo);
    $('#btn-del').addEventListener('click', function () {
      var card = $('#deck .card:not([style*="scale"])');
      var front = $$('#deck .card').filter(function (c) { return c.style.pointerEvents !== 'none'; })[0];
      if (front) fly(front, -1); else decide('delete');
    });
    $('#btn-keep').addEventListener('click', function () {
      var front = $$('#deck .card').filter(function (c) { return c.style.pointerEvents !== 'none'; })[0];
      if (front) fly(front, 1); else decide('keep');
    });
    $('#btn-star').addEventListener('click', function () {
      var sw = state.swipe;
      var item = sw.queue[sw.idx];
      if (!item) return;
      sw.hist.push({ item: item, prev: item.decision, index: sw.idx });
      item.decision = 'star';
      sw.idx++;
      renderSwipe();
    });

    $('#btn-to-result').addEventListener('click', function () {
      renderResult();
      show('result');
    });

    $('#btn-copy').addEventListener('click', function () {
      var del = byDecision('delete');
      if (!del.length) { toast('지울 후보가 없어요'); return; }
      copyText(buildListText(del)).then(function (ok) {
        toast(ok ? del.length + '장 목록을 복사했어요' : '복사가 막혔어요. 길게 눌러 복사해 주세요', 2400);
      });
    });

    $('#btn-shortcut').addEventListener('click', function () {
      var del = byDecision('delete');
      if (!del.length) { toast('지울 후보가 없어요'); return; }
      var names = del.map(function (it) { return baseName(it.name); }).join('\n');
      copyText(names).then(function (ok) {
        var note = $('#modal-shortcut .note');
        if (note) {
          note.innerHTML = '';
          note.appendChild(document.createTextNode('지금 지울 파일명 ' + del.length + '개를 클립보드에 '));
          var b = document.createElement('b');
          b.textContent = ok ? '복사했어요' : '복사하려 했지만 막혔어요';
          note.appendChild(b);
          note.appendChild(document.createTextNode('. 단축어를 만든 뒤 아래 버튼을 누르면 바로 실행됩니다.'));
        }
        openModal('modal-shortcut');
      });
    });

    $('#shortcut-close').addEventListener('click', function () { closeModal('modal-shortcut'); });
    $('#btn-run-shortcut').addEventListener('click', function () {
      closeModal('modal-shortcut');
      var url = 'shortcuts://run-shortcut?name=' + encodeURIComponent('사진정리삭제');
      try { window.location.href = url; } catch (e) {}
      toast('단축어 앱으로 이동 중…', 2200);
    });

    $('#btn-zip').addEventListener('click', function () {
      var keep = byDecision('keep').concat(byDecision('star'));
      var photos = keep.filter(function (it) { return !it.isVideo; });
      var videos = keep.filter(function (it) { return it.isVideo; });
      if (!keep.length) { toast('남기기·보관으로 고른 항목이 없어요'); return; }
      $('#zip-note').textContent = '남길 사진 ' + photos.length + '장' + (videos.length ? ' + 동영상 ' + videos.length + '개' : '') + ' (' +
        fmtSize(allBytes(keep)) + ')을 ZIP으로 만들어 아이폰 "파일" 앱에 저장해요.';
      $('#btn-zip-all').hidden = videos.length === 0;
      openModal('modal-zip');
    });

    $('#zip-close').addEventListener('click', function () { closeModal('modal-zip'); });

    function runZip(includeVideo) {
      closeModal('modal-zip');
      var keep = byDecision('keep').concat(byDecision('star'));
      var entries = keep.filter(function (it) { return includeVideo || !it.isVideo; })
        .sort(function (a, b) { return a.date - b.date; })
        .map(function (it) { return { name: it.name, date: it.date, blob: it.file }; });
      if (!entries.length) { toast('묶을 사진이 없어요'); return; }
      var totalBytes = 0;
      entries.forEach(function (e) { totalBytes += e.blob.size || 0; });
      if (totalBytes > 1500 * MB) {
        toast('1.5GB가 넘어 중간에 끊길 수 있어요. 조금씩 나눠 묶는 게 안전해요', 3600);
      }
      toast('ZIP 만드는 중… 0 / ' + entries.length, 0);
      var today = new Date();
      var fname = '내사진첩_남길사진_' + today.getFullYear() + pad2(today.getMonth() + 1) + pad2(today.getDate()) + '.zip';
      buildZip(entries, function (n, t) { toast('ZIP 만드는 중… ' + n + ' / ' + t, 0); })
        .then(function (res) {
          saveBlob(res.blob, fname);
          hideToast();
          toast(res.count + '개 파일 · ' + fmtSize(res.blob.size) + ' ZIP을 저장했어요', 3200);
        })
        .catch(function () {
          hideToast();
          toast('ZIP을 만들지 못했어요. 동영상을 빼고 다시 해보세요', 3000);
        });
    }
    $('#btn-zip-photos').addEventListener('click', function () { runZip(false); });
    $('#btn-zip-all').addEventListener('click', function () { runZip(true); });

    $('#btn-restart').addEventListener('click', function () {
      renderHome();
      show('home');
      setTimeout(function () { $('#file-input').click(); }, 120);
    });

    document.addEventListener('keydown', function (e) {
      if (!$('#scr-swipe').classList.contains('on')) return;
      if (e.key === 'ArrowLeft') { e.preventDefault(); $('#btn-del').click(); }
      else if (e.key === 'ArrowRight') { e.preventDefault(); $('#btn-keep').click(); }
      else if (e.key === 'ArrowUp') { e.preventDefault(); $('#btn-star').click(); }
      else if (e.key === 'z' || e.key === 'Z') { e.preventDefault(); undo(); }
    });

    $$('.modal').forEach(function (m) {
      m.addEventListener('click', function (e) { if (e.target === m) m.hidden = true; });
    });
  }

  function init() {
    wire();
    renderHome();
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();

  /* 테스트용 최소 공개 훅 (읽기 전용 용도) */
  window.__photoCleaner = {
    state: state,
    fmtSize: fmtSize,
    buildListText: buildListText,
    buildZip: buildZip,
    crc32: crc32,
    hamming: hamming,
    similarEnough: similarEnough,
    clusterSimilar: clusterSimilar,
    detectScreenshot: detectScreenshot,
    recompute: recompute,
    startSwipe: startSwipe,
    decide: decide,
    undo: undo,
    renderResult: renderResult,
    handleFiles: handleFiles
  };
})();
