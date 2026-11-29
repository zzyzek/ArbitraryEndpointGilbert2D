// SPDX-License-Identifier: CC0-1.0
// Dedicated to the public domain under CC0 1.0 Universal.
//
// Interactive browser demo for v5_stable st-Gilbert (ref/js/stgfull.js),
// modeled after the jakubcerveny/gilbert web demo.
//

(function () {
  'use strict';

  const MAX_DIM        = 256;
  const EXACT_D2_LIMIT = 2500;
  const TABLES_URLS    = ['../ref/data/tables.json', './tables.json'];
  var LINEWIDTH_FACTOR = 0.25;

  const el = {
    w:          document.getElementById('inp-w'),
    h:          document.getElementById('inp-h'),
    sx:         document.getElementById('inp-sx'),
    sy:         document.getElementById('inp-sy'),
    tx:         document.getElementById('inp-tx'),
    ty:         document.getElementById('inp-ty'),
    btnRandom:  document.getElementById('btn-random'),
    btnRandEnd: document.getElementById('btn-rand-ends'),
    btnSwap:    document.getElementById('btn-swap'),
    selColor:   document.getElementById('sel-color'),
    btnModeS:   document.getElementById('btn-mode-s'),
    btnModeT:   document.getElementById('btn-mode-t'),
    chkGrid:    document.getElementById('chk-grid'),
    chkEnds:    document.getElementById('chk-ends'),
    btnSvg:     document.getElementById('btn-svg'),
    banner:     document.getElementById('banner'),
    bannerText: document.getElementById('banner-text'),
    bannerActs: document.getElementById('banner-actions'),
    stage:      document.getElementById('stage'),
    canvas:     document.getElementById('canvas'),
    stats:      document.getElementById('stats'),
    hoverInfo:  document.getElementById('hover-info'),
    fileTables: document.getElementById('file-tables'),
  };

  const state = {
    w:          32,
    h:          32,
    s:          [0, 0],
    t:          [31, 0],
    colorMode:  'rainbow',
    clickMode:  's',
    showGrid:   true,
    showEnds:   true,
    path:       [],
    indexMap:   null,
    computeMs:  0,
    metrics:    null,
    layout:     null,
    ready:      false,
  };

  // Clamp an integer to [lo, hi], returning fallback when NaN.
  //
  function clampInt(val, lo, hi, fallback) {
    const n = parseInt(val, 10);
    if (Number.isNaN(n)) { return fallback; }
    if (n < lo)          { return lo; }
    if (n > hi)          { return hi; }
    return n;
  }

  // Uniform random integer in [lo, hi] inclusive.
  //
  function randInt(lo, hi) {
    return lo + Math.floor(Math.random() * ((hi - lo) + 1));
  }

  // Chessboard parity of a cell.
  //
  function parity(p) {
    return (p[0] + p[1]) % 2;
  }

  // Return a human-readable explanation when (w, h, s, t) is not acceptable.
  //
  function describeInfeasible(w, h, s, t) {
    if ( (s[0] === t[0]) && (s[1] === t[1]) ) {
      return 'Start s and end t must be distinct cells.';
    }
    const oddArea = (((w % 2) === 1) && ((h % 2) === 1));
    if (oddArea) {
      if ( (parity(s) !== 0) || (parity(t) !== 0) ) {
        return 'No Hamiltonian path: odd grid (' + w + '\u00d7' + h + ') requires both s and t to have even x+y parity.';
      }
    }
    else {
      if (parity(s) === parity(t)) {
        return 'No Hamiltonian path: even grid (' + w + '\u00d7' + h + ') requires s and t to have opposite x+y parity.';
      }
    }
    return 'No Hamiltonian path: (' + w + '\u00d7' + h + ') with these endpoints is an IPS-forbidden thin-strip configuration.';
  }

  // Find the nearest cell to t that forms an IPS-acceptable pair with s.
  //
  function findNearestValidT(w, h, s, t) {
    let best  = null;
    let bestD = Infinity;

    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        if ( (x === s[0]) && (y === s[1]) ) { continue; }
        if (!window.StGilbert.ipsAcceptable(w, h, s, [x, y])) { continue; }
        const dx = x - t[0];
        const dy = y - t[1];
        const d  = (dx * dx) + (dy * dy);
        if (d < bestD) {
          bestD = d;
          best  = [x, y];
        }
      }
    }
    return best;
  }

  // Pick a random IPS-acceptable pair (s, t) on an existing w x h grid.
  //
  function randomEndpoints(w, h) {
    const maxTries = 256;

    for (let k = 0; k < maxTries; k++) {
      const s = [randInt(0, w - 1), randInt(0, h - 1)];
      const t = [randInt(0, w - 1), randInt(0, h - 1)];
      if ( (s[0] === t[0]) && (s[1] === t[1]) ) { continue; }
      if (window.StGilbert.ipsAcceptable(w, h, s, t)) { return [s, t]; }
    }

    // Fallback scan for tiny degenerate grids (e.g. 1 x n).
    //
    const valid = [];
    for (let sy = 0; sy < h; sy++) {
      for (let sx = 0; sx < w; sx++) {
        for (let ty = 0; ty < h; ty++) {
          for (let tx = 0; tx < w; tx++) {
            if ( (sx === tx) && (sy === ty) ) { continue; }
            if (window.StGilbert.ipsAcceptable(w, h, [sx, sy], [tx, ty])) {
              valid.push([[sx, sy], [tx, ty]]);
            }
          }
        }
      }
    }
    if (valid.length === 0) { return null; }
    return valid[randInt(0, valid.length - 1)];
  }

  // Pick a random (w, h, s, t) within a reasonable web display range.
  // Mixes squares, moderate rectangles, and longer rectangles.
  //
  function randomDraw() {
    const r = Math.random();
    let w   = 16;
    let h   = 16;

    if (r < 0.30) {
      w = randInt(6, 48);
      h = w;
    }
    else if (r < 0.75) {
      w = randInt(6, 60);
      h = randInt(6, 60);
    }
    else {
      const shortSide = randInt(4, 22);
      const maxLong   = Math.min(72, shortSide * 5);
      const minLong   = Math.min(maxLong, Math.max(shortSide * 2, 12));
      const longSide  = randInt(minLong, maxLong);
      if (Math.random() < 0.5) {
        w = longSide;
        h = shortSide;
      }
      else {
        w = shortSide;
        h = longSide;
      }
    }

    const pair = randomEndpoints(w, h);
    if (pair === null) { return { w: 16, h: 16, s: [0, 0], t: [15, 0] }; }
    return { w, h, s: pair[0], t: pair[1] };
  }

  // Compute straight runs, turn ratio, and (for small/medium grids) exact D2.
  //
  function computeMetrics(P) {
    const n = P.length;
    if (n < 2) {
      return { cells: n, maxRun: n, avgRun: n, turnPct: 0, d2: null, runLenOfSeg: [] };
    }

    const segDirs    = new Int8Array(n - 1);
    const runLenSeg  = new Int32Array(n - 1);
    let turns        = 0;
    let maxRun       = 1;
    let runCount     = 0;
    let runStart     = 0;

    for (let i = 0; i < (n - 1); i++) {
      const dx = P[i + 1][0] - P[i][0];
      const dy = P[i + 1][1] - P[i][1];
      let d    = 0;
      if      (dx ===  1) { d = 0; }
      else if (dx === -1) { d = 1; }
      else if (dy ===  1) { d = 2; }
      else                { d = 3; }
      segDirs[i] = d;
    }

    for (let i = 0; i < (n - 1); i++) {
      const isEnd = ( (i === (n - 2)) || (segDirs[i + 1] !== segDirs[i]) );
      if (isEnd) {
        const segLen   = (i - runStart) + 1;
        const cellRun  = segLen + 1;
        if (cellRun > maxRun) { maxRun = cellRun; }
        for (let j = runStart; j <= i; j++) { runLenSeg[j] = cellRun; }
        runCount += 1;
        if (i < (n - 2)) { turns += 1; }
        runStart = i + 1;
      }
    }

    const avgRun  = ( (n - 1) / runCount ) + 1;
    const turnPct = ( (n > 2) ? ((100 * turns) / (n - 2)) : 0 );

    let d2 = null;
    if (n <= EXACT_D2_LIMIT) {
      let best = 0;
      const xs = new Int32Array(n);
      const ys = new Int32Array(n);
      for (let i = 0; i < n; i++) {
        xs[i] = P[i][0];
        ys[i] = P[i][1];
      }
      for (let i = 0; i < n; i++) {
        const xi = xs[i];
        const yi = ys[i];
        for (let j = i + 1; j < n; j++) {
          const dx = xs[j] - xi;
          const dy = ys[j] - yi;
          const v  = ((dx * dx) + (dy * dy)) / ((j - i) + 1);
          if (v > best) { best = v; }
        }
      }
      d2 = best;
    }

    return {
      cells:       n,
      maxRun:      maxRun,
      avgRun:      avgRun,
      turnPct:     turnPct,
      d2:          d2,
      runLenOfSeg: runLenSeg,
    };
  }

  // Return CSS color string for segment i out of total segments.
  //
  function segmentColor(i, total, runLenOfSeg, mode) {
    if (mode === 'mono') { return '#1e3a5f'; }
    if (mode === 'runs') {
      const r = runLenOfSeg[i];
      if (r <= 4) { return '#2563eb'; }
      if (r <= 6) { return '#d97706'; }
      return '#dc2626';
    }
    const frac = ( (total > 1) ? (i / (total - 1)) : 0 );
    const hue  = Math.round(frac * 315);
    return 'hsl(' + hue + ', 85%, 44%)';
  }

  // Sync HTML inputs with current state and update min/max bounds.
  //
  function syncInputsFromState() {
    el.w.value  = String(state.w);
    el.h.value  = String(state.h);
    el.sx.max   = String(state.w - 1);
    el.sy.max   = String(state.h - 1);
    el.tx.max   = String(state.w - 1);
    el.ty.max   = String(state.h - 1);
    el.sx.value = String(state.s[0]);
    el.sy.value = String(state.s[1]);
    el.tx.value = String(state.t[0]);
    el.ty.value = String(state.t[1]);
  }

  // Read inputs into state, clamping endpoints inside [0, w-1] x [0, h-1].
  //
  function readInputsIntoState() {
    state.w    = clampInt(el.w.value, 1, MAX_DIM, state.w);
    state.h    = clampInt(el.h.value, 1, MAX_DIM, state.h);
    state.s[0] = clampInt(el.sx.value, 0, state.w - 1, 0);
    state.s[1] = clampInt(el.sy.value, 0, state.h - 1, 0);
    state.t[0] = clampInt(el.tx.value, 0, state.w - 1, state.w - 1);
    state.t[1] = clampInt(el.ty.value, 0, state.h - 1, 0);
    syncInputsFromState();
  }

  // Show or hide the top banner.
  //
  function setBanner(text, kind, actions) {
    if (!text) {
      el.banner.classList.add('hidden');
      el.bannerText.textContent = '';
      el.bannerActs.innerHTML   = '';
      return;
    }
    el.banner.classList.remove('hidden');
    if (kind === 'info') { el.banner.classList.add('info'); }
    else                 { el.banner.classList.remove('info'); }

    el.bannerText.textContent = text;
    el.bannerActs.innerHTML   = '';
    if (actions) {
      for (const act of actions) {
        const btn       = document.createElement('button');
        btn.type        = 'button';
        btn.textContent = act.label;
        btn.addEventListener('click', act.onClick);
        el.bannerActs.appendChild(btn);
      }
    }
  }

  // Compute grid-to-canvas layout so cells stay square and centered.
  // Uses Cartesian y = 0 at bottom to match Hilbert and docs/ALGORITHM.html.
  //
  function computeLayout(cssW, cssH, w, h) {
    const pad  = 22;
    const avW  = Math.max(20, cssW - (2 * pad));
    const avH  = Math.max(20, cssH - (2 * pad));
    const cell = Math.min(avW / w, avH / h);
    const gw   = cell * w;
    const gh   = cell * h;
    const ox   = (cssW - gw) * 0.5;
    const oy   = (cssH - gh) * 0.5;
    return { cssW, cssH, cell, ox, oy, gw, gh };
  }

  // Map integer cell (x, y) to canvas center pixel (px, py).
  //
  function cellCenter(layout, h, x, y) {
    const px = layout.ox + ((x + 0.5) * layout.cell);
    const py = layout.oy + (((h - 1 - y) + 0.5) * layout.cell);
    return [px, py];
  }

  // Render grid, curve, and endpoint markers onto the canvas.
  //
  function render() {
    const rect = el.stage.getBoundingClientRect();
    const cssW = Math.max(200, Math.floor(rect.width));
    const cssH = Math.max(200, Math.floor(rect.height));
    const dpr  = window.devicePixelRatio || 1;

    if ( (el.canvas.width !== Math.round(cssW * dpr)) ||
         (el.canvas.height !== Math.round(cssH * dpr)) ) {
      el.canvas.width  = Math.round(cssW * dpr);
      el.canvas.height = Math.round(cssH * dpr);
    }

    const ctx = el.canvas.getContext('2d');
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, cssW, cssH);

    const w      = state.w;
    const h      = state.h;
    const layout = computeLayout(cssW, cssH, w, h);
    state.layout = layout;

    const cell = layout.cell;
    const P    = state.path;

    // Draw background grid (subtle chessboard shading when no valid path exists).
    //
    if ( (P.length === 0) && (cell >= 6) ) {
      for (let y = 0; y < h; y++) {
        for (let x = 0; x < w; x++) {
          if (parity([x, y]) === 0) { continue; }
          ctx.fillStyle = '#f1f5f9';
          ctx.fillRect(
            layout.ox + (x * cell),
            layout.oy + ((h - 1 - y) * cell),
            cell,
            cell
          );
        }
      }
    }

    if (state.showGrid) {
      ctx.strokeStyle = '#e2e8f0';
      ctx.lineWidth   = 1;

      // Draw full cell lines when cells are at least 6 px wide; otherwise outer border only.
      //
      if (cell >= 6) {
        ctx.beginPath();
        for (let x = 0; x <= w; x++) {
          const px = Math.round(layout.ox + (x * cell)) + 0.5;
          ctx.moveTo(px, layout.oy);
          ctx.lineTo(px, layout.oy + layout.gh);
        }
        for (let y = 0; y <= h; y++) {
          const py = Math.round(layout.oy + (y * cell)) + 0.5;
          ctx.moveTo(layout.ox, py);
          ctx.lineTo(layout.ox + layout.gw, py);
        }
        ctx.stroke();
      }
      else {
        ctx.strokeStyle = '#cbd5e1';
        ctx.strokeRect(layout.ox, layout.oy, layout.gw, layout.gh);
      }
    }

    // Draw the Hamiltonian path.
    //
    if (P.length >= 2) {
      const total = P.length - 1;
      const lw    = Math.max(1.2, Math.min(cell * LINEWIDTH_FACTOR, 10));

      ctx.lineWidth = lw;
      ctx.lineCap   = 'round';
      ctx.lineJoin  = 'round';

      if (state.colorMode === 'mono') {
        ctx.strokeStyle = '#1e3a5f';
        ctx.beginPath();
        const p0 = cellCenter(layout, h, P[0][0], P[0][1]);
        ctx.moveTo(p0[0], p0[1]);
        for (let i = 1; i < P.length; i++) {
          const pi = cellCenter(layout, h, P[i][0], P[i][1]);
          ctx.lineTo(pi[0], pi[1]);
        }
        ctx.stroke();
      }
      else {
        const runs = (state.metrics ? state.metrics.runLenOfSeg : null);
        let prev   = cellCenter(layout, h, P[0][0], P[0][1]);
        for (let i = 0; i < total; i++) {
          const next      = cellCenter(layout, h, P[i + 1][0], P[i + 1][1]);
          ctx.strokeStyle = segmentColor(i, total, runs, state.colorMode);
          ctx.beginPath();
          ctx.moveTo(prev[0], prev[1]);
          ctx.lineTo(next[0], next[1]);
          ctx.stroke();
          prev = next;
        }
      }
    }

    // Draw endpoint markers (s = green circle, t = violet square).
    //
    if (state.showEnds) {
      const sc = cellCenter(layout, h, state.s[0], state.s[1]);
      const tc = cellCenter(layout, h, state.t[0], state.t[1]);
      const r  = Math.max(4.5, Math.min(cell * 0.34, 11));

      ctx.fillStyle   = '#16a34a';
      ctx.strokeStyle = '#ffffff';
      ctx.lineWidth   = Math.max(1.5, r * 0.28);
      ctx.beginPath();
      ctx.arc(sc[0], sc[1], r, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();

      ctx.fillStyle = '#7c3aed';
      const halfSz  = r * 0.92;
      ctx.fillRect(tc[0] - halfSz, tc[1] - halfSz, halfSz * 2, halfSz * 2);
      ctx.strokeRect(tc[0] - halfSz, tc[1] - halfSz, halfSz * 2, halfSz * 2);
    }
  }

  // Update the status bar metrics text.
  //
  function updateStats() {
    if (!state.ready) { return; }
    const n = state.w * state.h;

    if ( (state.path.length === 0) || (state.metrics === null) ) {
      el.stats.innerHTML =
        '<span class="stat-item"><strong>Grid:</strong> ' + state.w + '\u00d7' + state.h +
        ' (' + n.toLocaleString() + ' cells)</span>' +
        '<span class="stat-item"><strong>Status:</strong> No Hamiltonian path</span>';
      return;
    }

    const m      = state.metrics;
    const d2Text = ( (m.d2 !== null) ? m.d2.toFixed(2) : '\u2014 (N > ' + EXACT_D2_LIMIT + ')' );

    el.stats.innerHTML =
      '<span class="stat-item"><strong>Grid:</strong> ' + state.w + '\u00d7' + state.h +
      ' (' + m.cells.toLocaleString() + ' cells)</span>' +
      '<span class="stat-item"><strong>Max run:</strong> ' + m.maxRun + '</span>' +
      '<span class="stat-item"><strong>Avg run:</strong> ' + m.avgRun.toFixed(2) + '</span>' +
      '<span class="stat-item"><strong>Turns:</strong> ' + m.turnPct.toFixed(1) + '%</span>' +
      '<span class="stat-item"><strong>D\u2082:</strong> ' + d2Text + '</span>' +
      '<span class="stat-item"><strong>Time:</strong> ' + state.computeMs.toFixed(1) + ' ms</span>';
  }

  // Recompute the st-Gilbert path for current state and redraw.
  //
  function recomputeAndRender() {
    if (!state.ready) { return; }

    const w = state.w;
    const h = state.h;
    const s = [state.s[0], state.s[1]];
    const t = [state.t[0], state.t[1]];

    const t0   = performance.now();
    const path = window.StGilbert.stgilbert(w, h, s, t);
    const t1   = performance.now();

    state.path      = path;
    state.computeMs = t1 - t0;

    if (path.length === 0) {
      state.indexMap = null;
      state.metrics  = null;
      const msg      = describeInfeasible(w, h, s, t);
      const fixT     = findNearestValidT(w, h, s, t);
      const actions  = [];
      if (fixT !== null) {
        actions.push({
          label: 'Snap t to (' + fixT[0] + ', ' + fixT[1] + ')',
          onClick: function () {
            state.t = fixT;
            syncInputsFromState();
            recomputeAndRender();
          },
        });
      }
      actions.push({
        label: 'Random valid draw',
        onClick: onRandomClick,
      });
      setBanner(msg, 'warn', actions);
      el.btnSvg.disabled = true;
    }
    else {
      setBanner('', 'info', null);
      const idx = new Int32Array(w * h);
      for (let i = 0; i < path.length; i++) {
        idx[(path[i][1] * w) + path[i][0]] = i;
      }
      state.indexMap     = idx;
      state.metrics      = computeMetrics(path);
      el.btnSvg.disabled = false;
    }

    updateStats();
    render();
    updateUrlQuery();
  }

  // Export the current curve as a standalone SVG file.
  //
  function downloadSvg() {
    const P = state.path;
    if (P.length < 2) { return; }

    const w     = state.w;
    const h     = state.h;
    const scale = 16;
    const pad   = 16;
    const svgW  = (w * scale) + (2 * pad);
    const svgH  = (h * scale) + (2 * pad);
    const lw    = (scale * LINEWIDTH_FACTOR).toFixed(2);
    const runs  = (state.metrics ? state.metrics.runLenOfSeg : null);
    const total = P.length - 1;

    const sx = (x) => (pad + ((x + 0.5) * scale)).toFixed(2);
    const sy = (y) => (pad + (((h - 1 - y) + 0.5) * scale)).toFixed(2);

    const out = [];
    out.push('<?xml version="1.0" encoding="UTF-8"?>');
    out.push(
      '<svg xmlns="http://www.w3.org/2000/svg" width="' + svgW + '" height="' + svgH +
      '" viewBox="0 0 ' + svgW + ' ' + svgH + '">'
    );
    out.push('<rect width="100%" height="100%" fill="#ffffff"/>');

    if (state.showGrid) {
      out.push('<g stroke="#e2e8f0" stroke-width="0.8">');
      for (let x = 0; x <= w; x++) {
        const px = (pad + (x * scale)).toFixed(2);
        out.push('<line x1="' + px + '" y1="' + pad + '" x2="' + px + '" y2="' + (pad + (h * scale)) + '"/>');
      }
      for (let y = 0; y <= h; y++) {
        const py = (pad + (y * scale)).toFixed(2);
        out.push('<line x1="' + pad + '" y1="' + py + '" x2="' + (pad + (w * scale)) + '" y2="' + py + '"/>');
      }
      out.push('</g>');
    }

    if (state.colorMode === 'mono') {
      const pts = [];
      for (let i = 0; i < P.length; i++) {
        pts.push(sx(P[i][0]) + ',' + sy(P[i][1]));
      }
      out.push(
        '<polyline fill="none" stroke="#1e3a5f" stroke-width="' + lw +
        '" stroke-linecap="round" stroke-linejoin="round" points="' + pts.join(' ') + '"/>'
      );
    }
    else {
      out.push('<g fill="none" stroke-width="' + lw + '" stroke-linecap="round">');
      for (let i = 0; i < total; i++) {
        const col = segmentColor(i, total, runs, state.colorMode);
        out.push(
          '<line x1="' + sx(P[i][0]) + '" y1="' + sy(P[i][1]) +
          '" x2="' + sx(P[i + 1][0]) + '" y2="' + sy(P[i + 1][1]) +
          '" stroke="' + col + '"/>'
        );
      }
      out.push('</g>');
    }

    if (state.showEnds) {
      const r  = (scale * 0.34).toFixed(2);
      const hs = (scale * 0.31).toFixed(2);
      const tx = Number(sx(state.t[0]));
      const ty = Number(sy(state.t[1]));
      out.push(
        '<circle cx="' + sx(state.s[0]) + '" cy="' + sy(state.s[1]) +
        '" r="' + r + '" fill="#16a34a" stroke="#ffffff" stroke-width="1.5"/>'
      );
      out.push(
        '<rect x="' + (tx - Number(hs)).toFixed(2) + '" y="' + (ty - Number(hs)).toFixed(2) +
        '" width="' + (Number(hs) * 2).toFixed(2) + '" height="' + (Number(hs) * 2).toFixed(2) +
        '" fill="#7c3aed" stroke="#ffffff" stroke-width="1.5"/>'
      );
    }

    out.push('</svg>');

    const blob = new Blob([out.join('\n')], { type: 'image/svg+xml;charset=utf-8' });
    const url  = URL.createObjectURL(blob);
    const a    = document.createElement('a');
    a.href     = url;
    a.download =
      'stgilbert-' + w + 'x' + h + '-' +
      state.s[0] + '_' + state.s[1] + '-' +
      state.t[0] + '_' + state.t[1] + '.svg';
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);
  }

  // Convert pointer event on canvas to integer cell [x, y] or null if outside grid.
  //
  function pointerToCell(ev) {
    const layout = state.layout;
    if (layout === null) { return null; }

    const rect = el.canvas.getBoundingClientRect();
    const px   = ev.clientX - rect.left;
    const py   = ev.clientY - rect.top;
    const gx   = Math.floor((px - layout.ox) / layout.cell);
    const gy   = state.h - 1 - Math.floor((py - layout.oy) / layout.cell);

    if ( (gx < 0) || (gx >= state.w) || (gy < 0) || (gy >= state.h) ) { return null; }
    return [gx, gy];
  }

  // Update URL query parameters quietly when running over http(s).
  //
  function updateUrlQuery() {
    if ( (window.location.protocol !== 'http:') && (window.location.protocol !== 'https:') ) {
      return;
    }
    const q =
      '?w=' + state.w + '&h=' + state.h +
      '&sx=' + state.s[0] + '&sy=' + state.s[1] +
      '&tx=' + state.t[0] + '&ty=' + state.t[1];
    try {
      window.history.replaceState(null, '', q);
    }
    catch (_err) {
      // Ignore history restrictions.
      //
    }
  }

  // Read initial parameters from URL query string if provided.
  //
  function applyUrlQuery() {
    const params = new URLSearchParams(window.location.search);
    if (params.has('w'))  { state.w = clampInt(params.get('w'), 1, MAX_DIM, state.w); }
    if (params.has('h'))  { state.h = clampInt(params.get('h'), 1, MAX_DIM, state.h); }
    if (params.has('sx')) { state.s[0] = clampInt(params.get('sx'), 0, state.w - 1, 0); }
    if (params.has('sy')) { state.s[1] = clampInt(params.get('sy'), 0, state.h - 1, 0); }
    if (params.has('tx')) { state.t[0] = clampInt(params.get('tx'), 0, state.w - 1, state.w - 1); }
    if (params.has('ty')) { state.t[1] = clampInt(params.get('ty'), 0, state.h - 1, 0); }
    if ( (!params.has('tx')) && (!params.has('ty')) ) {
      if ( (state.w === 1) && (state.h > 1) ) {
        state.t[0] = 0;
        state.t[1] = state.h - 1;
      }
      else {
        state.t[0] = state.w - 1;
      }
    }
    else if (!params.has('tx')) {
      state.t[0] = state.w - 1;
    }
  }

  function setClickMode(mode) {
    state.clickMode = mode;
    if (mode === 's') {
      el.btnModeS.classList.add('active');
      el.btnModeT.classList.remove('active');
    }
    else {
      el.btnModeS.classList.remove('active');
      el.btnModeT.classList.add('active');
    }
  }

  function onRandomClick() {
    if (!state.ready) { return; }
    const draw = randomDraw();
    state.w    = draw.w;
    state.h    = draw.h;
    state.s    = draw.s;
    state.t    = draw.t;
    syncInputsFromState();
    recomputeAndRender();
  }

  function onRandomEndpointsClick() {
    if (!state.ready) { return; }
    const pair = randomEndpoints(state.w, state.h);
    if (pair === null) { return; }
    state.s = pair[0];
    state.t = pair[1];
    syncInputsFromState();
    recomputeAndRender();
  }

  function onSwapClick() {
    const tmp = state.s;
    state.s   = state.t;
    state.t   = tmp;
    syncInputsFromState();
    recomputeAndRender();
  }

  function wireEvents() {
    const onParamChange = function () {
      readInputsIntoState();
      recomputeAndRender();
    };

    const onParamKey = function (ev) {
      if (ev.key === 'Enter') { onParamChange(); }
    };

    for (const inp of [el.w, el.h, el.sx, el.sy, el.tx, el.ty]) {
      inp.addEventListener('change', onParamChange);
      inp.addEventListener('keydown', onParamKey);
    }

    el.btnRandom.addEventListener('click', onRandomClick);
    el.btnRandEnd.addEventListener('click', onRandomEndpointsClick);
    el.btnSwap.addEventListener('click', onSwapClick);

    el.selColor.addEventListener('change', function () {
      state.colorMode = el.selColor.value;
      render();
    });

    el.btnModeS.addEventListener('click', function () { setClickMode('s'); });
    el.btnModeT.addEventListener('click', function () { setClickMode('t'); });

    el.chkGrid.addEventListener('change', function () {
      state.showGrid = el.chkGrid.checked;
      render();
    });

    el.chkEnds.addEventListener('change', function () {
      state.showEnds = el.chkEnds.checked;
      render();
    });

    el.btnSvg.addEventListener('click', downloadSvg);

    el.canvas.addEventListener('click', function (ev) {
      if (!state.ready) { return; }
      const cell = pointerToCell(ev);
      if (cell === null) { return; }

      const target = (ev.shiftKey ? (state.clickMode === 's' ? 't' : 's') : state.clickMode);
      if (target === 's') { state.s = cell; }
      else                { state.t = cell; }

      syncInputsFromState();
      recomputeAndRender();
    });

    el.canvas.addEventListener('mousemove', function (ev) {
      const cell = pointerToCell(ev);
      if (cell === null) {
        el.hoverInfo.textContent = 'Click grid to place s (Shift+click for t)';
        return;
      }
      let txt = 'Cell (' + cell[0] + ', ' + cell[1] + ')';
      if (state.indexMap !== null) {
        const idx = state.indexMap[(cell[1] * state.w) + cell[0]];
        txt += '  \u2022  step ' + idx + ' / ' + (state.path.length - 1);
      }
      el.hoverInfo.textContent = txt;
    });

    el.canvas.addEventListener('mouseleave', function () {
      el.hoverInfo.textContent = 'Click grid to place s (Shift+click for t)';
    });

    el.fileTables.addEventListener('change', function () {
      const file = (el.fileTables.files ? el.fileTables.files[0] : null);
      if (!file) { return; }
      const reader  = new FileReader();
      reader.onload = function () {
        try {
          const raw = JSON.parse(String(reader.result));
          finishInit(raw);
        }
        catch (err) {
          setBanner('Failed to parse tables.json: ' + err.message, 'warn', null);
        }
      };
      reader.readAsText(file);
    });

    window.addEventListener('resize', render);
    if (typeof ResizeObserver === 'function') {
      const ro = new ResizeObserver(function () { render(); });
      ro.observe(el.stage);
    }
  }

  function finishInit(raw) {
    window.StGilbert.initTables(raw);
    state.ready = true;
    setBanner('', 'info', null);
    recomputeAndRender();
  }

  // Load ref/data/tables.json via fetch, with file-picker fallback for file:// usage.
  //
  async function loadTables() {
    if (window.StGilbert.isReady()) {
      state.ready = true;
      recomputeAndRender();
      return;
    }

    for (const url of TABLES_URLS) {
      try {
        const resp = await fetch(url);
        if (!resp.ok) { continue; }
        const raw = await resp.json();
        finishInit(raw);
        return;
      }
      catch (_err) {
        // Try next URL or fall back to local file picker.
        //
      }
    }

    el.stats.textContent = 'Waiting for ref/data/tables.json';
    setBanner(
      'Could not fetch ../ref/data/tables.json (browsers block local fetch on file://). ' +
      'Run "python3 -m http.server 8000" in the repo root and open http://localhost:8000/demo/, ' +
      'or load ref/data/tables.json directly:',
      'info',
      [
        {
          label: 'Load tables.json\u2026',
          onClick: function () { el.fileTables.click(); },
        },
      ]
    );
  }

  applyUrlQuery();
  syncInputsFromState();
  wireEvents();
  render();
  loadTables();
})();
