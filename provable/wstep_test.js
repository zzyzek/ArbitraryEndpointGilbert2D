// SPDX-License-Identifier: CC0-1.0
//
// wstep_test.js: does the two-path rule find a split or a peel for every
// two-path state with ports at corner regions? (Result: no; 5.3M of 164M
// states up to side 24 fail, most of them unreachable from one-path jobs.)
// usage: node wstep_test.js MAXSIDE
//
// W-step existence: for non-leaf two-path states, the W rule (general_rule.js
// Wrule decisions) finds a split or a peel. Mirrors the cut/junction logic only.
"use strict";
function col(p) { return ((p[0] + p[1]) & 1); }
function same(p, q) { return p[0] === q[0] && p[1] === q[1]; }
function inB(B, p) { return p[0] >= B.x0 && p[0] < B.x0 + B.w && p[1] >= B.y0 && p[1] < B.y0 + B.h; }
function aspOK(a, b) { return 2 * a <= 7 * b && 2 * b <= 7 * a; }
function wIsLeaf(B) { return Math.max(B.w, B.h) <= 7 || (Math.min(B.w, B.h) <= 7 && Math.max(B.w, B.h) <= 8); }
function cutsNear(L, M) {
  var out = [], mid = L / 2, win = Math.max(2, L / 6);
  for (var c = 4; c <= L - 4; c++) { if (Math.abs(c - mid) > win) continue; if (!aspOK(c, M) || !aspOK(L - c, M)) continue; out.push(c); }
  out.sort(function (x, y) { return (Math.abs(x - mid) - Math.abs(y - mid)) || (x - y); });
  return out;
}
function trapped(N, s, t) {
  return [[N.x0, N.y0], [N.x0 + N.w - 1, N.y0], [N.x0, N.y0 + N.h - 1], [N.x0 + N.w - 1, N.y0 + N.h - 1]].some(function (c) {
    return Math.abs(s[0] - c[0]) + Math.abs(s[1] - c[1]) === 1 && Math.abs(t[0] - c[0]) + Math.abs(t[1] - c[1]) === 1; });
}
function wstep(B, s, t, p, q) {
  var axes = (B.w >= B.h) ? [0, 1] : [1, 0];
  for (var ai = 0; ai < 2; ai++) {
    var ax = axes[ai], L = ax === 0 ? B.w : B.h, M = ax === 0 ? B.h : B.w;
    var cuts = cutsNear(L, M).filter(function (c) { return (c * M) % 2 === 0; });
    var lo = function (c) { return ax === 0 ? { x0: B.x0, y0: B.y0, w: c, h: B.h } : { x0: B.x0, y0: B.y0, w: B.w, h: c }; };
    var hi = function (c) { return ax === 0 ? { x0: B.x0 + c, y0: B.y0, w: B.w - c, h: B.h } : { x0: B.x0, y0: B.y0 + c, w: B.w, h: B.h - c }; };
    for (var i = 0; i < cuts.length; i++) {
      var C = lo(cuts[i]);
      if ((inB(C, s) !== inB(C, t)) && (inB(C, p) !== inB(C, q))) return "split";
    }
    for (i = 0; i < cuts.length; i++) {
      var c = cuts[i], Lo = lo(c), Hi = hi(c), sl = inB(Lo, s);
      if (sl !== inB(Lo, t) || inB(Lo, p) === inB(Lo, q)) continue;
      var N = sl ? Lo : Hi, H = sl ? Hi : Lo, pN = (inB(Lo, p) === sl) ? p : q, pH = (pN === p) ? q : p;
      if (trapped(N, s, t)) continue;
      var cands;
      if (ax === 0) { var cx = (H.x0 > N.x0) ? N.x0 + N.w - 1 : N.x0, cy = (pN[1] - N.y0 < N.h / 2) ? N.y0 + N.h - 1 : N.y0, dy = cy === N.y0 ? 1 : -1;
        cands = [0, 1, 2, 3].map(function (d) { return [cx, cy + d * dy]; }); }
      else { var cy2 = (H.y0 > N.y0) ? N.y0 + N.h - 1 : N.y0, cx2 = (pN[0] - N.x0 < N.w / 2) ? N.x0 + N.w - 1 : N.x0, dx = cx2 === N.x0 ? 1 : -1;
        cands = [0, 1, 2, 3].map(function (d) { return [cx2 + d * dx, cy2]; }); }
      for (var j = 0; j < 4; j++) {
        var jN = cands[j], jH = ax === 0 ? [jN[0] + ((H.x0 > N.x0) ? 1 : -1), jN[1]] : [jN[0], jN[1] + ((H.y0 > N.y0) ? 1 : -1)];
        if (col(jN) === col(pH) && !same(jN, s) && !same(jN, t) && !same(jN, pN) && !same(jH, pH)) return "peel";
      }
    }
  }
  return null;
}
function walkCell(w, h, k, e, d) { var x = k[0] ? w - 1 : 0, y = k[1] ? h - 1 : 0; if (e === 0) x += k[0] ? -d : d; else y += k[1] ? -d : d; return [x, y]; }
function port(w, h, k, e, c, s, t) { for (var d = 0; d < 4; d++) { var p = walkCell(w, h, k, e, d); if (col(p) === c && !same(p, s) && !same(p, t)) return p; } return null; }
var K = [[0, 0], [1, 0], [0, 1], [1, 1]], arrs = [];
arrs.push([K[0], 0, K[1], 0, "same bottom"], [K[2], 0, K[3], 0, "same top"], [K[0], 1, K[2], 1, "same left"], [K[1], 1, K[3], 1, "same right"]);
[[K[0], K[3]], [K[1], K[2]]].forEach(function (dg, i) { [0, 1].forEach(function (ep) { [0, 1].forEach(function (eq) { arrs.push([dg[0], ep, dg[1], eq, "opp" + i + ep + eq]); }); }); });
var N = Number(process.argv[2] || 24), tot = 0, bad = 0, byS = {}, ex = [];
for (var w = 4; w <= N; w++) for (var h = 4; h <= N; h++) {
  if (!aspOK(w, h) || (w * h) % 2 !== 0) continue;
  var B = { x0: 0, y0: 0, w: w, h: h }; if (wIsLeaf(B)) continue;
  var n = w * h;
  for (var i = 0; i < n; i++) for (var j = i + 1; j < n; j++) {
    var s = [i % w, Math.floor(i / w)], t = [j % w, Math.floor(j / w)];
    if (trapped(B, s, t)) continue;
    var sameCol = col(s) === col(t);
    for (var a = 0; a < arrs.length; a++) {
      var A = arrs[a];
      for (var c = 0; c < 2; c++) {
        if (sameCol && c === 1) break;
        var cp = sameCol ? 1 - col(s) : c, cq = sameCol ? 1 - col(s) : 1 - c;
        var p = port(w, h, A[0], A[1], cp, s, t), q = port(w, h, A[2], A[3], cq, s, t);
        if (!p || !q || same(p, q)) continue;
        tot++;
        if (wstep(B, s, t, p, q) === null) { bad++; var k = w + "x" + h + " " + A[4]; byS[k] = (byS[k] || 0) + 1; if (ex.length < 20) ex.push([w, h, s, t, p, q, A[4]]); }
      }
    }
  }
}
console.log(JSON.stringify({ tot: tot, bad: bad, byS: byS, ex: ex }));
