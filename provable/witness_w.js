// SPDX-License-Identifier: CC0-1.0
//
// witness_w.js
//
// Witness plan for large canonical W jobs (layouts O, P, short side >= 10):
// a sep in x with even parts, a sep in y with even parts, or one of at most
// four peels (the extreme valid cut on each side, in x then in y). Checked
// against the valid plans of tw4_rule.js (NOS, canonical frame). Aspect
// bound ASP (default 3).
//
// usage: [ASP=3] node witness_w.js O|P MAXSIDE [MINSIDE]
//
process.env.NOS = "1";
var T = require("./tw4_rule.js");
var L = process.argv[2] || "O", N = Number(process.argv[3] || 16), N0 = Number(process.argv[4] || 10);
var A = T.STD[L][0], Bd = T.STD[L][1], ASP = Number(process.env.ASP || 3);
function mid(Lh) { var o = []; for (var c = 4; c + 4 <= Lh; c++) { if ( (Lh <= 3 * c) && (3 * c <= 2 * Lh) ) { o.push(c); } } return o; }
// cuts of side Lc (other side Lo) with both parts shape-valid and even
function vcuts(Lc, Lo) { return mid(Lc).filter(function (c) { return ( (Lo <= 3 * c) && (Lo <= 3 * (Lc - c)) && (((c * Lo) % 2) === 0) ); }); }
function witness(U, V, s, t) {
  var VX = vcuts(U, V), VY = vcuts(V, U);
  var lx = Math.min(s[0], t[0]), hx = Math.max(s[0], t[0]), ly = Math.min(s[1], t[1]), hy = Math.max(s[1], t[1]);
  var cx = VX.filter(function (c) { return ( (lx < c) && (c <= hx) ); });
  if (cx.length) { return { kind: "sep", ax: 0, c: cx[cx.length - 1] }; }
  var cy = VY.filter(function (c) { return ( (ly < c) && (c <= hy) ); });
  if (cy.length) { return { kind: "sep", ax: 1, c: cy[cy.length - 1] }; }
  function blockedX(c, sa) {
    // sa 1: child [c, U); nd at (c, V-1) along y; other new corner (c, 0)
    // sa 0: child [0, c); nd at (c-1, 0) along y; other new corner (c-1, V-1)
    var nd = ( sa ? [[c, V - 1], [c, V - 2]] : [[c - 1, 0], [c - 1, 1]] );
    var tp = ( sa ? [[c + 1, 0], [c, 1]] : [[c - 2, V - 1], [c - 1, V - 2]] );
    var eq = function (p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); };
    if ( nd.some(function (z) { return ( eq(z, s) || eq(z, t) ); }) ) { return true; }
    return ( (eq(tp[0], s) && eq(tp[1], t)) || (eq(tp[0], t) && eq(tp[1], s)) );
  }
  function blockedY(r, sa) {
    // sa 1: child [r, V); removed bottom (A); nd at (U-1, r) along x
    // sa 0: child [0, r); removed top (B); nd at (0, r-1) along x
    var nd = ( sa ? [[U - 1, r], [U - 2, r]] : [[0, r - 1], [1, r - 1]] );
    var tp = ( sa ? [[0, r + 1], [1, r]] : [[U - 1, r - 2], [U - 2, r - 1]] );
    var eq = function (p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); };
    if ( nd.some(function (z) { return ( eq(z, s) || eq(z, t) ); }) ) { return true; }
    return ( (eq(tp[0], s) && eq(tp[1], t)) || (eq(tp[0], t) && eq(tp[1], s)) );
  }
  // peel candidates: the smallest cut with the ends above it (sa 1), the
  // largest with the ends below it (sa 0), in x, then in y
  var cand = [];
  if (VX.length) {
    if (lx >= VX[0]) { cand.push({ ax: 0, c: VX[0], sa: 1 }); }
    if (hx < VX[VX.length - 1]) { cand.push({ ax: 0, c: VX[VX.length - 1], sa: 0 }); }
  }
  if (VY.length) {
    if (ly >= VY[0]) { cand.push({ ax: 1, c: VY[0], sa: 1 }); }
    if (hy < VY[VY.length - 1]) { cand.push({ ax: 1, c: VY[VY.length - 1], sa: 0 }); }
  }
  for (var k = 0; k < cand.length; k++) {
    var q = cand[k], bl = ( (q.ax === 0) ? blockedX(q.c, q.sa) : blockedY(q.c, q.sa) );
    if (!bl) { return { kind: "peel", ax: q.ax, c: q.c, sa: q.sa }; }
  }
  return null;
}
var tot = 0, bad = 0, ex = [], used = {};
for (var U = N0; U <= N; U++) for (var V = N0; V <= N; V++) {
  if ( (Math.max(U, V) > ASP * Math.min(U, V)) || ((U * V) % 2) ) continue;
  if ( process.env.ASPMIN && (Math.max(U, V) <= Number(process.env.ASPMIN) * Math.min(U, V)) ) continue;
  if ( process.env.SHORTMAX && (Math.min(U, V) > Number(process.env.SHORTMAX)) ) continue;
  var Q = { x0: 0, y0: 0, w: U, h: V };
  for (var i = 0; i < U * V; i++) for (var j = i + 1; j < U * V; j++) {
    var s = [i % U, Math.floor(i / U)], t = [j % U, Math.floor(j / U)];
    if (!T.childOK(Q, s, t, A, Bd)) continue;
    tot++;
    var w = witness(U, V, s, t), ok = false;
    if (w !== null) {
      var all = []; T.setCollect(all); T.wPlan(Q, s, t, A, Bd); T.setCollect(null);
      ok = all.some(function (p) { return ( (p.kind === w.kind) && (p.ax === w.ax) && (p.c === w.c) && ( (w.kind === "sep") || (p.sa === w.sa) ) ); });
      used[w.kind + w.ax] = (used[w.kind + w.ax] || 0) + 1;
    }
    if (!ok) { bad++; if (ex.length < 6) { ex.push([U, V, s, t, w]); } }
  }
}
console.log(L, N0 + ".." + N, "states", tot, "witness invalid", bad, JSON.stringify(used), JSON.stringify(ex));
