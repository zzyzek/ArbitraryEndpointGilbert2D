// SPDX-License-Identifier: CC0-1.0
//
// tcore_t.js
//
// The arithmetic core of the Lean T coverage proof (TwoTCore.lean), tested
// over every U >= V in a range and every lx <= hx < U, ly <= hy < V with
// lx < hx or ly < hy (no other filter):
//
//   XR U V lx hx  and  XR V U ly hy  ==>
//     ZC0 (zoom E0 sizes from X = min hx (U-1-lx), Y = min hy (V-1-ly))
//     or  for every c in [c0 - 3, c0]: UC c (ur o c)
//
// with c0 = min lx2 (U - wmin V), lx2 = max lx (U-1-hx), o = (U, V odd).
//
// usage: node tcore_t.js MINV MAXU [ASPECT]
//
"use strict";
function ev(n) { return n + (n % 2); }
function cd3(n) { return Math.floor((n + 2) / 3); }
function sub(a, b) { return Math.max(0, a - b); }
function sh(w, h) { return ( (4 <= w) && (4 <= h) && (w <= 3 * h) && (h <= 3 * w) ); }
function XR(U, V, lx, hx) {
  var a = cd3(V), c0 = Math.max(lx + 2, a);
  var four = ( (hx <= lx + 3) || (U < lx + a + 3) || (hx < a + 2) || (U < 2 * a + 1) );
  var one = ( (c0 + 1 <= hx) && (c0 <= sub(U, a)) );
  return ( four && ( !one || ( (c0 % 2 === 1) && (V % 2 === 1) && (U % 2 === 0) ) ) );
}
// zoom A0: c even, r free
function zc0(V, X, Y) {
  var rf = Math.max(4, Y + 2);
  return ev(Math.max(Math.max(4, X + 2), Math.max(cd3(sub(V, rf)), cd3(rf))));
}
function zr0(V, X, Y) { return Math.max(Math.max(4, Y + 2), cd3(zc0(V, X, Y))); }
function ZC0(U, V, c, r) { return ( (c + 4 <= U) && (r + 4 <= V) && sh(c, r) && sh(sub(U, c), V) && sh(c, sub(V, r)) ); }
function uwmin(V) { return Math.max(4, cd3(sub(V, Math.floor(V / 2)))); }
function ur0(V, ly2, w) { return Math.max(ly2 + 1, Math.max(4, Math.max(cd3(w), sub(V, 3 * w)))); }
function ur(o, V, ly2, w) { return ( o ? ev(ur0(V, ly2, w)) : ur0(V, ly2, w) ); }
function UC(U, V, lx2, hy2, c, r) {
  return ( (4 <= c) && sh(c, V) && (c <= lx2) && (r <= hy2) && sh(sub(U, c), r) && sh(sub(U, c), sub(V, r)) );
}
var V0 = Number(process.argv[2] || 20), U1 = Number(process.argv[3] || 40), ASP = Number(process.argv[4] || 2.25);
var tot = 0, bad = [], z = 0, u = 0, nx = 0, ny = 0;
for (var U = V0; U <= U1; U++) for (var V = V0; V <= U; V++) {
  if (( process.env.A3 ? (U > 3 * V) : ( process.env.A52 ? (2 * U > 5 * V) : (4 * U > 9 * V) ) )) continue;
  var o = ( (U % 2 === 1) && (V % 2 === 1) );
  for (var lx = 0; lx < U; lx++) for (var hx = lx; hx < U; hx++) {
    if (!XR(U, V, lx, hx)) continue;
    for (var ly = 0; ly < V; ly++) for (var hy = ly; hy < V; hy++) {
      if ( (lx === hx) && (ly === hy) ) continue;
      if (!XR(V, U, ly, hy)) continue;
      tot++;
      var X = Math.min(hx, U - 1 - lx), Y = Math.min(hy, V - 1 - ly);
      if (ZC0(U, V, zc0(V, X, Y), zr0(V, X, Y))) { z++; continue; }
      var lx2 = Math.max(lx, U - 1 - hx), c0 = Math.min(lx2, sub(U, uwmin(V))), all = true;
      for (var d = 0; d <= 3; d++) {
        var c = sub(c0, d), r = ur(o, V, ly, sub(U, c));
        if (!UC(U, V, lx2, hy, c, r)) { all = false; }
      }
      if (all) { u++; continue; }
      // non-strict sep at lx + 1 (ends 1 or 2 columns apart, rows clear of the junction rows)
      var nsx = function (U, V, lx, hx, ly, hy) {
        var c = lx + 1;
        return ( (lx < hx) && (hx <= lx + 2) && sh(c, V) && sh(U - c, V) &&
                 ( ((U % 2 === 1) && (V % 2 === 1)) || (c % 2 === 0) || (V % 2 === 0) ) &&
                 (2 <= ly) && (hy + 3 <= V) );
      };
      if (nsx(U, V, lx, hx, ly, hy)) { nx = (nx || 0) + 1; continue; }
      if (nsx(V, U, ly, hy, lx, hx)) { ny = (ny || 0) + 1; continue; }
      if (bad.length < 10) { bad.push([U, V, lx, hx, ly, hy]); }
    }
  }
}
console.log("V>=" + V0, "U<=" + U1, "cases", tot, "zoom", z, "uturn", u, "nsx", nx, "nsy", ny, "bad", JSON.stringify(bad));
