// SPDX-License-Identifier: CC0-1.0
//
// witness.js
//
// Explicit witnesses for the plan-existence lemmas of lean/StGilbert/One.lean.
// sValid / zValid below are exact ports of the Lean definitions (canonical
// box U x V at the origin, pi next to (0,0)). For every canonical state the
// witness function returns one candidate; the test checks that it is valid
// and that it is in the Lean candidate list. A failure prints the state.
//
// usage: [VLO=10] node witness.js MAXSIDE
//
"use strict";

var N = Number(process.argv[2] || 30);

function col(p) { return ((p[0] + p[1]) % 2); }
function shapeOK(w, h) { return ( (w >= 4) && (h >= 4) && (w <= 3 * h) && (h <= 3 * w) ); }
function even(w, h) { return (((w * h) % 2) === 0); }
function compat(x0, y0, w, h, a, b) {
  if ( ((w % 2) === 1) && ((h % 2) === 1) ) { var m = (x0 + y0) % 2; return ( (col(a) === m) && (col(b) === m) ); }
  return (col(a) !== col(b));
}
function eq(p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); }
function zLeaf(U, V) { var a = Math.max(U, V), b = Math.min(U, V); return ( (a <= 7) || ((b <= 7) && (a <= 8)) ); }
function sLeaf(U, V) { var a = Math.max(U, V), b = Math.min(U, V); return ( (a <= 7) || ((a <= 9) && (b <= 7)) ); }
function inMid(c, L) { return ( (c >= 4) && (c + 4 <= L) && (L <= 3 * c) && (3 * c <= 2 * L) ); }
function inHalf(c, L) { return ( (c >= 4) && (c + 4 <= L) && (L <= 4 * c) && (4 * c <= 3 * L) ); }

// S validity (Lean sValid).
//
function sValid(U, V, pi, x, s) {
  var c = s.c, r = s.r;
  switch (s.k) {
  case "sep":
    return ( (c <= x[0]) && shapeOK(c, V) && shapeOK(U - c, V) && !eq([c, s.j], x) &&
             compat(0, 0, c, V, pi, [c - 1, s.j]) && compat(c, 0, U - c, V, [c, s.j], x) );
  case "zoom":
    return ( (x[0] < c) && (x[1] < r) && shapeOK(c, r) && shapeOK(U - c, V) && shapeOK(c, V - r) && even(c, r) &&
             ( !even(U, V) || (even(U - c, V) && even(c, V - r)) ) &&
             !eq(x, [c - 1, 0]) && !eq(x, [c - 1, 1]) && !eq(x, [0, r - 1]) && !eq(x, [1, r - 1]) );
  case "lsplit":
    return ( (x[0] < c) && (r <= x[1]) && shapeOK(c, r) && shapeOK(U - c, V) && shapeOK(c, V - r) &&
             !eq([c - 1, V - 1 - s.b], x) && compat(0, 0, c, r, pi, [c - 1, s.a]) &&
             compat(c, 0, U - c, V, [c, s.a], [c, V - 1 - s.b]) && compat(0, r, c, V - r, [c - 1, V - 1 - s.b], x) );
  case "uturn":
    return ( (x[0] < c) && zLeaf(c, V) && shapeOK(c, V) && shapeOK(U - c, V) && even(c, V) &&
             ( !even(U, V) || even(U - c, V) ) &&
             !eq(x, [c - 1, 0]) && !eq(x, [c - 1, 1]) && !eq(x, [c - 1, V - 1]) && !eq(x, [c - 1, V - 2]) );
  }
  throw new Error("kind");
}
// Membership in the Lean candidate list (sCands), orientation handled by
// the caller.
//
function sInList(U, V, s, half) {
  switch (s.k) {
  case "sep": return ( (half ? inHalf(s.c, U) : inMid(s.c, U)) && [0, 1, V - 1, V - 2].indexOf(s.j) >= 0 );
  case "zoom": return ( inMid(s.c, U) && inMid(s.r, V) );
  case "lsplit": return ( inMid(s.c, U) && inMid(s.r, V) && (s.a <= 1) && (s.b <= 1) );
  case "uturn": return ( (s.c >= 4) && (s.c <= U) );
  }
  return false;
}

// Z validity (Lean zValid).
//
function zWide(U, V) { return ( (3 * V < 2 * U) || (V < 8) ); }
function zValid(U, V, x, s) {
  var c = s.c, r = s.r;
  switch (s.k) {
  case "hsplit": return ( !zWide(U, V) && (r <= x[1]) && even(U, r) && shapeOK(U, r) && shapeOK(U, V - r) );
  case "vsplit": return ( (c <= x[0]) && even(c, V) && shapeOK(c, V) && shapeOK(U - c, V) );
  case "zoom":
    return ( !zWide(U, V) && (x[0] < c) && (x[1] < r) && shapeOK(c, r) && shapeOK(U - c, V) && shapeOK(c, V - r) &&
             even(c, r) && even(U - c, V) && even(c, V - r) &&
             !eq(x, [c - 1, 0]) && !eq(x, [c - 1, 1]) && !eq(x, [0, r - 1]) && !eq(x, [1, r - 1]) );
  case "vpeel":
    return ( (x[0] < c) && shapeOK(c, V) && shapeOK(U - c, V) && even(c, V) && even(U - c, V) &&
             !eq(x, [c - 1, 0]) && !eq(x, [c - 1, 1]) );
  case "hpeel":
    return ( !zWide(U, V) && (x[1] < r) && shapeOK(U, r) && shapeOK(U, V - r) && even(U, r) && even(U, V - r) &&
             !eq(x, [0, r - 1]) && !eq(x, [1, r - 1]) );
  }
  throw new Error("kind");
}
function zInList(U, V, s) {
  switch (s.k) {
  case "hsplit": case "hpeel": return inMid(s.r, V);
  case "vsplit": case "vpeel": return inMid(s.c, U);
  case "zoom": return ( inMid(s.c, U) && inMid(s.r, V) );
  }
  return false;
}

// The witness trees (short side >= 10, long side first, U >= V).
//
// S: cE = the even one of ceil(U/3), ceil(U/3)+1. x right of cE: sep at cE,
// junction rows 0/1 by colour (top pair if x blocks). x upper-left (b >= r0
// = floor(V/2)): lsplit at (cE, r0); junction a = col pi, b = (V + col pi) % 2
// (even area) or a = b = 0 (odd area). x lower-left: zoom at (cE, r0), cE+2
// if x blocks the right junction, r0+1 if x blocks the top junction.
//
function witnessS(U, V, pi, x) {
  var a = x[0], b = x[1], t = Math.floor((U + 2) / 3), cE = ( (t % 2 === 0) ? t : t + 1 ), r0 = Math.floor(V / 2);
  var cp = col(pi), Beven = ((U * V) % 2 === 0);
  if (a >= cE) {
    var j = ( (col([cE - 1, 0]) !== cp) ? 0 : 1 );
    if (eq([cE, j], x)) { j = ( (col([cE - 1, V - 1]) !== cp) ? V - 1 : V - 2 ); }
    return { k: "sep", c: cE, j: j };
  }
  if (b >= r0) { return { k: "lsplit", c: cE, r: r0, a: ( Beven ? cp : 0 ), b: ( Beven ? ((V + cp) % 2) : 0 ) }; }
  var c = cE, r = r0;
  if ( (a === cE - 1) && (b <= 1) ) { c = cE + 2; }
  if ( (a <= 1) && (b === r0 - 1) ) { r = r0 + 1; }
  return { k: "zoom", c: c, r: r };
}

// Z: c, r = the even one of floor(L/2), floor(L/2)-1. x right of c: vsplit.
// Wide boxes: vpeel at c (c+2 if x blocks). Otherwise x upper-left: vpeel at
// c; lower-left: zoom at (c, r), c+2 / r+2 if x blocks a junction.
//
function evenNear(L) { var m = Math.floor(L / 2); return ( (m % 2 === 0) ? m : m - 1 ); }
function witnessZ(U, V, x) {
  var a = x[0], b = x[1], c = evenNear(U), r = evenNear(V);
  if (a >= c) { return { k: "vsplit", c: c }; }
  if (zWide(U, V)) { return { k: "vpeel", c: ( ((a === c - 1) && (b <= 1)) ? c + 2 : c ) }; }
  if (b >= r) { return { k: "vpeel", c: c }; }
  return { k: "zoom", c: ( ((a === c - 1) && (b <= 1)) ? c + 2 : c ), r: ( ((a <= 1) && (b === r - 1)) ? r + 2 : r ) };
}

module.exports = { col: col, shapeOK: shapeOK, even: even, compat: compat, eq: eq, zLeaf: zLeaf, sLeaf: sLeaf,
                   inMid: inMid, inHalf: inHalf, sValid: sValid, sInList: sInList, zWide: zWide, zValid: zValid,
                   zInList: zInList, witnessS: witnessS, witnessZ: witnessZ };

function range(a, b) { var o = []; for (var i = a; i <= b; i++) { o.push(i); } return o; }
function mid(L) { return range(0, L).filter(function (c) { return inMid(c, L); }); }
function half(L) { return range(0, L).filter(function (c) { return inHalf(c, L); }); }

// Lean sCands / zCands, one orientation.
//
function sC(U, V) {
  var o = [];
  mid(U).forEach(function (c) { [0, 1, V - 1, V - 2].forEach(function (j) { o.push({ k: "sep", c: c, j: j }); }); });
  mid(U).forEach(function (c) { mid(V).forEach(function (r) { o.push({ k: "zoom", c: c, r: r }); }); });
  mid(U).forEach(function (c) { mid(V).forEach(function (r) {
    [[0, 0], [0, 1], [1, 0], [1, 1]].forEach(function (ab) { o.push({ k: "lsplit", c: c, r: r, a: ab[0], b: ab[1] }); });
  }); });
  range(4, U).forEach(function (c) { o.push({ k: "uturn", c: c }); });
  half(U).forEach(function (c) { [0, 1, V - 1, V - 2].forEach(function (j) { o.push({ k: "sep", c: c, j: j }); }); });
  return o;
}
function zC(U, V) {
  var o = [];
  mid(V).forEach(function (r) { o.push({ k: "hsplit", r: r }); });
  mid(U).forEach(function (c) { o.push({ k: "vsplit", c: c }); });
  mid(U).forEach(function (c) { mid(V).forEach(function (r) { o.push({ k: "zoom", c: c, r: r }); }); });
  mid(U).forEach(function (c) { o.push({ k: "vpeel", c: c }); });
  mid(V).forEach(function (r) { o.push({ k: "hpeel", r: r }); });
  return o;
}

// CLI: trees on short sides VLO..N, candidate lists on short sides <= VLO-1.
//
if (require.main === module) {
  var VLO = Number(process.env.VLO || 10), out = { sTree: 0, zTree: 0, sFin: 0, zFin: 0, bad: [] };
  for (var U = 4; U <= N; U++) {
    for (var V = 4; V <= U; V++) {
      if (!shapeOK(U, V)) { continue; }
      var pis = [[0, 0], [1, 0], [0, 1]], a, b, x;
      if (V >= VLO) {
        pis.forEach(function (pi) {
          for (a = 0; a < U; a++) { for (b = 0; b < V; b++) {
            x = [a, b];
            if ( eq(x, pi) || !compat(0, 0, U, V, pi, x) ) { continue; }
            out.sTree++;
            var s = witnessS(U, V, pi, x);
            if ( !sInList(U, V, s, false) || !sValid(U, V, pi, x, s) ) { out.bad.push(["S", U, V, pi, x]); }
          } }
        });
        if ( even(U, V) && !zLeaf(U, V) ) {
          for (a = 0; a < U; a++) { for (b = 0; b < V; b++) {
            x = [a, b];
            if ( eq(x, [U - 1, 0]) || eq(x, [U - 1, 1]) || eq(x, [0, V - 1]) || eq(x, [1, V - 1]) ) { continue; }
            out.zTree++;
            var z = witnessZ(U, V, x);
            if ( !zInList(U, V, z) || !zValid(U, V, x, z) ) { out.bad.push(["Z", U, V, x]); }
          } }
        }
      } else {
        ( (U === V) ? [[U, V]] : [[U, V], [V, U]] ).forEach(function (d) {
          var u = d[0], v = d[1];
          if (sLeaf(u, v)) { return; }
          var A = sC(u, v), T = sC(v, u);
          pis.forEach(function (pi) {
            for (var a2 = 0; a2 < u; a2++) { for (var b2 = 0; b2 < v; b2++) {
              var y = [a2, b2];
              if ( eq(y, pi) || !compat(0, 0, u, v, pi, y) ) { continue; }
              out.sFin++;
              var ok = A.some(function (s) { return sValid(u, v, pi, y, s); }) ||
                       T.some(function (s) { return sValid(v, u, [pi[1], pi[0]], [b2, a2], s); });
              if (!ok) { out.bad.push(["Sfin", u, v, pi, y]); }
            } }
          });
        });
        if ( even(U, V) && !zLeaf(U, V) ) {
          var Zc = zC(U, V);
          for (a = 0; a < U; a++) { for (b = 0; b < V; b++) {
            x = [a, b];
            if ( eq(x, [U - 1, 0]) || eq(x, [U - 1, 1]) || eq(x, [0, V - 1]) || eq(x, [1, V - 1]) ) { continue; }
            out.zFin++;
            var xx = x;
            if (!Zc.some(function (s) { return zValid(U, V, xx, s); })) { out.bad.push(["Zfin", U, V, x]); }
          } }
        }
      }
    }
  }
  out.nbad = out.bad.length; out.bad = out.bad.slice(0, 20);
  console.log(JSON.stringify(out));
}
