// SPDX-License-Identifier: CC0-1.0
//
// gen_wleaf.js
//
// Two-path leaf table for the general construction
// (lean/StGilbert/WLeafData.lean). Configurations: every solvable colour
// variant of every leaf situation (as in wleaf_situations.js; free ends of
// different colours with ports of different colours, or free ends of the
// same colour with both ports of the other colour), plus every
// leaf configuration listed in the given dump files ("w,h,sx,sy,tx,ty,px,py,qx,qy",
// relative cells). Each configuration is reduced to its canonical form under
// the 8 symmetries of the box, swapping the free ends and swapping the ports
// (the smallest key, see canon below), and stored once:
//
//   tabW: list keyed by w * 16 + h, then by keyW(s, t, p, q), value
//         (flag, n1, m1, m2): path 1 from s to (flag ? q : p) with n1 moves
//         (word m1), path 2 from the other port to t (word m2).
//
// usage: node gen_wleaf.js OUT.lean DUMP...
//
"use strict";

var fs  = require("fs"),
    zzn = require("./vendor/zzn.js");

function col(p) { return ((p[0] + p[1]) & 1); }
function same(p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); }

// Symmetry k (0..7) of the w x h box: bit 0 flips x, bit 1 flips y, bit 2
// transposes (applied last). Returns [w', h', map].
function sym(w, h, k) {
  var fx = (k & 1), fy = (k & 2), tr = (k & 4);
  return [ tr ? h : w, tr ? w : h, function (p) {
    var x = ( fx ? (w - 1 - p[0]) : p[0] ), y = ( fy ? (h - 1 - p[1]) : p[1] );
    return ( tr ? [y, x] : [x, y] );
  } ];
}
function keyW(s, t, p, q) { return [s, t, p, q].reduce(function (k, c) { return (k * 16 + c[0]) * 16 + c[1]; }, 0); }

// Canonical form: minimum over symmetries k, end swap e, port swap f of
// (w' * 16 + h', keyW). Returns {w, h, s, t, p, q, k, e, f}.
function canon(w, h, s, t, p, q) {
  var best = null;
  for (var k = 0; k < 8; k++) {
    var S = sym(w, h, k), m = S[2];
    for (var e = 0; e < 2; e++) {
      for (var f = 0; f < 2; f++) {
        var ss = m(e ? t : s), tt = m(e ? s : t), pp = m(f ? q : p), qq = m(f ? p : q),
            key = [S[0] * 16 + S[1], keyW(ss, tt, pp, qq)];
        if ( (best === null) || (key[0] < best.key[0]) || ((key[0] === best.key[0]) && (key[1] < best.key[1])) ) {
          best = { key: key, w: S[0], h: S[1], s: ss, t: tt, p: pp, q: qq };
        }
      }
    }
  }
  return best;
}

function rc(p) { return [p[1], p[0]]; }
function xy(P) { return P.map(function (q) { return [q[1], q[0]]; }); }
function orient(P, a) { return ( same(P[0], a) ? P : P.slice().reverse() ); }
function moves(P) {
  var m = 0n, b = 1n;
  for (var j = 1; j < P.length; j++) {
    var dx = P[j][0] - P[j - 1][0], dy = P[j][1] - P[j - 1][1],
        d  = ( (dx === 1) ? 0 : ( (dx === -1) ? 1 : ( (dy === 1) ? 2 : 3 ) ) );
    m += BigInt(d) * b;
    b *= 4n;
  }
  return m;
}

// Solve: path 1 from s to p (flag 0) or q (flag 1), path 2 from the other
// port to t.
function solve(w, h, s, t, p, q) {
  var cells = [s, t, p, q];
  for (var i = 0; i < 4; i++) { for (var j = i + 1; j < 4; j++) { if (same(cells[i], cells[j])) { return null; } } }
  for (var f = 0; f < 2; f++) {
    var a = ( f ? q : p ), b = ( f ? p : q );
    if (!zzn.decide(zzn.Instance(h, w, rc(s), rc(a), rc(b), rc(t)))) { continue; }
    var r = zzn.solvePaths(h, w, [[rc(s), 0], [rc(a), 0], [rc(b), 1], [rc(t), 1]]);
    if (r === null) { continue; }
    return { flag: f, P1: orient(xy(r[0]), s), P2: orient(xy(r[1]), b) };
  }
  return null;
}

// Situations (as in wleaf_situations.js).
function walkCell(w, h, k, e, d) {
  var x = ( k[0] ? (w - 1) : 0 ), y = ( k[1] ? (h - 1) : 0 );
  if (e === 0) { x += ( k[0] ? -d : d ); } else { y += ( k[1] ? -d : d ); }
  return [x, y];
}
function port(w, h, k, e, c, s, t) {
  for (var d = 0; d < 4; d++) {
    var p = walkCell(w, h, k, e, d);
    if ( (col(p) === c) && !same(p, s) && !same(p, t) ) { return p; }
  }
  return null;
}
function trapped(w, h, s, t) {
  return [[0, 0], [w - 1, 0], [0, h - 1], [w - 1, h - 1]].some(function (c) {
    return ( (Math.abs(s[0] - c[0]) + Math.abs(s[1] - c[1]) === 1) && (Math.abs(t[0] - c[0]) + Math.abs(t[1] - c[1]) === 1) );
  });
}
var K = [[0, 0], [1, 0], [0, 1], [1, 1]], arrs = [];
arrs.push([K[0], 0, K[1], 0], [K[2], 0, K[3], 0], [K[0], 1, K[2], 1], [K[1], 1, K[3], 1]);
[[K[0], K[3]], [K[1], K[2]]].forEach(function (dg) {
  [0, 1].forEach(function (ep) { [0, 1].forEach(function (eq) { arrs.push([dg[0], ep, dg[1], eq]); }); });
});

var table = new Map(), stats = { configs: 0, canon: 0, unsolved: 0 };
function add(w, h, s, t, p, q) {
  stats.configs++;
  var c = canon(w, h, s, t, p, q), key = c.key[0] + "," + c.key[1];
  if (table.has(key)) { return; }
  var r = solve(c.w, c.h, c.s, c.t, c.p, c.q);
  if (r === null) { stats.unsolved++; table.set(key, null); return; }
  table.set(key, { sk: c.key[0], k: c.key[1], flag: r.flag, n1: r.P1.length - 1, m1: moves(r.P1), m2: moves(r.P2) });
  stats.canon++;
}

for (var w = 4; w <= 8; w++) {
  for (var h = 4; h <= 8; h++) {
    if ( (((w * h) % 2) !== 0) || ((w === 8) && (h === 8)) ) { continue; }
    var n = w * h;
    for (var i = 0; i < n; i++) {
      for (var j = i + 1; j < n; j++) {
        var s = [i % w, Math.floor(i / w)], t = [j % w, Math.floor(j / w)];
        if (trapped(w, h, s, t)) { continue; }
        var sameCol = ( col(s) === col(t) );
        arrs.forEach(function (A) {
          for (var c = 0; c < 2; c++) {
            // Same-colour ends (odd parent): both ports of the other colour.
            if ( sameCol && (c === 1) ) { break; }
            var cp = ( sameCol ? (1 - col(s)) : c ), cq = ( sameCol ? (1 - col(s)) : (1 - c) );
            var p = port(w, h, A[0], A[1], cp, s, t), q = port(w, h, A[2], A[3], cq, s, t);
            if ( (p !== null) && (q !== null) && (solve(w, h, s, t, p, q) !== null) ) { add(w, h, s, t, p, q); }
          }
        });
      }
    }
  }
}
process.argv.slice(3).forEach(function (fn) {
  fs.readFileSync(fn, "utf8").split("\n").forEach(function (ln) {
    if (!ln.trim()) { return; }
    var v = ln.split(",").map(Number);
    add(v[0], v[1], [v[2], v[3]], [v[4], v[5]], [v[6], v[7]], [v[8], v[9]]);
  });
});
console.log(JSON.stringify(stats));

var byShape = new Map();
table.forEach(function (e) {
  if (e === null) { return; }
  if (!byShape.has(e.sk)) { byShape.set(e.sk, []); }
  byShape.get(e.sk).push(e);
});
var L = ["/-", "SPDX-License-Identifier: CC0-1.0", "Dedicated to the public domain under CC0 1.0 Universal.", "",
         "Generated by provable/gen_wleaf.js. Do not edit.", "-/", "", "namespace StGilbert.WLeafData", ""], names = [];
Array.from(byShape.keys()).sort(function (a, b) { return a - b; }).forEach(function (sk) {
  var nm = "w_" + Math.floor(sk / 16) + "_" + (sk % 16), rows = byShape.get(sk);
  rows.sort(function (a, b) { return a.k - b.k; });
  names.push("(" + sk + ", " + nm + ")");
  var parts = [];
  for (var c0 = 0; c0 < rows.length; c0 += 500) {
    var pn = nm + "_" + (c0 / 500);
    parts.push(pn);
    L.push("def " + pn + " : List (Nat × Bool × Nat × Nat × Nat) := [");
    L.push(rows.slice(c0, c0 + 500).map(function (e) { return "  (" + e.k + ", " + (e.flag ? "true" : "false") + ", " + e.n1 + ", " + e.m1.toString() + ", " + e.m2.toString() + ")"; }).join(",\n"));
    L.push("]", "");
  }
  L.push("def " + nm + " : List (Nat × Bool × Nat × Nat × Nat) := " + parts.join(" ++ "), "");
});
L.push("def tabW : List (Nat × List (Nat × Bool × Nat × Nat × Nat)) := [" + names.join(", ") + "]", "", "end StGilbert.WLeafData");
fs.writeFileSync(process.argv[2], L.join("\n") + "\n");
