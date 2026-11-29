// SPDX-License-Identifier: CC0-1.0
//
// zleaf_check.js
//
// Two-path leaf situations of sz_rule.js, checked for feasibility with
// zzn.decide. Box at the origin, w x h with even area, max side <= 7, or
// min side <= 7 and max side <= ZMAX (default 8). pi within distance 1 of
// (0,0). Port arrangements:
//
//   opp   e1 on the side x = w-1 at y in {0,1}; e2 on the side y = h-1 at
//         x in {0,1} (the Z job; both orientations are covered because the
//         box list holds both w x h and h x w);
//   same  u1 on the side x = w-1 at y in {0,1}; u2 on the same side at
//         y in {h-1, h-2} (the U-turn leaf).
//
// x is anywhere off the four candidate port cells. Even class: col x !=
// col pi, port colours differ, bit = colour of the first port; a situation
// passes if one bit gives a two-path cover with either pairing. Odd class:
// col x == col pi, both ports of the other colour, pi = (0,0) (an odd S
// box has pi of the corner colour, so pi is the corner).
//
// usage: node zleaf_check.js
//
"use strict";

var zzn = require("./vendor/zzn.js");

var ZMAX = Number(process.env.ZMAX || 8);
function col(p) { return ((p[0] + p[1]) & 1); }
function same(p, q) { return ( (p[0] === q[0]) && (p[1] === q[1]) ); }
function rc(p) { return [p[1], p[0]]; }
function feasible(w, h, pi, x, p, q) {
  var cs = [pi, x, p, q];
  for (var i = 0; i < 4; i++) { for (var j = i + 1; j < 4; j++) { if (same(cs[i], cs[j])) { return false; } } }
  return ( zzn.decide(zzn.Instance(h, w, rc(pi), rc(p), rc(q), rc(x))) ||
           zzn.decide(zzn.Instance(h, w, rc(pi), rc(q), rc(p), rc(x))) );
}
function pickc(list, c) { for (var i = 0; i < list.length; i++) { if (col(list[i]) === c) { return list[i]; } } return null; }

var out = { tot: 0, bad: 0, byKey: {}, ex: [] };
for (var w = 4; w <= ZMAX; w++) {
  for (var h = 4; h <= ZMAX; h++) {
    var a = Math.max(w, h), b = Math.min(w, h);
    if ( !((a <= 7) || ((b <= 7) && (a <= ZMAX))) ) { continue; }
    if ( ((w * h) % 2) !== 0 ) { continue; }
    ["opp", "same"].forEach(function (arr) {
      var c1 = [[w - 1, 0], [w - 1, 1]],
          c2 = ( (arr === "opp") ? [[0, h - 1], [1, h - 1]] : [[w - 1, h - 1], [w - 1, h - 2]] ),
          cand = c1.concat(c2);
      [[0, 0], [1, 0], [0, 1]].forEach(function (pi) {
        for (var xi = 0; xi < w * h; xi++) {
          var x = [xi % w, Math.floor(xi / w)];
          if ( same(x, pi) || cand.some(function (p) { return same(p, x); }) ) { continue; }
          var odd = ( col(x) === col(pi) ), ok = false;

          // Odd class only from odd S boxes, where pi has the corner colour
          // and so is the corner cell itself.
          //
          if ( odd && !same(pi, [0, 0]) ) { continue; }
          for (var bit = 0; bit < ( odd ? 1 : 2 ); bit++) {
            var k1 = ( odd ? (1 - col(pi)) : bit ), k2 = ( odd ? (1 - col(pi)) : (1 - bit) );
            var p = pickc(c1, k1), q = pickc(c2, k2);
            if (feasible(w, h, pi, x, p, q)) { ok = true; break; }
          }
          out.tot++;
          if (!ok) {
            out.bad++;
            var key = w + "x" + h + " " + arr + ( odd ? " odd" : " even" );
            out.byKey[key] = (out.byKey[key] || 0) + 1;
            if (out.ex.length < 30) { out.ex.push({ w: w, h: h, arr: arr, pi: pi, x: x, odd: odd }); }
          }
        }
      });
    });
  }
}
console.log(JSON.stringify(out));
