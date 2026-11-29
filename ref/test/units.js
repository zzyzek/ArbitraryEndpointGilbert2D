// SPDX-License-Identifier: CC0-1.0
// units.js: unit instances for parts that whole paths rarely reach (gen), or
// compare against Lean output of lean/test/Units.lean (check).
//   T U V sx sy tx ty k1 k2 sw c r a   Two.tRun on a U-turn step
//   R U V sx sy tx ty                 Long.ringCan (U + V + 1)
'use strict';
const fs = require('fs');
const S = require('../js/stgfull.js');
const hashPath = (P) => { let h = 0; for (const c of P) { h = (h * 1000003 + 65536 * c[0] + c[1]) % 1000000007; } return h; };
const show = (P) => (P === null ? 'none' : P.length + ' ' + hashPath(P));
const KS = [[false, false], [true, false], [false, true], [true, true]];

function run(a) {
  if (a[0] === 'T') {
    const [U, V, sx, sy, tx, ty, k1, k2, sw, c, r, aa] = a.slice(1).map(Number);
    return show(S.tRun(U + V + 1, U, V, [sx, sy], [tx, ty], { k: 'uturn', fk: [k1 === 1, k2 === 1], fsw: sw === 1, c, r, a: aa === 1 }));
  }
  const [U, V, sx, sy, tx, ty] = a.slice(1).map(Number);
  return show(S.ringCan(U + V + 1, U, V, [sx, sy], [tx, ty]));
}

if (process.argv[2] === 'gen') {
  let seed = Number(process.argv[3]);
  const rnd = (n) => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed % Math.max(1, n); };
  const nT = Number(process.argv[4]), nR = Number(process.argv[5]);
  for (let i = 0; i < nT; i++) {
    const U = 8 + rnd(23), V = 8 + rnd(23);
    const ki = rnd(4), sw = rnd(2);
    const L = (sw ? V : U), W = (sw ? U : V);
    const c = 4 + rnd(L - 7), r = 4 + rnd(W - 7);
    // ends in the frame: right of c, on both sides of r
    const s1 = [c + rnd(L - c), rnd(r)], t1 = [c + rnd(L - c), r + rnd(W - r)];
    const B = S.boxO(U, V);
    const back = (q) => { const x = (sw ? q[1] : q[0]), y = (sw ? q[0] : q[1]); return [(KS[ki][0] ? U - 1 - x : x), (KS[ki][1] ? V - 1 - y : y)]; };
    let s = back(s1), t = back(t1);
    if (rnd(2)) { const q = s; s = t; t = q; }
    if (!S.ipsAcceptable(U, V, s, t)) { continue; }
    console.log(['T', U, V, s[0], s[1], t[0], t[1], (KS[ki][0] ? 1 : 0), (KS[ki][1] ? 1 : 0), sw, c, r, rnd(2)].join(' '));
    void B;
  }
  for (let i = 0; i < nR; i++) {
    const U = 20 + rnd(21), V = Math.floor(9 * U / 4) + 1 + rnd(4 * U);
    const ws = [Math.floor(U / 2), Math.floor(U / 2) + 1, Math.max(4, Math.floor(U / 4)), Math.max(4, Math.floor(U / 4)) + 1][rnd(4)];
    const W = U - ws;
    // ends above row 3W, so that the ring at the bottom is skipped and the
    // clamp of the ring with a part below is reached
    const l = (rnd(2) ? 3 * W + rnd(W) : 9 + rnd(Math.max(1, Math.floor(V / 2) - 9)));
    const h = l + (rnd(2) ? W - 2 + rnd(4) : rnd(6));
    if (h >= V) { continue; }
    const s = [rnd(W), l], t = [rnd(W), h];
    if (s[0] === t[0] && s[1] === t[1]) { continue; }
    if (!S.ipsAcceptable(U, V, s, t)) { continue; }
    console.log(['R', U, V, s[0], s[1], t[0], t[1]].join(' '));
  }
}
else {
  let ok = 0, bad = 0, some = 0;
  for (const l of fs.readFileSync(process.argv[3], 'utf8').split('\n').filter((x) => x.trim())) {
    const a = l.split(' ');
    const n = (a[0] === 'T' ? 13 : 7);
    const lean = a.slice(n).join(' ');
    const mine = run(a.slice(0, n));
    if (mine === lean) { ok++; if (lean !== 'none') { some++; } }
    else { bad++; if (bad <= 10) { console.log('DIFF', l, 'js', mine); } }
  }
  console.log('match', ok, '(paths ' + some + ')', 'diff', bad);
}
