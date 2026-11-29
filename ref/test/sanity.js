// SPDX-License-Identifier: CC0-1.0
// sanity.js: random instances, checks that stgilbert returns a Hamiltonian
// path exactly when the problem is acceptable.
'use strict';
const S = require('../js/stgfull.js');
let seed = Number(process.argv[2] || 1);
const rnd = (n) => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed % n; };
const shapes = (process.argv[3] || '1x7,2x7,3x10,4x4,5x13,7x40,12x12,20x20,30x20,25x80,19x60,20x100').split(',').map((s) => s.split('x').map(Number));
const per = Number(process.argv[4] || 20);
let bad = 0, ok = 0, none = 0;
for (const [w, h] of shapes) {
  const t0 = Date.now();
  for (let i = 0; i < per; i++) {
    const s = [rnd(w), rnd(h)], t = [rnd(w), rnd(h)];
    if (s[0] === t[0] && s[1] === t[1]) { continue; }
    const acc = S.ipsAcceptable(w, h, s, t);
    const P = S.stgilbert(w, h, s, t);
    if (!acc) { if (P.length !== 0) { bad++; } else { none++; } continue; }
    if (S.coverB(S.boxO(w, h), [[s, t]], [P])) { ok++; } else { bad++; console.log('BAD', w, h, s, t, P.length); }
  }
  console.log(w + 'x' + h, 'ms', Date.now() - t0);
}
console.log('ok', ok, 'none', none, 'bad', bad);
