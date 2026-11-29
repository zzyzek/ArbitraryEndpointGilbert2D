// SPDX-License-Identifier: CC0-1.0
// timing.js: time stgilbert on a few large boxes, ends random (acceptable).
'use strict';
const S = require('../js/stgfull.js');
let seed = 5;
const rnd = (n) => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed % n; };
for (const [w, h] of process.argv[2].split(',').map((s) => s.split('x').map(Number))) {
  let n = 0, ms = 0, worst = 0;
  while (n < Number(process.argv[3] || 5)) {
    const s = [rnd(w), rnd(h)], t = [rnd(w), rnd(h)];
    if (!S.ipsAcceptable(w, h, s, t) || (s[0] === t[0] && s[1] === t[1])) { continue; }
    const t0 = Date.now();
    const P = S.stgilbert(w, h, s, t);
    const dt = Date.now() - t0;
    if (!S.coverB(S.boxO(w, h), [[s, t]], [P])) { console.log('BAD', w, h, s, t); }
    ms += dt; worst = Math.max(worst, dt); n++;
  }
  console.log(w + 'x' + h, 'mean ms', (ms / n).toFixed(1), 'worst', worst);
}
