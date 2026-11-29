// SPDX-License-Identifier: CC0-1.0
// targeted.js: acceptable instances aimed at the branches of the long and
// narrow layers: ends in nearby rows (bands, rings), ends next to corners
// (one-interior jobs), ends near the short sides, random.
// usage: node targeted.js SEED SHAPES PER
'use strict';
const S = require('../js/stgfull.js');
let seed = Number(process.argv[2]);
const rnd = (n) => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed % Math.max(1, n); };
const shapes = process.argv[3].split(',').map((s) => s.split('x').map(Number));
const per = Number(process.argv[4]);
const clamp = (v, n) => Math.max(0, Math.min(n - 1, v));
for (const [w, h] of shapes) {
  const long = (h >= w);
  let k = 0, tries = 0;
  while (k < per && tries < 200 * per) {
    tries++;
    const mode = tries % 5;
    let s = [rnd(w), rnd(h)], t = [rnd(w), rnd(h)];
    if (mode === 1) {
      // nearby rows (along the long side)
      if (long) { t = [rnd(w), clamp(s[1] + rnd(9) - 4, h)]; } else { t = [clamp(s[0] + rnd(9) - 4, w), rnd(h)]; }
    }
    else if (mode === 2) {
      const cs = [[0, 0], [w - 1, 0], [0, h - 1], [w - 1, h - 1]][rnd(4)];
      s = [clamp(cs[0] + (cs[0] ? -rnd(2) : rnd(2)), w), clamp(cs[1] + (cs[1] ? -rnd(2) : rnd(2)), h)];
    }
    else if (mode === 3) {
      // both ends within 10 of one short side
      if (long) { s = [rnd(w), rnd(10)]; t = [rnd(w), rnd(10)]; } else { s = [rnd(10), rnd(h)]; t = [rnd(10), rnd(h)]; }
    }
    s = [clamp(s[0], w), clamp(s[1], h)];
    t = [clamp(t[0], w), clamp(t[1], h)];
    if (s[0] === t[0] && s[1] === t[1]) { continue; }
    if (!S.ipsAcceptable(w, h, s, t)) { continue; }
    console.log([w, h, s[0], s[1], t[0], t[1]].join(' '));
    k++;
  }
}
