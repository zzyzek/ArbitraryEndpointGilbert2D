// SPDX-License-Identifier: CC0-1.0
// vectors.js: make acceptable instances (gen), or compare stgFull against
// Lean output (check: lines "w h sx sy tx ty len hash").
'use strict';
const fs = require('fs');
const S = require('../js/stgfull.js');
const hashPath = (P) => { let h = 0; for (const c of P) { h = (h * 1000003 + 65536 * c[0] + c[1]) % 1000000007; } return h; };
const mode = process.argv[2];
if (mode === 'gen') {
  let seed = Number(process.argv[3]);
  const rnd = (n) => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed % n; };
  const shapes = process.argv[4].split(',').map((s) => s.split('x').map(Number));
  const per = Number(process.argv[5]);
  for (const [w, h] of shapes) {
    let k = 0, tries = 0;
    while (k < per && tries < 100 * per) {
      tries++;
      const s = [rnd(w), rnd(h)], t = [rnd(w), rnd(h)];
      if (s[0] === t[0] && s[1] === t[1]) { continue; }
      if (!S.ipsAcceptable(w, h, s, t)) { continue; }
      console.log([w, h, s[0], s[1], t[0], t[1]].join(' '));
      k++;
    }
  }
}
else if (mode === 'all') {
  const shapes = process.argv[3].split(',').map((s) => s.split('x').map(Number));
  for (const [w, h] of shapes) {
    for (let i = 0; i < w * h; i++) {
      for (let j = 0; j < w * h; j++) {
        const s = [i % w, Math.floor(i / w)], t = [j % w, Math.floor(j / w)];
        if (i === j || !S.ipsAcceptable(w, h, s, t)) { continue; }
        console.log([w, h, s[0], s[1], t[0], t[1]].join(' '));
      }
    }
  }
}
else {
  const lines = fs.readFileSync(process.argv[3], 'utf8').split('\n').filter((l) => l.trim());
  let ok = 0, bad = 0;
  for (const l of lines) {
    const a = l.split(' ').map(Number);
    const P = S.stgFull(S.boxO(a[0], a[1]), [a[2], a[3]], [a[4], a[5]]);
    if (P.length === a[6] && hashPath(P) === a[7]) { ok++; }
    else { bad++; if (bad <= 10) { console.log('DIFF', l, 'js', P.length, hashPath(P)); } }
  }
  console.log('match', ok, 'diff', bad);
}
