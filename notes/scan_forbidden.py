# For every color-compatible pair (s, t) that IPS rejects, on small grids,
# find the fewest diagonal steps of a Hamiltonian king-move path, by
# exhaustive search. IPS acceptability comes from the ZZN library.
import sys
sys.path.insert(0, "../python")
from zzn import acceptable
from min_diag_brute import search
from collections import Counter

def compatible(w, h, s, t):
  cs, ct = (s[0] + s[1]) & 1, (t[0] + t[1]) & 1
  return ( (cs != ct) if ((w * h) % 2 == 0) else ((cs == 0) and (ct == 0)) )

tally, examples = Counter(), {}
for w in range(2, 7):
  for h in range(1, 4):
    if w * h > 16: continue
    cells = [ (x, y) for x in range(w) for y in range(h) ]
    for s in cells:
      for t in cells:
        if (s == t) or (not compatible(w, h, s, t)): continue
        if acceptable(h, w, (s[1], s[0]), (t[1], t[0])): continue
        cnt, ex = search(w, h, s, t)
        k = ( min(cnt) if cnt else None )
        tally[k] += 1
        examples.setdefault(k, []).append((w, h, s, t, ( ex[k] if cnt else None )))
print("IPS-rejected compatible pairs by fewest diagonals:", dict(tally))
for k in examples:
  w, h, s, t, p = examples[k][0]
  print(k, "first example:", w, "x", h, "s", s, "t", t, "path", p)
