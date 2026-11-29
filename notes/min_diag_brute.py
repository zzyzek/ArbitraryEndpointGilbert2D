# Exhaustive search: Hamiltonian paths s->t on a w x h grid with king moves,
# reporting how many exist for each number of diagonal steps.
import sys
from collections import Counter

def search(w, h, s, t):
  n, seen, cnt, ex = w * h, set([s]), Counter(), {}
  path = [s]
  def rec(c, k):
    if len(path) == n:
      if c == t:
        cnt[k] += 1
        ex.setdefault(k, list(path))
      return
    for dx in (-1, 0, 1):
      for dy in (-1, 0, 1):
        q = (c[0] + dx, c[1] + dy)
        if (dx, dy) == (0, 0) or q in seen: continue
        if not (0 <= q[0] < w and 0 <= q[1] < h): continue
        if (q == t) and (len(path) != n - 1): continue
        seen.add(q); path.append(q)
        rec(q, k + (1 if (dx and dy) else 0))
        seen.discard(q); path.pop()
  rec(s, 0)
  return cnt, ex

if __name__ == "__main__":
  w, h, sx, sy, tx, ty = map(int, sys.argv[1:7])
  cnt, ex = search(w, h, (sx, sy), (tx, ty))
  print("paths by number of diagonal steps:", dict(sorted(cnt.items())))
  if cnt:
    k = min(cnt)
    print("fewest diagonals:", k, "example:", ex[k])
