#!/usr/bin/env python3
# SPDX-License-Identifier: CC0-1.0
# units.py: compare Python parts against Lean output of lean/test/Units.lean.
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'python'))
import stgfull as S

def hash_path(P):
  h = 0
  for c in P:
    h = (h * 1000003 + 65536 * c[0] + c[1]) % 1000000007
  return h

def show(P):
  return ('none' if P is None else '%d %d' % (len(P), hash_path(P)))

ok = bad = some = 0
for line in open(sys.argv[1]):
  a = line.split()
  if not a:
    continue
  if a[0] == 'T':
    U, V, sx, sy, tx, ty, k1, k2, sw, c, r, aa = [int(v) for v in a[1:13]]
    mine = show(S.tRun(U + V + 1, U, V, (sx, sy), (tx, ty), ('uturn', (k1 == 1, k2 == 1), sw == 1, c, r, aa == 1)))
    lean = ' '.join(a[13:])
  else:
    U, V, sx, sy, tx, ty = [int(v) for v in a[1:7]]
    mine = show(S.ringCan(U + V + 1, U, V, (sx, sy), (tx, ty)))
    lean = ' '.join(a[7:])
  if mine == lean:
    ok += 1
    some += (lean != 'none')
  else:
    bad += 1
    if bad <= 10:
      print('DIFF', line.strip(), 'py', mine)
print('match', ok, '(paths %d)' % some, 'diff', bad)
