#!/usr/bin/env python3
# SPDX-License-Identifier: CC0-1.0
# vectors.py: compare the Python stgFull against Lean output
# (lines "w h sx sy tx ty len hash", see lean/test/Vectors.lean).
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'python'))
import stgfull as S

def hash_path(P):
  h = 0
  for c in P:
    h = (h * 1000003 + 65536 * c[0] + c[1]) % 1000000007
  return h

ok = bad = 0
for line in open(sys.argv[1]):
  a = [int(v) for v in line.split()]
  if len(a) != 8:
    continue
  P = S.stgFull(S.boxO(a[0], a[1]), (a[2], a[3]), (a[4], a[5]))
  if len(P) == a[6] and hash_path(P) == a[7]:
    ok += 1
  else:
    bad += 1
    if bad <= 10:
      print('DIFF', line.strip(), 'py', len(P), hash_path(P))
print('match', ok, 'diff', bad)
