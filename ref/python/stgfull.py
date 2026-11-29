#!/usr/bin/env python3
# SPDX-License-Identifier: CC0-1.0
# Dedicated to the public domain under CC0 1.0 Universal.
#
# stgfull.py: reference implementation of the st-Gilbert path stgFull of the
# Lean development (lean/StGilbert/FullMain.lean), for any box and any two
# distinct cells. A transcription of ../js/stgfull.js, which follows the Lean
# definitions name by name; natural-number subtraction is truncated at 0
# (`sub`). A cell is (x, y), a box (x0, y0, w, h), None is `none`, a two-path
# result is (P1, P2, flag).
#
# Stored tables: ../data/tables.json (see ../tools/export_tables.py).
#
# usage: python3 stgfull.py w h sx sy tx ty     prints the path, one "x y" per line

import json
import os
import sys

sys.setrecursionlimit(100000)

# ---------------------------------------------------------------------------
# Natural numbers, cells, boxes (Basic.lean, Inv.lean)

def sub(a, b):
  return (a - b if a > b else 0)

def col(p):
  return (p[0] + p[1]) % 2

def swap(p):
  return (p[1], p[0])

def rev(L):
  return L[::-1]

def omap(v, f):
  return (None if v is None else f(v))

def find_some(L, f):
  for x in L:
    r = f(x)
    if r is not None:
      return r
  return None

def adj(p, q):
  return ( (p[1] == q[1] and (q[0] == p[0] + 1 or p[0] == q[0] + 1)) or
           (p[0] == q[0] and (q[1] == p[1] + 1 or p[1] == q[1] + 1)) )

def box(x0, y0, w, h):
  return (x0, y0, w, h)

def boxO(U, V):
  return (0, 0, U, V)

def mem(B, p):
  return B[0] <= p[0] < B[0] + B[2] and B[1] <= p[1] < B[1] + B[3]

def evenB(B):
  return (B[2] * B[3]) % 2 == 0

def tr(o):
  return lambda p: (p[0] + o[0], p[1] + o[1])

def boxT(B):
  return (B[1], B[0], B[3], B[2])

def refl(B):
  return lambda p: (sub(2 * B[0] + B[2], p[0] + 1), p[1])

def reflY(B):
  return lambda p: (p[0], sub(2 * B[1] + B[3], p[1] + 1))

def compat(B, a, b):
  if B[2] % 2 == 1 and B[3] % 2 == 1:
    c0 = (B[0] + B[1]) % 2
    return col(a) == c0 and col(b) == c0
  return col(a) != col(b)

def shapeOK(B):
  return 4 <= B[2] and 4 <= B[3] and B[2] <= 3 * B[3] and B[3] <= 3 * B[2]

def nearC(B, k, p):
  if not mem(B, p):
    return False
  dx = (sub(B[0] + B[2], p[0] + 1) if k[0] else sub(p[0], B[0]))
  dy = (sub(B[1] + B[3], p[1] + 1) if k[1] else sub(p[1], B[1]))
  return dx + dy <= 1

CORNERS = [(False, False), (True, False), (False, True), (True, True)]

def inv1(B, a, b):
  if not (shapeOK(B) and compat(B, a, b)):
    return False
  for ka in CORNERS:
    for kb in CORNERS:
      if ka != kb and nearC(B, ka, a) and nearC(B, kb, b):
        return True
  return False

# ---------------------------------------------------------------------------
# Move words and checks (Check.lean, CheckB.lean)

def mv(p, d):
  if   d == 0: return (p[0] + 1, p[1])
  elif d == 1: return (sub(p[0], 1), p[1])
  elif d == 2: return (p[0], p[1] + 1)
  return (p[0], sub(p[1], 1))

# `decode n p m`: the n + 1 cells from p along the word m.
#
def decode(n, p, m):
  out = [p]
  q = p
  L = len(m)
  for i in range(n):
    q = mv(q, (ord(m[i]) - 48 if i < L else 0))
    out.append(q)
  return out

def chainB(P):
  for i in range(len(P) - 1):
    if not adj(P[i], P[i + 1]):
      return False
  return True

def pathB(P, a, b):
  return len(P) > 0 and P[0] == a and P[-1] == b and chainB(P)

def coverB(B, J, S):
  if len(J) != len(S):
    return False
  for e, P in zip(J, S):
    if not pathB(P, e[0], e[1]):
      return False
  if sum(len(P) for P in S) != B[2] * B[3]:
    return False
  seen = bytearray(B[2] * B[3])
  for P in S:
    for p in P:
      if not mem(B, p):
        return False
      i = (p[1] - B[1]) * B[2] + (p[0] - B[0])
      if seen[i]:
        return False
      seen[i] = 1
  return True

# ---------------------------------------------------------------------------
# Tables

def _load_tables():
  here = os.path.dirname(os.path.abspath(__file__))
  raw = json.load(open(os.path.join(here, '..', 'data', 'tables.json')))
  # `List.lookup` takes the first row with the key.
  #
  def rows(L):
    m = {}
    for r in L:
      if r[0] not in m:
        m[r[0]] = r[1:]
    return m
  def outer(L):
    m = {}
    for k, rs in L:
      if k not in m:
        m[k] = rows(rs)
    return m
  prime = {}
  for w, h, ps in raw['prime']:
    if (w, h) in prime:
      continue
    m = {}
    for s, t, P in ps:
      k = (s[0], s[1], t[0], t[1])
      if k not in m:
        m[k] = [tuple(c) for c in P]
    prime[(w, h)] = m
  T = {k: outer(raw[k]) for k in ['tab1', 'tab2', 'tabG', 'tabT', 'tabZo', 'tabZs', 'tabW']}
  T['prime'] = prime
  return T

TAB = _load_tables()

def lookup2(T, k1, k2):
  r = T.get(k1)
  if r is None:
    return None
  return r.get(k2)

# ---------------------------------------------------------------------------
# Corner leaves (Leaf.lean)

def key4(a, b):
  return ((a[0] * 12 + a[1]) * 12 + b[0]) * 12 + b[1]

def look1(w, h, a, b):
  v = lookup2(TAB['tab1'], w * 12 + h, key4(a, b))
  return ('' if v is None else v[0])

def leafPath1(w, h, a, b):
  return decode(sub(w * h, 1), a, look1(w, h, a, b))

def flipK(q, p):
  return (1 if col(q) == col(p) else 0)

def sj2(cs, M, Bc):
  return (sub(cs, 1), sub(sub(M, 1), flipK((sub(cs, 1), sub(M, 1)), Bc)))

def look2(cs, M, A, Bc):
  v = lookup2(TAB['tab2'], cs * 12 + M, key4(A, Bc))
  return ([0, '', ''] if v is None else v)

def stripPaths0(cs, M, A, Bc):
  e = look2(cs, M, A, Bc)
  return [decode(e[0], A, e[1]), decode(sub(sub(cs * M, e[0]), 2), sj2(cs, M, Bc), e[2])]

# ---------------------------------------------------------------------------
# Corner jobs (Corner.lean)

def toO(B, p):
  return (sub(p[0], B[0]), sub(p[1], B[1]))

def leafPath(B, a, b):
  f = tr((B[0], B[1]))
  return [f(p) for p in leafPath1(B[2], B[3], toO(B, a), toO(B, b))]

def cut1(w, h):
  return (sub(w // 2, 1) if (h % 2 == 1 and (w // 2) % 2 == 1) else w // 2)

def r2a(w, h):
  return (sub(h // 2, 1) if (w % 2 == 1 and (h // 2) % 2 == 1) else h // 2)

def ok2a(w, h):
  r = r2a(w, h)
  return 4 <= r and 4 <= sub(h, r) and w <= 3 * r and w <= 3 * sub(h, r)

def cs2b(w, h):
  m = min(w // 2, 3 * (h // 2))
  return (m if m % 2 == 0 else sub(m, 1))

def r3h(h):
  return (h // 2 if (h // 2) % 2 == 0 else sub(h // 2, 1))

def lox(B, c): return (B[0], B[1], c, B[3])
def hix(B, c): return (B[0] + c, B[1], sub(B[2], c), B[3])
def loy(B, c): return (B[0], B[1], B[2], c)
def hiy(B, c): return (B[0], B[1] + c, B[2], sub(B[3], c))

def h3j1u(B, a):
  y = sub(B[1] + r3h(B[3]), 1)
  return (B[0] + flipK((B[0], y), a), y)

def h3j1v(B, a):
  return (h3j1u(B, a)[0], B[1] + r3h(B[3]))

def h3j2u(B, b):
  x, y = sub(B[0] + B[2], 1), sub(B[1] + r3h(B[3]), 1)
  return (sub(x, flipK((x, y), b)), y)

def h3j2v(B, b):
  return (h3j2u(B, b)[0], B[1] + r3h(B[3]))

def j1u(B, a):
  x = sub(B[0] + cut1(B[2], B[3]), 1)
  return (x, B[1] + flipK((x, B[1]), a))

def j1v(B, a):
  return (B[0] + cut1(B[2], B[3]), j1u(B, a)[1])

def j2u(B, a):
  y = sub(B[1] + r2a(B[2], B[3]), 1)
  return (sub(sub(B[0] + B[2], 1), flipK((sub(B[0] + B[2], 1), y), a)), y)

def j2v(B, a):
  return (j2u(B, a)[0], B[1] + r2a(B[2], B[3]))

def ujS1(B, a):
  x = sub(B[0] + cs2b(B[2], B[3]), 1)
  return (x, B[1] + flipK((x, B[1]), a))

def ujR1(B, a):
  return (B[0] + cs2b(B[2], B[3]), ujS1(B, a)[1])

def ujS2(B, b):
  x = sub(B[0] + cs2b(B[2], B[3]), 1)
  return (x, sub(sub(B[1] + B[3], 1), flipK((x, sub(B[1] + B[3], 1)), b)))

def ujR2(B, b):
  return (B[0] + cs2b(B[2], B[3]), ujS2(B, b)[1])

def sPath(B, a, b, i):
  f = tr((B[0], B[1]))
  L = [[f(p) for p in P] for P in stripPaths0(cs2b(B[2], B[3]), B[3], toO(B, a), toO(B, b))]
  return (L[i] if i < len(L) else [])

def case1(go, B, a, b):
  c = cut1(B[2], B[3])
  return go(lox(B, c), a, j1u(B, a)) + go(hix(B, c), j1v(B, a), b)

def case2a(go, B, a, b):
  r = r2a(B[2], B[3])
  return go(loy(B, r), a, j2u(B, a)) + go(hiy(B, r), j2v(B, a), b)

def case2b(go, B, a, b):
  cs = cs2b(B[2], B[3])
  if cs <= 11 and B[3] <= 11:
    return sPath(B, a, b, 0) + go(hix(B, cs), ujR1(B, a), ujR2(B, b)) + sPath(B, a, b, 1)
  return ( go(loy(lox(B, cs), B[3] // 2), a, ujS1(B, a)) +
           go(hix(B, cs), ujR1(B, a), ujR2(B, b)) +
           go(hiy(lox(B, cs), B[3] // 2), ujS2(B, b), b) )

def case3(go, B, a, b):
  r, m = r3h(B[3]), B[2] // 2
  return ( go(lox(loy(B, r), m), a, h3j1u(B, a)) +
           go(hiy(B, r), h3j1v(B, a), h3j2v(B, b)) +
           go(hix(loy(B, r), m), h3j2u(B, b), b) )

def stepB(go, B, a, b):
  if a[1] <= B[1] + 1 and b[1] <= B[1] + 1 and 2 * B[2] <= 3 * B[3]:
    return case3(go, B, a, b)
  return case1(go, B, a, b)

def stepF(go, B, a, b):
  if b[0] <= B[0] + 1:
    if 2 * B[2] <= 3 * B[3]:
      goT = lambda B1, a1, b1: [swap(p) for p in go(boxT(B1), swap(a1), swap(b1))]
      return [swap(p) for p in case3(goT, boxT(B), swap(a), swap(b))]
    return (case2a(go, B, a, b) if ok2a(B[2], B[3]) else case2b(go, B, a, b))
  if B[1] + B[3] <= a[1] + 2 and B[1] + B[3] <= b[1] + 2:
    f = reflY(B)
    return [f(p) for p in stepB(go, B, f(a), f(b))]
  return stepB(go, B, a, b)

def first(B, a, b):
  return a[0] <= B[0] + 1 and (not (b[0] <= B[0] + 1) or a[1] <= B[1] + 1)

def stepS(go, B, a, b):
  return (stepF(go, B, a, b) if first(B, a, b) else rev(stepF(go, B, b, a)))

def core(go, B, a, b):
  if B[2] <= 11:
    return leafPath(B, a, b)
  if B[0] + 1 < a[0] and B[0] + 1 < b[0]:
    f = refl(B)
    return [f(p) for p in stepS(go, B, f(a), f(b))]
  return stepS(go, B, a, b)

def solve(n, B, a, b):
  if n == 0:
    return [a]
  go = lambda B1, a1, b1: solve(n - 1, B1, a1, b1)
  if B[3] <= B[2]:
    return core(go, B, a, b)
  return [swap(p) for p in core(go, boxT(B), swap(a), swap(b))]

def stPath(B, a, b):
  return solve(B[2] + B[3], B, a, b)

# ---------------------------------------------------------------------------
# Frames and one-interior jobs (One.lean, General.lean leaves)

def ffr(B, k, sw, p):
  x = (sub(B[0] + B[2], p[0] + 1) if k[0] else sub(p[0], B[0]))
  y = (sub(B[1] + B[3], p[1] + 1) if k[1] else sub(p[1], B[1]))
  return ((y, x) if sw else (x, y))

def fto(B, k, sw, q):
  x = (q[1] if sw else q[0])
  y = (q[0] if sw else q[1])
  return ((sub(B[0] + B[2], x + 1) if k[0] else B[0] + x), (sub(B[1] + B[3], y + 1) if k[1] else B[1] + y))

def fU(B, sw): return (B[3] if sw else B[2])
def fV(B, sw): return (B[2] if sw else B[3])

def nearK(B, p):
  for k in CORNERS:
    if nearC(B, k, p):
      return k
  return None

def cGo(B, a, b):
  return (stPath(B, a, b) if inv1(B, a, b) else None)

def midOut(L):
  out = []
  for d in range(L + 1):
    out.append(sub(L // 2, d))
    out.append(L // 2 + d + 1)
  return out

def midROrd(L):
  return [c for c in midOut(L) if 4 <= c and c + 4 <= L and L <= 3 * c and 3 * c <= 2 * L]

def halfROrd(L):
  return [c for c in midOut(L) if 4 <= c and c + 4 <= L and L <= 4 * c and 4 * c <= 3 * L]

def midREvenOrd(L):
  M = midROrd(L)
  return [c for c in M if c % 2 == 0] + [c for c in M if c % 2 == 1]

def pickC(a, b, k):
  return (a if col(a) == k else b)

def sLeaf(U, V):
  return max(U, V) <= 7 or (max(U, V) <= 9 and min(U, V) <= 7)

def zLeaf(U, V):
  return max(U, V) <= 7 or (min(U, V) <= 7 and max(U, V) <= 8)

def key5(a, b):
  return ((a[0] * 32 + a[1]) * 32 + b[0]) * 32 + b[1]

def zPorts(opp, w, h, pi, x, bit):
  c1 = (1 - col(pi) if col(x) == col(pi) else bit)
  c2 = (1 - col(pi) if col(x) == col(pi) else sub(1, bit))
  return (pickC((sub(w, 1), 0), (sub(w, 1), 1), c1),
          (pickC((0, sub(h, 1)), (1, sub(h, 1)), c2) if opp else pickC((sub(w, 1), sub(h, 1)), (sub(w, 1), sub(h, 2)), c2)))

def zJ(t, pi, x, p1, p2):
  return [(pi, (p2 if t else p1)), ((p1 if t else p2), x)]

def zLeafT(opp, w, h, pi, x, p1, p2):
  e = lookup2(TAB['tabZo'] if opp else TAB['tabZs'], w * 32 + h, key5(pi, x))
  if e is None:
    return None
  if zPorts(opp, w, h, pi, x, e[0]) != (p1, p2):
    return None
  t = e[1]
  P1 = decode(e[2], pi, e[3])
  P2 = decode(sub(sub(w * h, e[2]), 2), (p1 if t else p2), e[4])
  return ((P1, P2, t) if coverB(boxO(w, h), zJ(t, pi, x, p1, p2), [P1, P2]) else None)

def look5(w, h, a, b):
  v = lookup2(TAB['tabG'], w * 32 + h, key5(a, b))
  if v is not None:
    return v[0]
  u = lookup2(TAB['tabT'], w * 32 + h, key5(a, b))
  return (None if u is None else u[0])

def leafRel(w, h, a, b):
  if a[1] * w + a[0] < b[1] * w + b[0]:
    return omap(look5(w, h, a, b), lambda m: decode(sub(w * h, 1), a, m))
  return omap(look5(w, h, b, a), lambda m: rev(decode(sub(w * h, 1), b, m)))

def leafCandG(B, a, b):
  if B[3] <= B[2]:
    f = tr((B[0], B[1]))
    return omap(leafRel(B[2], B[3], toO(B, a), toO(B, b)), lambda P: [f(p) for p in P])
  return omap(leafRel(B[3], B[2], swap(toO(B, a)), swap(toO(B, b))), lambda P: [(p[1] + B[0], p[0] + B[1]) for p in P])

def leafG(B, a, b):
  return omap(leafCandG(B, a, b), lambda P: (P if coverB(B, [(a, b)], [P]) else None))

def sValid(U, V, pi, x, s):
  k = s[0]
  if k == 'sep':
    _, c, j = s
    return ( c <= x[0] and shapeOK(box(0, 0, c, V)) and shapeOK(box(c, 0, sub(U, c), V)) and (c, j) != x and
             compat(box(0, 0, c, V), pi, (sub(c, 1), j)) and compat(box(c, 0, sub(U, c), V), (c, j), x) )
  if k == 'zoom':
    _, c, r = s
    return ( x[0] < c and x[1] < r and shapeOK(box(0, 0, c, r)) and shapeOK(box(c, 0, sub(U, c), V)) and
             shapeOK(box(0, r, c, sub(V, r))) and evenB(box(0, 0, c, r)) and
             (not evenB(boxO(U, V)) or (evenB(box(c, 0, sub(U, c), V)) and evenB(box(0, r, c, sub(V, r))))) and
             x not in [(sub(c, 1), 0), (sub(c, 1), 1), (0, sub(r, 1)), (1, sub(r, 1))] )
  if k == 'lsplit':
    _, c, r, a, b = s
    yb = sub(sub(V, 1), b)
    return ( x[0] < c and r <= x[1] and shapeOK(box(0, 0, c, r)) and shapeOK(box(c, 0, sub(U, c), V)) and
             shapeOK(box(0, r, c, sub(V, r))) and (sub(c, 1), yb) != x and
             compat(box(0, 0, c, r), pi, (sub(c, 1), a)) and compat(box(c, 0, sub(U, c), V), (c, a), (c, yb)) and
             compat(box(0, r, c, sub(V, r)), (sub(c, 1), yb), x) )
  _, c = s
  return ( x[0] < c and zLeaf(c, V) and shapeOK(box(0, 0, c, V)) and shapeOK(box(c, 0, sub(U, c), V)) and
           evenB(box(0, 0, c, V)) and (not evenB(boxO(U, V)) or evenB(box(c, 0, sub(U, c), V))) and
           x not in [(sub(c, 1), 0), (sub(c, 1), 1), (sub(c, 1), sub(V, 1)), (sub(c, 1), sub(V, 2))] )

def sepC(U, V, R):
  return [('sep', c, j) for c in R(U) for j in [0, 1, sub(V, 1), sub(V, 2)]]

def zoomCOrd(U, V):
  return [('zoom', c, r) for c in midROrd(U) for r in midROrd(V)]

def lsplitCOrd(U, V):
  return [('lsplit', c, r, a, b) for c in midREvenOrd(U) for r in midROrd(V) for (a, b) in [(0, 0), (0, 1), (1, 0), (1, 1)]]

def uturnC(U):
  return [('uturn', c) for c in range(U + 1) if 4 <= c]

def sCandsOrd(U, V):
  F = lambda L: [(False, s) for s in L]
  T = lambda L: [(True, s) for s in L]
  sepM_F, sepM_T = F(sepC(U, V, midROrd)), T(sepC(V, U, midROrd))
  z_F, z_T = F(zoomCOrd(U, V)), T(zoomCOrd(V, U))
  ls_F, ls_T = F(lsplitCOrd(U, V)), T(lsplitCOrd(V, U))
  u_F, u_T = F(uturnC(U)), T(uturnC(V))
  sepH_F, sepH_T = F(sepC(U, V, halfROrd)), T(sepC(V, U, halfROrd))
  if 2 * max(U, V) <= 3 * min(U, V):
    if U < V:
      return ls_F + ls_T + sepM_T + sepM_F + z_T + z_F + u_F + u_T + sepH_F + sepH_T
    return ls_T + ls_F + sepM_F + sepM_T + z_F + z_T + u_F + u_T + sepH_F + sepH_T
  if U < V:
    return sepM_T + sepM_F + z_T + z_F + ls_T + ls_F + u_T + u_F + sepH_T + sepH_F
  return sepM_F + sepM_T + z_F + z_T + ls_F + ls_T + u_F + u_T + sepH_F + sepH_T

def sPlan(U, V, pi, x):
  for os_ in sCandsOrd(U, V):
    ok = (sValid(V, U, swap(pi), swap(x), os_[1]) if os_[0] else sValid(U, V, pi, x, os_[1]))
    if ok:
      return os_
  return None

def zbG1(c, a):
  return pickC((c, 0), (c, 1), a)

def zbG2(U, V, c, a):
  return pickC((c, sub(V, 1)), (c, sub(V, 2)), (1 - a if evenB(box(c, 0, sub(U, c), V)) else a))

def zbH2(U, V, c, r, a):
  q = col((sub(c, 1), zbG2(U, V, c, a)[1]))
  return pickC((0, r), (1, r), (1 - q if evenB(box(0, r, c, sub(V, r))) else q))

def sZoomBit(goZ, U, V, pi, x, c, r, a):
  g1, g2, h2 = zbG1(c, a), zbG2(U, V, c, a), zbH2(U, V, c, r, a)
  PR = cGo(box(c, 0, sub(U, c), V), g1, g2)
  if PR is None:
    return None
  PT = cGo(box(0, r, c, sub(V, r)), (sub(c, 1), g2[1]), h2)
  if PT is None:
    return None
  return omap(goZ(box(0, 0, c, r), pi, x, (sub(c, 1), g1[1]), (h2[0], sub(r, 1))),
              lambda z: (z[0] + rev(PT) + rev(PR) + z[1] if z[2] else z[0] + PR + PT + z[1]))

def sUturnBit(U, V, pi, x, c, a):
  g1, g2 = zbG1(c, a), zbG2(U, V, c, a)
  PR = cGo(box(c, 0, sub(U, c), V), g1, g2)
  if PR is None:
    return None
  return omap(zLeafT(False, c, V, pi, x, (sub(c, 1), g1[1]), (sub(c, 1), g2[1])),
              lambda z: (z[0] + rev(PR) + z[1] if z[2] else z[0] + PR + z[1]))

def sRun(go, goZ, U, V, pi, x, s):
  k = s[0]
  if k == 'sep':
    _, c, j = s
    P = cGo(box(0, 0, c, V), pi, (sub(c, 1), j))
    if P is None:
      return None
    return omap(go(box(c, 0, sub(U, c), V), (c, j), x), lambda Q: P + Q)
  if k == 'zoom':
    _, c, r = s
    z = sZoomBit(goZ, U, V, pi, x, c, r, 0)
    return (z if z is not None else sZoomBit(goZ, U, V, pi, x, c, r, 1))
  if k == 'lsplit':
    _, c, r, a, b = s
    yb = sub(sub(V, 1), b)
    P1 = cGo(box(0, 0, c, r), pi, (sub(c, 1), a))
    if P1 is None:
      return None
    P2 = cGo(box(c, 0, sub(U, c), V), (c, a), (c, yb))
    if P2 is None:
      return None
    return omap(go(box(0, r, c, sub(V, r)), (sub(c, 1), yb), x), lambda P3: P1 + P2 + P3)
  _, c = s
  z = sUturnBit(U, V, pi, x, c, 0)
  return (z if z is not None else sUturnBit(U, V, pi, x, c, 1))

def sCan(go, goZ, U, V, pi, x):
  if sLeaf(U, V):
    return leafG(boxO(U, V), pi, x)
  p = sPlan(U, V, pi, x)
  if p is None:
    return None
  if not p[0]:
    return sRun(go, goZ, U, V, pi, x, p[1])
  return omap(sRun(go, goZ, V, U, swap(pi), swap(x), p[1]), lambda P: [swap(q) for q in P])

def sStep(go, goZ, B, pi, x):
  if not mem(B, x):
    return None
  if inv1(B, pi, x):
    return stPath(B, pi, x)
  k = nearK(B, pi)
  if k is None:
    return None
  return omap(sCan(go, goZ, B[2], B[3], ffr(B, k, False, pi), ffr(B, k, False, x)),
              lambda P: [fto(B, k, False, q) for q in P])

def zWide(U, V):
  return 3 * V < 2 * U or V < 8

def zValid(U, V, x, s):
  k = s[0]
  if k == 'hsplit':
    r = s[1]
    return not zWide(U, V) and r <= x[1] and evenB(box(0, 0, U, r)) and shapeOK(box(0, 0, U, r)) and shapeOK(box(0, r, U, sub(V, r)))
  if k == 'vsplit':
    c = s[1]
    return c <= x[0] and evenB(box(0, 0, c, V)) and shapeOK(box(0, 0, c, V)) and shapeOK(box(c, 0, sub(U, c), V))
  if k == 'zoom':
    _, c, r = s
    return ( not zWide(U, V) and x[0] < c and x[1] < r and shapeOK(box(0, 0, c, r)) and
             shapeOK(box(c, 0, sub(U, c), V)) and shapeOK(box(0, r, c, sub(V, r))) and evenB(box(0, 0, c, r)) and
             evenB(box(c, 0, sub(U, c), V)) and evenB(box(0, r, c, sub(V, r))) and
             x not in [(sub(c, 1), 0), (sub(c, 1), 1), (0, sub(r, 1)), (1, sub(r, 1))] )
  if k == 'vpeel':
    c = s[1]
    return ( x[0] < c and shapeOK(box(0, 0, c, V)) and shapeOK(box(c, 0, sub(U, c), V)) and
             evenB(box(0, 0, c, V)) and evenB(box(c, 0, sub(U, c), V)) and x not in [(sub(c, 1), 0), (sub(c, 1), 1)] )
  r = s[1]
  return ( not zWide(U, V) and x[1] < r and shapeOK(box(0, 0, U, r)) and shapeOK(box(0, r, U, sub(V, r))) and
           evenB(box(0, 0, U, r)) and evenB(box(0, r, U, sub(V, r))) and x not in [(0, sub(r, 1)), (1, sub(r, 1))] )

def zCandsOrd(U, V):
  return ( [('hsplit', r) for r in midROrd(V)] + [('vsplit', c) for c in midROrd(U)] +
           [('zoom', c, r) for c in midROrd(U) for r in midROrd(V)] +
           [('vpeel', c) for c in midROrd(U)] + [('hpeel', r) for r in midROrd(V)] )

def zPlan(U, V, x):
  for s in zCandsOrd(U, V):
    if zValid(U, V, x, s):
      return s
  return None

def zRun(go, goZ, U, V, pi, x, E1, E2, s):
  k = s[0]
  if k == 'hsplit':
    r = s[1]
    A = cGo(box(0, 0, U, r), pi, E1)
    if A is None:
      return None
    return omap(go(box(0, r, U, sub(V, r)), E2, x), lambda P: (A, P, False))
  if k == 'vsplit':
    c = s[1]
    A = cGo(box(0, 0, c, V), pi, E2)
    if A is None:
      return None
    return omap(go(box(c, 0, sub(U, c), V), E1, x), lambda P: (A, P, True))
  if k == 'zoom':
    _, c, r = s
    f1 = pickC((sub(c, 1), 0), (sub(c, 1), 1), col(E1))
    f2 = pickC((0, sub(r, 1)), (1, sub(r, 1)), col(E2))
    PR = cGo(box(c, 0, sub(U, c), V), (c, f1[1]), E1)
    if PR is None:
      return None
    PT = cGo(box(0, r, c, sub(V, r)), E2, (f2[0], r))
    if PT is None:
      return None
    return omap(goZ(box(0, 0, c, r), pi, x, f1, f2),
                lambda z: ((z[0] + rev(PT), rev(PR) + z[1], True) if z[2] else (z[0] + PR, PT + z[1], False)))
  if k == 'vpeel':
    c = s[1]
    f1 = pickC((sub(c, 1), 0), (sub(c, 1), 1), col(E1))
    PR = cGo(box(c, 0, sub(U, c), V), (c, f1[1]), E1)
    if PR is None:
      return None
    return omap(goZ(box(0, 0, c, V), pi, x, f1, E2),
                lambda z: ((z[0], rev(PR) + z[1], True) if z[2] else (z[0] + PR, z[1], False)))
  r = s[1]
  f2 = pickC((0, sub(r, 1)), (1, sub(r, 1)), col(E2))
  PT = cGo(box(0, r, U, sub(V, r)), E2, (f2[0], r))
  if PT is None:
    return None
  return omap(goZ(box(0, 0, U, r), pi, x, E1, f2),
              lambda z: ((z[0] + rev(PT), z[1], True) if z[2] else (z[0], PT + z[1], False)))

def zCan(go, goZ, U, V, pi, x, E1, E2):
  if zLeaf(U, V):
    return zLeafT(True, U, V, pi, x, E1, E2)
  s = zPlan(U, V, x)
  if s is None:
    return None
  return zRun(go, goZ, U, V, pi, x, E1, E2, s)

def zStep(go, goZ, Q, pi, x, e1, e2):
  if not (mem(Q, x) and mem(Q, e1) and mem(Q, e2)):
    return None
  k = nearK(Q, pi)
  if k is None:
    return None
  sw = Q[2] < Q[3]
  U, V = fU(Q, sw), fV(Q, sw)
  a, b = ffr(Q, k, sw, e1), ffr(Q, k, sw, e2)
  g = lambda P: [fto(Q, k, sw, q) for q in P]
  pi1, x1 = ffr(Q, k, sw, pi), ffr(Q, k, sw, x)
  if a[0] + 1 == U and a[1] <= 1 and b[1] + 1 == V and b[0] <= 1:
    return omap(zCan(go, goZ, U, V, pi1, x1, a, b), lambda z: (g(z[0]), g(z[1]), z[2]))
  if b[0] + 1 == U and b[1] <= 1 and a[1] + 1 == V and a[0] <= 1:
    return omap(zCan(go, goZ, U, V, pi1, x1, b, a), lambda z: (g(z[0]), g(z[1]), not z[2]))
  return None

def sGo(n):
  return lambda B, pi, x: (None if n == 0 else sStep(sGo(n - 1), zGo(n - 1), B, pi, x))

def zGo(n):
  return lambda Q, pi, x, e1, e2: (None if n == 0 else zStep(sGo(n - 1), zGo(n - 1), Q, pi, x, e1, e2))

def onePath(B, pi, x):
  return sGo(B[2] + B[3])(B, pi, x)

# ---------------------------------------------------------------------------
# Two-path jobs (Two.lean)

def cutsM(L):
  out = []
  for d in range(L + 1):
    for c in [sub(L // 2, d), L // 2 + d + 1]:
      if 4 <= c and c + 4 <= L and L <= 3 * c and 3 * c <= 2 * L:
        out.append(c)
  return out

def wB1(lp, V):
  return ((0, sub(V, 2)) if lp else (1, sub(V, 1)))

def trapAt(c, s, t):
  return adj(s, c) and adj(t, c)

def wInf(lp, U, V, s, t):
  S = [(1, 0), (0, 1), (2, 1), (1, 2)]
  return lp is False and U == 4 and V == 4 and s in S and t in S

def loEnd(lo, s, t):
  return (s if lo else t)

def wValid(lp, U, V, s, t, w):
  k = w[0]
  if k == 'sepx':
    c = w[1]
    lo = s[0] < c
    return ( (lo == (c <= t[0])) and shapeOK(box(0, 0, c, V)) and shapeOK(box(c, 0, sub(U, c), V)) and
             (evenB(box(0, 0, c, V)) or col(loEnd(lo, s, t)) == 0) and
             (evenB(box(c, 0, sub(U, c), V)) or col(loEnd(lo, t, s)) == c % 2) )
  if k == 'sepy':
    r = w[1]
    lo = s[1] < r
    return ( (lo == (r <= t[1])) and shapeOK(box(0, 0, U, r)) and shapeOK(box(0, r, U, sub(V, r))) and
             (evenB(box(0, 0, U, r)) or col(loEnd(lo, s, t)) == 0) and
             (evenB(box(0, r, U, sub(V, r))) or col(loEnd(lo, t, s)) == r % 2) )
  if k == 'peelx':
    c = w[1]
    if not ( ((c <= s[0]) == (c <= t[0])) and shapeOK(box(0, 0, c, V)) and shapeOK(box(c, 0, sub(U, c), V)) and
             evenB(box(0, 0, c, V)) and evenB(box(c, 0, sub(U, c), V)) ):
      return False
    if c <= s[0]:
      P = [(c, sub(V, 1)), (c, sub(V, 2))]
      return s not in P and t not in P and not trapAt((c, 0), s, t)
    P = [(sub(c, 1), 0), (sub(c, 1), 1)]
    return s not in P and t not in P and not trapAt((sub(c, 1), sub(V, 1)), s, t) and not wInf(lp, c, V, s, t)
  r = w[1]
  if not ( ((r <= s[1]) == (r <= t[1])) and shapeOK(box(0, 0, U, r)) and shapeOK(box(0, r, U, sub(V, r))) and
           evenB(box(0, 0, U, r)) and evenB(box(0, r, U, sub(V, r))) ):
    return False
  if r <= s[1]:
    P = [(sub(U, 1), r), (sub(U, 2), r)]
    return ( s not in P and t not in P and not trapAt((0, r), s, t) and
             (lp is not True or not wInf(False, U, sub(V, r), (sub(sub(U, 1), s[0]), sub(sub(V, 1), s[1])),
                                                         (sub(sub(U, 1), t[0]), sub(sub(V, 1), t[1])))) )
  P = [(0, sub(r, 1)), (1, sub(r, 1))]
  return s not in P and t not in P and not trapAt((sub(U, 1), sub(r, 1)), s, t) and not wInf(False, U, r, s, t)

def wYFirst(U, V, s, t):
  return 3 * V > 4 * U or (3 * U <= 4 * V and sub(s[1], t[1]) + sub(t[1], s[1]) > sub(s[0], t[0]) + sub(t[0], s[0]))

def wPlan(lp, U, V, s, t):
  sx = [('sepx', c) for c in cutsM(U)]
  sy = [('sepy', r) for r in cutsM(V)]
  px = [('peelx', c) for c in cutsM(U)]
  py = [('peely', r) for r in cutsM(V)]
  cand = (sy + sx + py + px if wYFirst(U, V, s, t) else sx + sy + px + py)
  for w in cand:
    if wValid(lp, U, V, s, t, w):
      return w
  return None

def wSmall(U, V):
  return min(U, V) <= 9 and max(U, V) <= 27

def wRow(lp, U, V, a, b):
  return lookup2(TAB['tabW'], (4096 if lp else 0) + U * 64 + V, key5(a, b))

def wChk(U, V, a, b, pa, pb, z):
  return (z if coverB(boxO(U, V), zJ(z[2], a, b, pa, pb), [z[0], z[1]]) else None)

def wTabE(U, V, a, b, pa, pb, e):
  # e = [bitA, bitB, flag, n1, m1, m2]
  return wChk(U, V, a, b, pa, pb, (decode(e[3], a, e[4]), decode(sub(sub(U * V, e[3]), 2), (pa if e[2] else pb), e[5]), e[2]))

def wTab1(lp, U, V, a, b, pa, pb):
  return omap(wRow(lp, U, V, a, b), lambda e: wTabE(U, V, a, b, pa, pb, e))

def wTabT(lp, U, V, s, t, pa, pb):
  if key5(t, s) < key5(s, t):
    return omap(wTab1(lp, U, V, t, s, pa, pb), lambda z: (rev(z[1]), rev(z[0]), not z[2]))
  return wTab1(lp, U, V, s, t, pa, pb)

def wGuard(lp, U, V, s, t, pa, pb):
  return ( mem(boxO(U, V), s) and mem(boxO(U, V), t) and pa in [(sub(U, 1), 0), (sub(U, 1), 1)] and
           pb in [(0, sub(V, 1)), wB1(lp, V)] )

def oneJob(B, p, e, toP):
  if not compat(B, p, e):
    return None
  return omap(onePath(B, p, e), lambda P: (rev(P) if toP else P))

def wBack(g, z):
  return ([g(q) for q in z[0]], [g(q) for q in z[1]], z[2])

def wRun(goW, lp, U, V, s, t, pa, pb, w):
  k = w[0]
  if k == 'sepx':
    c = w[1]
    if s[0] < c:
      P1 = oneJob(box(0, 0, c, V), pb, s, True)
      if P1 is None:
        return None
      return omap(oneJob(box(c, 0, sub(U, c), V), pa, t, False), lambda P2: (P1, P2, True))
    P1 = oneJob(box(c, 0, sub(U, c), V), pa, s, True)
    if P1 is None:
      return None
    return omap(oneJob(box(0, 0, c, V), pb, t, False), lambda P2: (P1, P2, False))
  if k == 'sepy':
    r = w[1]
    if s[1] < r:
      P1 = oneJob(box(0, 0, U, r), pa, s, True)
      if P1 is None:
        return None
      return omap(oneJob(box(0, r, U, sub(V, r)), pb, t, False), lambda P2: (P1, P2, False))
    P1 = oneJob(box(0, r, U, sub(V, r)), pb, s, True)
    if P1 is None:
      return None
    return omap(oneJob(box(0, 0, U, r), pa, t, False), lambda P2: (P1, P2, True))
  if k == 'peelx':
    c = w[1]
    if c <= s[0]:
      np_ = pickC((c, sub(V, 1)), (c, sub(V, 2)), col(pb))
      jc = (sub(c, 1), np_[1])
      PR = cGo(box(0, 0, c, V), pb, jc)
      if PR is None:
        return None
      def fin(z):
        z1 = wBack(tr((c, 0)), z)
        return ((z1[0] + rev(PR), z1[1], True) if z1[2] else (z1[0], PR + z1[1], False))
      return omap(goW(True, sub(U, c), V, (sub(s[0], c), s[1]), (sub(t[0], c), t[1]), (sub(sub(U, c), 1), pa[1]), (0, np_[1])), fin)
    np_ = pickC((sub(c, 1), 0), (sub(c, 1), 1), col(pa))
    jc = (c, np_[1])
    PR = cGo(box(c, 0, sub(U, c), V), pa, jc)
    if PR is None:
      return None
    return omap(goW(lp, c, V, s, t, np_, pb), lambda z: ((z[0], PR + z[1], True) if z[2] else (z[0] + rev(PR), z[1], False)))
  r = w[1]
  if r <= s[1]:
    np_ = pickC((sub(U, 1), r), (sub(U, 2), r), col(pa))
    jc = (np_[0], sub(r, 1))
    PR = cGo(box(0, 0, U, r), pa, jc)
    if PR is None:
      return None
    Q = box(0, r, U, sub(V, r))
    kk = (lp, lp)
    sw = not lp
    f = lambda p: ffr(Q, kk, sw, p)
    def fin(z):
      z1 = wBack(lambda q: fto(Q, kk, sw, q), z)
      return ((z1[0] + rev(PR), z1[1], False) if z1[2] else (z1[0], PR + z1[1], True))
    return omap(goW(not lp, fU(Q, sw), fV(Q, sw), f(s), f(t), f(pb), f(np_)), fin)
  np_ = pickC((0, sub(r, 1)), (1, sub(r, 1)), col(pb))
  jc = (np_[0], r)
  PR = cGo(box(0, r, U, sub(V, r)), pb, jc)
  if PR is None:
    return None
  return omap(goW(False, U, r, s, t, pa, np_), lambda z: ((z[0] + rev(PR), z[1], True) if z[2] else (z[0], PR + z[1], False)))

def wCan(goW, lp, U, V, s, t, pa, pb):
  if not wGuard(lp, U, V, s, t, pa, pb):
    return None
  z = (wTabT(lp, U, V, s, t, pa, pb) if wSmall(U, V) else None)
  if z is not None:
    return z
  if zLeaf(U, V):
    return None
  w = wPlan(lp, U, V, s, t)
  if w is None:
    return None
  return wRun(goW, lp, U, V, s, t, pa, pb, w)

def wGo(n):
  return lambda lp, U, V, s, t, pa, pb: (None if n == 0 else wCan(wGo(n - 1), lp, U, V, s, t, pa, pb))

# ---------------------------------------------------------------------------
# Both ends interior, one path (TwoT.lean)

def tSep(U, V, s, t, c, j):
  if s[0] < c and c <= t[0]:
    P1 = oneJob(box(0, 0, c, V), (sub(c, 1), j), s, True)
    if P1 is None:
      return None
    return omap(oneJob(box(c, 0, sub(U, c), V), (c, j), t, False), lambda P2: P1 + P2)
  if t[0] < c and c <= s[0]:
    P1 = oneJob(box(c, 0, sub(U, c), V), (c, j), s, True)
    if P1 is None:
      return None
    return omap(oneJob(box(0, 0, c, V), (sub(c, 1), j), t, False), lambda P2: P1 + P2)
  return None

def tZoom(n, U, V, s, t, c, r, sp, a):
  if not (s[0] < c and s[1] < r and t[0] < c and t[1] < r):
    return None
  if sp is False:
    R1 = box(c, 0, sub(U, c), V)
    R2 = box(0, r, c, sub(V, r))
    pa = pickC((sub(c, 1), 0), (sub(c, 1), 1), (0 if a else 1))
    j1 = (c, pa[1])
    g = pickC((c, sub(V, 1)), (c, sub(V, 2)), (1 - col(j1) if evenB(R1) else col(j1)))
    h1 = (sub(c, 1), g[1])
    j2 = pickC((0, r), (1, r), (1 - col(h1) if evenB(R2) else col(h1)))
    pb = (j2[0], sub(r, 1))
    P1 = cGo(R1, j1, g)
    if P1 is None:
      return None
    P2 = cGo(R2, h1, j2)
    if P2 is None:
      return None
    return omap(wGo(n)(False, c, r, s, t, pa, pb),
                lambda z: (z[0] + rev(P2) + rev(P1) + z[1] if z[2] else z[0] + P1 + P2 + z[1]))
  R1 = box(0, r, U, sub(V, r))
  R2 = box(c, 0, sub(U, c), r)
  pb = pickC((0, sub(r, 1)), (1, sub(r, 1)), (0 if a else 1))
  j1 = (pb[0], r)
  g = pickC((sub(U, 1), r), (sub(U, 2), r), (1 - col(j1) if evenB(R1) else col(j1)))
  h1 = (g[0], sub(r, 1))
  j2 = pickC((c, 0), (c, 1), (1 - col(h1) if evenB(R2) else col(h1)))
  pa = (sub(c, 1), j2[1])
  P1 = cGo(R1, j1, g)
  if P1 is None:
    return None
  P2 = cGo(R2, h1, j2)
  if P2 is None:
    return None
  return omap(wGo(n)(False, c, r, s, t, pa, pb),
              lambda z: (z[0] + P1 + P2 + z[1] if z[2] else z[0] + rev(P2) + rev(P1) + z[1]))

def tUturn(U, V, s, t, c, r, a):
  if not (c <= s[0] and c <= t[0]):
    return None
  Rs = box(0, 0, c, V)
  m0 = pickC((c, 0), (c, 1), (0 if a else 1))
  k0 = (sub(c, 1), m0[1])
  k1 = pickC((sub(c, 1), sub(V, 1)), (sub(c, 1), sub(V, 2)), (1 - col(k0) if evenB(Rs) else col(k0)))
  m1 = (c, k1[1])
  B0 = box(c, 0, sub(U, c), r)
  B1 = box(c, r, sub(U, c), sub(V, r))
  PC = cGo(Rs, k0, k1)
  if PC is None:
    return None
  if s[1] < r and r <= t[1]:
    P0 = oneJob(B0, m0, s, True)
    if P0 is None:
      return None
    return omap(oneJob(B1, m1, t, False), lambda P1: P0 + PC + P1)
  if t[1] < r and r <= s[1]:
    P1 = oneJob(B1, m1, s, True)
    if P1 is None:
      return None
    return omap(oneJob(B0, m0, t, False), lambda P0: P1 + rev(PC) + P0)
  return None

def tRun(n, U, V, s, t, st):
  k, sw = st[1], st[2]
  B = boxO(U, V)
  s1, t1 = ffr(B, k, sw, s), ffr(B, k, sw, t)
  U1, V1 = fU(B, sw), fV(B, sw)
  if   st[0] == 'sep':  res = tSep(U1, V1, s1, t1, st[3], st[4])
  elif st[0] == 'zoom': res = tZoom(n, U1, V1, s1, t1, st[3], st[4], st[5], st[6])
  else:                 res = tUturn(U1, V1, s1, t1, st[3], st[4], st[5])
  return omap(res, lambda P: [fto(B, k, sw, q) for q in P])

def tCutsOrd(L):
  return [c for c in midOut(L) if 4 <= c and c + 4 <= L]

def tCutsCenterGood(L, W):
  return [c for c in midOut(L)
          if 4 <= c and c + 4 <= L and 3 * L <= 8 * c and 8 * c <= 5 * L
          and shapeOK(box(0, 0, c, W)) and shapeOK(box(0, 0, sub(L, c), W))]

def tCutsOtherGood(L, W):
  return [c for c in midOut(L)
          if 4 <= c and c + 4 <= L and not (3 * L <= 8 * c and 8 * c <= 5 * L)
          and shapeOK(box(0, 0, c, W)) and shapeOK(box(0, 0, sub(L, c), W))]

def tCutsThin(L, W):
  return [c for c in midOut(L)
          if 4 <= c and c + 4 <= L
          and not (shapeOK(box(0, 0, c, W)) and shapeOK(box(0, 0, sub(L, c), W)))]

# The candidate steps in the order of `tCandsOrd`, generated lazily:
# ('sep', k, sw, c, j), ('zoom', k, sw, c, r, sp, a), ('uturn', k, sw, c, r, a).
#
def tCandsOrd(U, V, s, t):
  Ls = lambda sw: (V if sw else U)
  Ws = lambda sw: (U if sw else V)
  if   3 * U > 4 * V: swOrder = [False, True]
  elif 3 * V > 4 * U: swOrder = [True, False]
  elif sub(s[1], t[1]) + sub(t[1], s[1]) > sub(s[0], t[0]) + sub(t[0], s[0]): swOrder = [True, False]
  else:               swOrder = [False, True]
  spOrder = ([False, True] if V <= U else [True, False])
  def jOrder(sw):
    W = Ws(sw)
    pSum = (s[0] + t[0] if sw else s[1] + t[1])
    return ([sub(W, 1), sub(W, 2), 0, 1] if pSum < W else [0, 1, sub(W, 1), sub(W, 2)])
  for sw in swOrder:
    for c in tCutsCenterGood(Ls(sw), Ws(sw)):
      for j in jOrder(sw):
        yield ('sep', (False, False), sw, c, j)
  for k in CORNERS:
    for c in midROrd(U):
      for r in midROrd(V):
        if not shapeOK(box(0, 0, c, r)):
          continue
        for sp in spOrder:
          for a in [False, True]:
            yield ('zoom', k, False, c, r, sp, a)
  for sw in swOrder:
    for c in tCutsOtherGood(Ls(sw), Ws(sw)):
      for j in jOrder(sw):
        yield ('sep', (False, False), sw, c, j)
  for k in CORNERS:
    for c in tCutsOrd(U):
      for r in tCutsOrd(V):
        for sp in spOrder:
          for a in [False, True]:
            yield ('zoom', k, False, c, r, sp, a)
  for sw in swOrder:
    for c in tCutsThin(Ls(sw), Ws(sw)):
      for j in jOrder(sw):
        yield ('sep', (False, False), sw, c, j)
  for sw in swOrder:
    for k in CORNERS:
      for c in tCutsOrd(Ls(sw)):
        for r in tCutsOrd(Ws(sw)):
          for a in [False, True]:
            yield ('uturn', k, sw, c, r, a)

def tCan(U, V, s, t):
  if not (mem(boxO(U, V), s) and mem(boxO(U, V), t)):
    return None
  for st in tCandsOrd(U, V, s, t):
    r = tRun(U + V + 1, U, V, s, t, st)
    if r is not None:
      return r
  return None

# ---------------------------------------------------------------------------
# IPS paths (GridHam package, IPSCompute.lean)

def primeLookup(w, h, s, t):
  m = TAB['prime'].get((w, h))
  if m is None:
    return []
  return m.get((s[0], s[1], t[0], t[1]), [])

def notPrime(w, h):
  return not ((w <= 3 and h <= 3) or (w == 4 and h == 4) or (w == 4 and h == 5) or (w == 5 and h == 4))

def rChoice(sx, sy, h):
  if (sx + sy) % 2 == 0:
    return 0
  return (3 if (sx == 0 and sy == 1 and 1 < sub(h, 1)) else 1)

# `colSeg c lo k`: column c from row lo + k down to row lo.
#
def colSeg(c, lo, k):
  return [(c, lo + i) for i in range(k, -1, -1)]

def rightDetour(w, h, y):
  return colSeg(w, 0, y) + rev(colSeg(w + 1, 0, sub(h, 1))) + colSeg(w, y + 1, sub(sub(h, 1), y + 1))

def findColEdge(X, p):
  for i in range(len(p) - 1):
    if p[i][0] == X and p[i + 1][0] == X:
      return (p[:i], p[i], p[i + 1], p[i + 2:])
  return None

def stripRightP(w, h, p):
  r = findColEdge(sub(w, 3), p)
  if r is None:
    return p
  l1, a, b, l2 = r
  if b[1] == a[1] + 1:
    return l1 + [a] + rightDetour(sub(w, 2), h, a[1]) + [b] + l2
  return rev(rev(l2) + [b] + rightDetour(sub(w, 2), h, b[1]) + [a] + rev(l1))

def reflectX(w):
  return lambda v: (sub(sub(w, 1), v[0]), v[1])

def stripLeftP(w, h, p):
  f, g = reflectX(sub(w, 2)), reflectX(w)
  return [g(v) for v in stripRightP(w, h, [f(v) for v in p])]

def ipsNorm(sol, w, h, s, t):
  if not notPrime(w, h):
    return primeLookup(w, h, s, t)
  if 2 <= s[0]:
    return stripLeftP(w, h, sol(sub(w, 2), h, (sub(s[0], 2), s[1]), (sub(t[0], 2), t[1])))
  if t[0] + 2 < w:
    return stripRightP(w, h, sol(sub(w, 2), h, s, t))
  r = rChoice(s[0], s[1], h)
  return sol(2, h, s, (1, r)) + [(v[0] + 2, v[1]) for v in sol(sub(w, 2), h, (0, r), (sub(t[0], 2), t[1]))]

def ipsSolve(n, w, h, s, t):
  if n == 0:
    return []
  sol = lambda w1, h1, s1, t1: ipsSolve(n - 1, w1, h1, s1, t1)
  if h <= w:
    return (ipsNorm(sol, w, h, s, t) if s[0] <= t[0] else rev(ipsNorm(sol, w, h, t, s)))
  S, T = swap(s), swap(t)
  P = (ipsNorm(sol, h, w, S, T) if S[0] <= T[0] else rev(ipsNorm(sol, h, w, T, S)))
  return [swap(v) for v in P]

def ipsPath(w, h, s, t):
  return ipsSolve(w + h, w, h, s, t)

def ipsBox(B, s, t):
  f = tr((B[0], B[1]))
  return [f(v) for v in ipsPath(B[2], B[3], (sub(s[0], B[0]), sub(s[1], B[1])), (sub(t[0], B[0]), sub(t[1], B[1])))]

# Acceptability (GridHam Defs.lean): colours, and the forbidden cases of
# Itai, Papadimitriou and Szwarcfiter for a side of at most 3.
#
def ipsAcceptable(w, h, s, t):
  par = lambda v: (v[0] + v[1]) % 2
  cc = ((par(s) == 0 and par(t) == 0) if (w * h) % 2 == 1 else (par(s) != par(t)))
  corner = lambda v: v in [(0, 0), (sub(w, 1), 0), (0, sub(h, 1)), (sub(w, 1), sub(h, 1))]
  forb = False
  if w == 1 or h == 1:
    isW = (w == 1)
    bound = (h if isW else w)
    far = ((0, sub(bound, 1)) if isW else (sub(bound, 1), 0))
    forb = not ((s == (0, 0) and t == far) or (s == far and t == (0, 0)))
  elif w == 2 or h == 2:
    forb = not corner(s) and not corner(t) and ((w == 2 and s[1] == t[1]) or (h == 2 and s[0] == t[0]))
  elif w == 3 or h == 3:
    isW = (w == 3)
    oppDim = (h if isW else w)
    if oppDim % 2 == 0 and par(s) != par(t):
      c0, c1 = ((s[1], t[1]) if isW else (s[0], t[0]))
      oppCoord = (s[0] if isW else s[1])
      isGreater = c1 < c0
      distance = (c0 - c1 if isGreater else c1 - c0)
      distSat = (distance > 0 if oppCoord == 1 else distance > 1)
      forb = distSat and ((isGreater and par(s) != 1) or (not isGreater and par(s) != 0))
  return cc and not forb

# ---------------------------------------------------------------------------
# The rules' path (Path.lean)

def stgRules(B, s, t):
  if inv1(B, s, t):
    return stPath(B, s, t)
  if nearK(B, s) is not None:
    return onePath(B, s, t)
  if nearK(B, t) is not None:
    return omap(onePath(B, t, s), rev)
  f = tr((B[0], B[1]))
  return omap(tCan(B[2], B[3], (sub(s[0], B[0]), sub(s[1], B[1])), (sub(t[0], B[0]), sub(t[1], B[1]))),
              lambda P: [f(p) for p in P])

def stgPath(B, s, t):
  P = stgRules(B, s, t)
  return (P if P is not None else ipsBox(B, s, t))

# ---------------------------------------------------------------------------
# Long boxes (Long.lean)

def lsw(B):
  return B[3] < B[2]

def clampN(v, lo, hi):
  return max(lo, min(v, hi))

def abL(U):
  return max(8, (U + 2) // 3)

def needC(L, a):
  return (1 - col(a) if evenB(L) else (L[0] + L[1]) % 2)

def lcCan(go, U, V, a, b):
  if V <= b[1] + 2:
    m = (sub(V // 2, (V // 2) % 2) if U % 2 == 1 else V // 2)
    L = box(0, 0, U, m)
    jx = (0 if b[0] <= 1 else sub(U, 2))
    j = pickC((jx, sub(m, 1)), (jx + 1, sub(m, 1)), needC(L, a))
    P1 = go(L, a, j)
    if P1 is None:
      return None
    return omap(go(box(0, m, U, sub(V, m)), (j[0], m), b), lambda P2: P1 + P2)
  c = (sub(U // 2, (U // 2) % 2) if V % 2 == 1 else U // 2)
  L = box(0, 0, c, V)
  j = pickC((sub(c, 1), sub(V, 1)), (sub(c, 1), sub(V, 2)), needC(L, a))
  P1 = go(L, a, j)
  if P1 is None:
    return None
  return omap(go(box(c, 0, sub(U, c), V), (c, j[1]), b), lambda P2: P1 + P2)

def lcGo(n, B, a, b):
  if n == 0:
    return None
  if inv1(B, a, b):
    return stPath(B, a, b)
  if shapeOK(B):
    return None
  k, kb = nearK(B, a), nearK(B, b)
  if k is None or kb is None:
    return None
  sw = lsw(B)
  return omap(lcCan(lambda B1, a1, b1: lcGo(n - 1, B1, a1, b1), fU(B, sw), fV(B, sw), ffr(B, k, sw, a), ffr(B, k, sw, b)),
              lambda P: [fto(B, k, sw, q) for q in P])

def wAt(n, M, k, sw, lp, s, t, pa, pb):
  if not (mem(M, s) and mem(M, t) and mem(M, pa) and mem(M, pb)):
    return None
  f = lambda p: ffr(M, k, sw, p)
  return omap(wGo(n)(lp, fU(M, sw), fV(M, sw), f(s), f(t), f(pa), f(pb)), lambda z: wBack(lambda q: fto(M, k, sw, q), z))

def ringJoin(z, Q):
  return (z[0] + rev(Q) + z[1] if z[2] else z[0] + Q + z[1])

def ringO(n, W, ws, y0, H, V, s, t):
  M = box(0, y0, W, H)
  S = box(W, y0, ws, sub(V, y0))
  A = box(0, y0 + H, W, sub(sub(V, y0), H))
  if not (4 <= W and 4 <= ws and 4 <= H and y0 + H + 4 <= V and shapeOK(M) and evenB(M)):
    return None
  def with_pa(pa):
    def with_pb(pb):
      z = wAt(W + H + 1, M, (False, False), False, False, s, t, pa, pb)
      if z is None:
        return None
      def with_ry(ry):
        PS = lcGo(n, S, (W, pa[1]), (W, ry))
        if PS is None:
          return None
        return omap(lcGo(n, A, (sub(W, 1), ry), (pb[0], y0 + H)), lambda PA: ringJoin(z, PS + PA))
      return find_some([sub(V, 1), sub(V, 2)], with_ry)
    return find_some([(0, sub(y0 + H, 1)), (1, sub(y0 + H, 1))], with_pb)
  return find_some([(sub(W, 1), y0), (sub(W, 1), y0 + 1)], with_pa)

def ringP(n, W, ws, a, H, V, s, t):
  M = box(0, a, W, H)
  D = box(0, 0, W, a)
  S = box(W, 0, ws, V)
  A = box(0, a + H, W, sub(sub(V, a), H))
  if not (4 <= W and 4 <= ws and 4 <= a and 4 <= H and a + H + 4 <= V and shapeOK(M) and evenB(M)):
    return None
  def with_pa(pa):
    def with_pb(pb):
      z = wAt(W + H + 1, M, (True, False), True, True, s, t, pa, pb)
      if z is None:
        return None
      def with_dy(dy):
        def with_sy(sy):
          PD = lcGo(n, D, (pb[0], sub(a, 1)), (sub(W, 1), dy))
          if PD is None:
            return None
          PS = lcGo(n, S, (W, dy), (W, sy))
          if PS is None:
            return None
          return omap(lcGo(n, A, (sub(W, 1), sy), (pa[0], a + H)), lambda PA: ringJoin(z, rev(PA) + rev(PS) + rev(PD)))
        return find_some([sub(V, 1), sub(V, 2)], with_sy)
      return find_some([0, 1], with_dy)
    return find_some([(0, a), (1, a)], with_pb)
  return find_some([(sub(W, 1), sub(a + H, 1)), (sub(W, 2), sub(a + H, 1))], with_pa)

def wsL(U):
  return [U // 2, U // 2 + 1, max(4, U // 4), max(4, U // 4) + 1]

def lsCan(lc, ls, n, U, V, p, x):
  O = boxO(U, V)
  mir = lambda q: ffr(O, (True, False), False, q)
  if not (mem(O, p) and mem(O, x)):
    return None
  # 1. x next to a corner: a corner job
  #
  r = (lc(O, p, x) if nearK(O, x) is not None else None)
  if r is not None:
    return r
  # 2. a top part with x, a corner job below
  #
  def step2(ht):
    if not (abL(U) <= sub(V, ht) and ht + 4 <= V and sub(V, ht) <= x[1] and ht <= 3 * U):
      return None
    m = sub(V, ht)
    L = box(0, 0, U, m)
    j = pickC((sub(U, 1), sub(m, 1)), (sub(U, 2), sub(m, 1)), needC(L, p))
    P1 = lc(L, p, j)
    if P1 is None:
      return None
    return omap(onePath(box(0, m, U, ht), (j[0], m), x), lambda P2: P1 + P2)
  r = find_some([3 * U, sub(3 * U, 1), sub(V, abL(U)), sub(sub(V, abL(U)), 1)], step2)
  if r is not None:
    return r
  # 3. a ring with p in the two-path box
  #
  def step3(ws):
    def with_dh(dh):
      H = max(x[1] + 1, sub(U, ws)) + dh
      if x[0] + ws < U and H <= 3 * sub(U, ws) and H + abL(U) <= V:
        return ringO(n, sub(U, ws), ws, 0, H, V, p, x)
      return None
    return find_some([0, 1], with_dh)
  r = find_some(wsL(U), step3)
  if r is not None:
    return r
  # 4. a ring with a corner job below the two-path box, the strip away from x
  #
  m = (U // 2 <= x[0])
  p1 = (mir(p) if m else p)
  x1 = (mir(x) if m else x)
  amin = max(8, (U + 2) // 3)
  def step4(ws):
    def with_dh(dh):
      def with_da(da):
        H = sub(U, ws) + dh
        a = clampN(sub(x1[1], H // 2), amin, sub(sub(V, 4), H)) + da
        if not (a <= x1[1] and x1[1] < a + H and a + H + abL(U) <= V):
          return None
        def with_ex(ex):
          P0 = lc(box(0, 0, U, a), p1, (ex, sub(a, 1)))
          if P0 is None:
            return None
          return omap(ringO(n, sub(U, ws), ws, a, H, V, (ex, a), x1), lambda P1: P0 + P1)
        return find_some([0, 1], with_ex)
      return find_some([0, 1], with_da)
    return find_some([0, 1], with_dh)
  r = omap(find_some(wsL(U), step4), lambda P: ([mir(q) for q in P] if m else P))
  if r is not None:
    return r
  # 5. a column split: a corner job up the left column, a one-interior job down the right
  #
  def step5(c):
    if not (c <= x[0] and 4 <= c and c + 4 <= U):
      return None
    L = box(0, 0, c, V)
    j = pickC((sub(c, 1), sub(V, 1)), (sub(c, 1), sub(V, 2)), needC(L, p))
    P1 = lc(L, p, j)
    if P1 is None:
      return None
    return omap(ls(box(c, 0, sub(U, c), V), (c, j[1]), x), lambda P2: P1 + P2)
  return find_some([U // 2, U // 2 + 1, sub(U // 2, 1)], step5)

# `lsGo n` is `lsGoW n B p x True` (column split into `lsGo1 (n - 1)`);
# `lsGo1 n` (no column split) is `lsGoW n B p x False`.
#
def lsGoW(n, B, p, x, inner):
  if n == 0:
    return None
  if shapeOK(B):
    return onePath(B, p, x)
  if not mem(B, x):
    return None
  k = nearK(B, p)
  if k is None:
    return None
  sw = lsw(B)
  lc = lambda B1, a1, b1: lcGo(n, B1, a1, b1)
  ls = ((lambda B1, p1, x1: lsGoW(n - 1, B1, p1, x1, False)) if inner else (lambda B1, p1, x1: None))
  return omap(lsCan(lc, ls, n, fU(B, sw), fV(B, sw), ffr(B, k, sw, p), ffr(B, k, sw, x)),
              lambda P: [fto(B, k, sw, q) for q in P])

def lsGo(n, B, p, x):
  return lsGoW(n, B, p, x, True)

def ltSplit(n, U, V, s, t):
  lo = (s if s[1] <= t[1] else t)
  hi = (t if s[1] <= t[1] else s)
  m0 = clampN(V // 2, lo[1] + 1, hi[1])
  def with_m(m):
    if not (lo[1] < m and m <= hi[1] and abL(U) <= m and abL(U) <= sub(V, m)):
      return None
    L = box(0, 0, U, m)
    def with_jx(jx):
      j = pickC((jx, sub(m, 1)), (jx + 1, sub(m, 1)), needC(L, lo))
      P1 = lsGo(n, L, j, lo)
      if P1 is None:
        return None
      return omap(lsGo(n, box(0, m, U, sub(V, m)), (j[0], m), hi), lambda P2: rev(P1) + P2)
    return find_some([0, sub(U, 2)], with_jx)
  r = find_some([m0, m0 + 1, sub(m0, 1)], with_m)
  return omap(r, lambda P: (P if s[1] <= t[1] else rev(P)))

def bandCan(n, U, V, s, t):
  l = min(s[1], t[1])
  h = max(s[1], t[1])
  ab = max(8, (U + 2) // 3)
  H0 = max(4, (max(h + 1, U // 3) if l <= ab else max(h - l + 1, U // 3)))
  def with_dh(dh):
    def with_da(da):
      H = H0 + dh
      a = (0 if l <= ab else clampN(sub(l, sub(H, h - l + 1) // 2), ab, sub(sub(V, 4), H)) + da)
      if (a == 0 and da == 1) or l < a or a + H <= h or V < a + H + abL(U):
        return None
      cw = max(4, (H + 2) // 3)
      bb = a + H
      def with_d1(d1):
        def with_d2(d2):
          c1 = max(max(s[0] + 1, cw), min(U // 3, sub(t[0], cw))) + d1
          if a == 0:
            if d2 == 1 or t[0] < c1 or U < c1 + 4 or not shapeOK(box(0, 0, c1, H)) or not shapeOK(box(c1, 0, sub(U, c1), H)):
              return None
            def with_u(u):
              def with_v(v):
                P1 = onePath(box(0, 0, c1, H), (u, sub(H, 1)), s)
                if P1 is None:
                  return None
                P2 = lcGo(n, box(0, H, U, sub(V, H)), (u, H), (sub(sub(U, 1), v), H))
                if P2 is None:
                  return None
                return omap(onePath(box(c1, 0, sub(U, c1), H), (sub(sub(U, 1), v), sub(H, 1)), t), lambda P3: rev(P1) + P2 + P3)
              return find_some([0, 1], with_v)
            return find_some([0, 1], with_u)
          c2 = sub(min(min(t[0], sub(U, cw)), max(sub(U, U // 3), c1 + cw)), d2)
          if ( c2 < c1 + cw or t[0] < c2 or not shapeOK(box(0, a, c1, H)) or not shapeOK(box(c1, a, sub(c2, c1), H)) or
               not shapeOK(box(c2, a, sub(U, c2), H)) ):
            return None
          def with_u(u):
            def with_v(v):
              def with_z(z):
                def with_y(y):
                  P1 = onePath(box(0, a, c1, H), (u, sub(bb, 1)), s)
                  if P1 is None:
                    return None
                  P2 = lsGo(n, box(0, bb, U, sub(V, bb)), (u, bb), (sub(sub(c2, 1), v), bb))
                  if P2 is None:
                    return None
                  P3 = cGo(box(c1, a, sub(c2, c1), H), (sub(sub(c2, 1), v), sub(bb, 1)), (c1 + z, a))
                  if P3 is None:
                    return None
                  P4 = lsGo(n, box(0, 0, U, a), (sub(sub(U, 1), y), sub(a, 1)), (c1 + z, sub(a, 1)))
                  if P4 is None:
                    return None
                  return omap(onePath(box(c2, a, sub(U, c2), H), (sub(sub(U, 1), y), a), t),
                              lambda P5: rev(P1) + P2 + P3 + rev(P4) + P5)
                return find_some([0, 1], with_y)
              return find_some([0, 1], with_z)
            return find_some([0, 1], with_v)
          return find_some([0, 1], with_u)
        return find_some([0, 1], with_d2)
      return find_some([0, 1], with_d1)
    return find_some([0, 1], with_da)
  return find_some([0, 1], with_dh)

def ringCan(n, U, V, s, t):
  l = min(s[1], t[1])
  h = max(s[1], t[1])
  def with_ws(ws):
    W = sub(U, ws)
    if W <= s[0] or W <= t[0]:
      return None
    def ring_o(dh):
      H = max(h + 1, W) + dh
      return (ringO(n, W, ws, 0, H, V, s, t) if (H <= 3 * W and H + abL(U) <= V) else None)
    r = find_some([0, 1], ring_o)
    if r is not None:
      return r
    def ring_p(dh):
      def with_da(da):
        H = max(h - l + 2, W) + dh
        a1 = clampN(sub(l, sub(H, h - l + 1) // 2), 8, sub(sub(V, 4), H))
        a2 = (sub(l, 1) if (l <= a1 and 9 <= l) else a1)
        a = sub(a2, da)
        if H <= 3 * W and max(8, U // 6) <= a and a <= l and h < a + H and a + H + abL(U) <= V:
          return ringP(n, W, ws, a, H, V, s, t)
        return None
      return find_some([0, 1], with_da)
    return find_some([0, 1], ring_p)
  return find_some(wsL(U), with_ws)

def ltCan(n, U, V, s, t):
  O = boxO(U, V)
  my = lambda q: ffr(O, (False, True), False, q)
  mx = lambda q: ffr(O, (True, False), False, q)
  if not (mem(O, s) and mem(O, t)):
    return None
  r = ltSplit(n, U, V, s, t)
  if r is not None:
    return r
  def with_fl(fl):
    f1 = (my(s) if fl else s)
    f2 = (my(t) if fl else t)
    back = lambda P: ([my(q) for q in P] if fl else P)
    b = None
    if   f1[0] < f2[0]: b = bandCan(n, U, V, f1, f2)
    elif f2[0] < f1[0]: b = omap(bandCan(n, U, V, f2, f1), rev)
    b = omap(b, back)
    if b is not None:
      return b
    g = find_some([False, True], lambda sd: (omap(ringCan(n, U, V, mx(f1), mx(f2)), lambda P: [mx(q) for q in P]) if sd
                                             else ringCan(n, U, V, f1, f2)))
    return omap(g, back)
  return find_some([False, True], with_fl)

def ltGo(B, s, t):
  sw = lsw(B)
  k = (False, False)
  if not (mem(B, s) and mem(B, t)):
    return None
  return omap(ltCan(B[2] + B[3] + 1, fU(B, sw), fV(B, sw), ffr(B, k, sw, s), ffr(B, k, sw, t)),
              lambda P: [fto(B, k, sw, q) for q in P])

def longPath(B, s, t):
  if nearK(B, s) is not None:
    return lsGo(B[2] + B[3] + 1, B, s, t)
  if nearK(B, t) is not None:
    return omap(lsGo(B[2] + B[3] + 1, B, t, s), rev)
  return ltGo(B, s, t)

# ---------------------------------------------------------------------------
# Narrow long boxes (Narrow.lean)

def spliceAt(c, c1, Q, L):
  for i in range(len(L) - 1):
    x, y = L[i], L[i + 1]
    if   x == c and y == c1: return L[:i] + [c] + Q + [c1] + L[i + 2:]
    elif x == c1 and y == c: return L[:i] + [c1] + rev(Q) + [c] + L[i + 2:]
  return L

def minExcH(U):
  m = max(4, (U + 2) // 3)
  return m + m % 2

def singleMax(U):
  return min(3 * U, max(2 * minExcH(U), U + U // 2))

def excTileGo(fuel, U, H):
  if fuel == 0:
    return []
  if H <= singleMax(U):
    P = onePath(boxO(U, H), (0, 0), (1, 0))
    return ([] if P is None else P)
  h0 = U + U % 2
  h1 = (sub(H // 2, (H // 2) % 2) if sub(H, h0) < minExcH(U) else h0)
  Pbot = onePath(boxO(U, h1), (0, 0), (1, 0))
  Pbot0 = ([] if Pbot is None else Pbot)
  Btop = box(0, h1, U, sub(H, h1))
  Ptop = [fto(Btop, (True, False), False, q) for q in excTileGo(fuel - 1, U, sub(H, h1))]
  return spliceAt((sub(U, 1), sub(h1, 1)), (sub(U, 2), sub(h1, 1)), Ptop, Pbot0)

def excTile(U, H):
  return excTileGo(H, U, H)

def ny0(U, s):
  return (sub(sub(s[1], 4), sub(s[1], 4) % 2) if minExcH(U) + 4 <= s[1] else 0)

def ny1(U, V, t):
  return (t[1] + 5 + sub(V, t[1] + 5) % 2 if t[1] + 5 + minExcH(U) <= V else V)

def na(U, s):
  return s[1] + 4 + sub(s[1] + 4, ny0(U, s)) % 2

def nb(U, s, t):
  return sub(sub(t[1], 3), sub(sub(t[1], 3), na(U, s)) % 2)

def nE(U, s):
  return pickC((0, sub(na(U, s), 1)), (1, sub(na(U, s), 1)), 1 - col(s))

def nF(U, s, t):
  return pickC((sub(U, 1), sub(nb(U, s, t), 1)), (sub(U, 2), sub(nb(U, s, t), 1)), 1 - col((nE(U, s)[0], na(U, s))))

def nCore(U, V, s, t):
  if sub(t[1], s[1]) <= 12:
    return stgPath(box(0, ny0(U, s), U, sub(ny1(U, V, t), ny0(U, s))), s, t)
  L = lcGo(U + V + 1, box(0, na(U, s), U, sub(nb(U, s, t), na(U, s))), (nE(U, s)[0], na(U, s)), nF(U, s, t))
  return ( stgPath(box(0, ny0(U, s), U, sub(na(U, s), ny0(U, s))), s, nE(U, s)) + ([] if L is None else L) +
           stgPath(box(0, nb(U, s, t), U, sub(ny1(U, V, t), nb(U, s, t))), (nF(U, s, t)[0], nb(U, s, t)), t) )

def excHigh(U, V, y1):
  Btop = box(0, y1, U, sub(V, y1))
  return [fto(Btop, (True, False), False, q) for q in excTile(U, sub(V, y1))]

def excLow(U, y0):
  return [fto(boxO(U, y0), (False, True), False, q) for q in excTile(U, y0)]

def nCan(U, V, s, t):
  y1, y0 = ny1(U, V, t), ny0(U, s)
  P1 = (spliceAt((sub(U, 1), sub(y1, 1)), (sub(U, 2), sub(y1, 1)), excHigh(U, V, y1), nCore(U, V, s, t)) if y1 < V else nCore(U, V, s, t))
  return (spliceAt((0, y0), (1, y0), excLow(U, y0), P1) if 0 < y0 else P1)

def narrowPath(B, s, t):
  sw = lsw(B)
  k = (False, False)
  s1, t1 = ffr(B, k, sw, s), ffr(B, k, sw, t)
  P = (nCan(fU(B, sw), fV(B, sw), s1, t1) if s1[1] <= t1[1] else rev(nCan(fU(B, sw), fV(B, sw), t1, s1)))
  return [fto(B, k, sw, q) for q in P]

# ---------------------------------------------------------------------------
# Every box (NarrowMain.lean, FullMain.lean)

def stgAny(B, s, t):
  if 4 * B[2] <= 9 * B[3] and 4 * B[3] <= 9 * B[2]:
    return stgPath(B, s, t)
  if 20 <= min(B[2], B[3]):
    P = longPath(B, s, t)
    return ([] if P is None else P)
  return narrowPath(B, s, t)

def stgFull(B, s, t):
  return (stgAny(B, s, t) if (4 <= B[2] and 4 <= B[3]) else ipsBox(B, s, t))

# The st-Gilbert path of the w x h grid from s to t: a list of cells, or []
# when the problem has no Hamiltonian path.
#
def stgilbert(w, h, s, t):
  s, t = tuple(s), tuple(t)
  if not (s[0] < w and s[1] < h and t[0] < w and t[1] < h) or s == t:
    return []
  if not ipsAcceptable(w, h, s, t):
    return []
  return stgFull(boxO(w, h), s, t)

if __name__ == '__main__':
  a = [int(v) for v in sys.argv[1:]]
  if len(a) != 6:
    sys.stderr.write('usage: python3 stgfull.py w h sx sy tx ty\n')
    sys.exit(1)
  for p in stgilbert(a[0], a[1], (a[2], a[3]), (a[4], a[5])):
    print(p[0], p[1])
