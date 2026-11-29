#!/usr/bin/env python3
# SPDX-License-Identifier: CC0-1.0
#
# export_tables.py: the stored tables of the Lean construction, as JSON.
#
# Reads the Lean data files (lean/StGilbert/*LeafData.lean and the prime
# table of the grid_ham package) and writes ref/data/tables.json. Move words
# (base-4 numbers, least significant digit first) are written as digit
# strings, so no reader needs big integers.
#
# usage: python3 -I ref/tools/export_tables.py LEANDIR OUT.json
#
import json, re, sys

def tokens(s):
  i, n = 0, len(s)
  while i < n:
    c = s[i]
    if c.isspace(): i += 1; continue
    if s.startswith('--', i):
      while i < n and s[i] != '\n': i += 1
      continue
    if s.startswith('++', i): yield '++'; i += 2; continue
    if c in '()[],': yield c; i += 1; continue
    m = re.match(r'[A-Za-z_][A-Za-z0-9_.]*|\d+', s[i:])
    if not m: raise ValueError('bad char %r at %d' % (c, i))
    yield m.group(0); i += len(m.group(0))

class P:
  def __init__(self, toks, env): self.t = list(toks); self.i = 0; self.env = env
  def peek(self): return self.t[self.i] if self.i < len(self.t) else None
  def take(self, x=None):
    v = self.t[self.i]; self.i += 1
    if x is not None and v != x: raise ValueError('expected %s got %s' % (x, v))
    return v
  def expr(self):
    v = self.atom()
    while self.peek() == '++':
      self.take(); v = v + self.atom()
    return v
  def atom(self):
    c = self.take()
    if c == '[':
      out = []
      if self.peek() == ']': self.take(); return out
      while True:
        out.append(self.expr())
        if self.take() == ']': return out
    if c == '(':
      out = [self.expr()]
      while self.take() == ',': out.append(self.expr())
      return out
    if c == 'true': return True
    if c == 'false': return False
    if c.isdigit(): return int(c)
    if c in self.env: return self.env[c]
    raise ValueError('unknown name ' + c)

def defs(path):
  src = re.sub(r'/-.*?-/', '', open(path).read(), flags=re.S)
  out = []
  for m in re.finditer(r'^def\s+(\S+)\s*:[^\n]*?:=(.*?)(?=^def\s|^end\s|^theorem\s|\Z)', src, re.S | re.M):
    out.append((m.group(1), m.group(2)))
  return out

def load(path, env):
  for name, body in defs(path):
    env[name] = P(tokens(body), env).expr()

def b4(m):
  d = []
  while m > 0: d.append(str(m % 4)); m //= 4
  return ''.join(d)

def words(rows, pos):
  return [[(b4(v) if i in pos else v) for i, v in enumerate(r)] for r in rows]

def table(tab, pos):
  return [[k, words(rows, pos)] for k, rows in tab]

def main():
  lean, out = sys.argv[1], sys.argv[2]
  d = lean + '/StGilbert/'
  env = {}
  load(d + 'LeafData.lean', env)
  load(d + 'GLeafData.lean', env)
  load(d + 'OneLeafData.lean', env)
  load(d + 'TwoLeafData.lean', env)
  genv = {}
  load(lean + '/.lake/packages/grid_ham/GridHam/PrimeTable.lean', genv)
  res = {
    'tab1': table(env['tab1'], {1}),
    'tab2': table(env['tab2'], {2, 3}),
    'tabG': table(env['tabG'], {1}),
    'tabT': table(env['tabT'], {1}),
    'tabZo': table(env['tabZo'], {4, 5}),
    'tabZs': table(env['tabZs'], {4, 5}),
    'tabW': table(env['tabW'], {5, 6}),
    'prime': genv['primeTable'],
  }
  json.dump(res, open(out, 'w'), separators=(',', ':'))
  for k, v in res.items():
    print(k, len(v), sum(len(x[1]) if k != 'prime' else len(x[2]) for x in v))

main()
