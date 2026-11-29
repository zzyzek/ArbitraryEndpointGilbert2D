# SPDX-License-Identifier: CC0-1.0
#
# fig_aspect.py
#
# Figures for notes/aspect/aspect.html.
#
# - fig_split, fig_zoom, fig_hsplit, fig_classE: the path the Lean rules
#   compute (paths.json, from Paths.lean) with the top-level pieces of the
#   step the rules chose.
# - fig_band: the proposed band layout on the class-E box, assembled in
#   Lean from proven piece constructions (paths.json).
# - fig_longsplit, fig_ring: proposed long-box layouts, pieces only
#   (hand-computed, not checked).
#
# usage: python3 fig_aspect.py   (needs paths.json and inkscape)
#        writes fig_*.svg and fig_*.png next to this script
#

import json, os, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
INK, GRID = "#222", "#e3e3e3"

# Fill and edge colour per job kind.
#
KIND = {
  "C": ("#dbe8f6", "#1f4e8c", "corner job"),
  "S": ("#dcefdc", "#2e7d32", "one-interior job"),
  "W": ("#eadcf3", "#6a1b9a", "two-path job"),
}

# Colour along the path: dark blue at s, through teal and yellow, to red at t.
#
STOPS = [(0.0, (40, 60, 150)), (0.35, (30, 150, 160)), (0.7, (230, 190, 40)), (1.0, (200, 40, 40))]

def ramp(u):
  for (a, ca), (b, cb) in zip(STOPS, STOPS[1:]):
    if u <= b:
      f = (u - a) / (b - a)
      return "#%02x%02x%02x" % tuple(int(ca[i] + f * (cb[i] - ca[i])) for i in range(3))
  return "#%02x%02x%02x" % STOPS[-1][1]

# Frame maps, as ffr / fto in lean/StGilbert/One.lean (box at the origin).
#
def fto(U, V, kx, ky, sw, q):
  x, y = ( (q[1], q[0]) if sw else (q[0], q[1]) )
  return ( (U - 1 - x) if kx else x, (V - 1 - y) if ky else y )

def rect_back(U, V, kx, ky, sw, r):
  x0, y0, w, h = r
  a = fto(U, V, kx, ky, sw, (x0, y0))
  b = fto(U, V, kx, ky, sw, (x0 + w - 1, y0 + h - 1))
  return [min(a[0], b[0]), min(a[1], b[1]), abs(a[0] - b[0]) + 1, abs(a[1] - b[1]) + 1]

# Top-level pieces of a T step, as tSep / tZoom / tUturn in TwoT.lean.
#
def step_pieces(U, V, st):
  name = st[0]
  if name == "sep":
    sw, c = st[1], st[2]
    U2, V2 = ( (V, U) if sw else (U, V) )
    rs = [("S", [0, 0, c, V2]), ("S", [c, 0, U2 - c, V2])]
    return [(k, rect_back(U, V, 0, 0, sw, r)) for k, r in rs]
  if name == "zoom":
    kx, ky, c, r, sp = st[1], st[2], st[3], st[4], st[5]
    if not sp: rs = [("W", [0, 0, c, r]), ("C", [c, 0, U - c, V]), ("C", [0, r, c, V - r])]
    else:      rs = [("W", [0, 0, c, r]), ("C", [0, r, U, V - r]), ("C", [c, 0, U - c, r])]
    return [(k, rect_back(U, V, kx, ky, 0, q)) for k, q in rs]
  if name == "uturn":
    kx, ky, sw, c, r = st[1], st[2], st[3], st[4], st[5]
    U2, V2 = ( (V, U) if sw else (U, V) )
    rs = [("C", [0, 0, c, V2]), ("S", [c, 0, U2 - c, r]), ("S", [c, r, U2 - c, V2 - r])]
    return [(k, rect_back(U, V, kx, ky, sw, q)) for k, q in rs]
  raise ValueError(name)

def inside(r, p):
  return ( (r[0] <= p[0] < r[0] + r[2]) and (r[1] <= p[1] < r[1] + r[3]) )

# Number pieces by the order the path enters them; a piece entered twice
# (a two-path job) gets both numbers.
#
def order_labels(pieces, path):
  visits, cur = [], None
  for p in path:
    k = next(i for i, (_, r) in enumerate(pieces) if inside(r, p))
    if k != cur:
      visits.append(k); cur = k
  lab = [[] for _ in pieces]
  for n, k in enumerate(visits):
    lab[k].append(str(n + 1))
  return [" & ".join(l) for l in lab]

class Fig:
  def __init__(self, U, V, cs, title, note):
    self.U, self.V, self.cs = U, V, cs
    self.mx, self.my = 24, 50
    self.W = max(U * cs + 2 * self.mx + 175, int(6.6 * max(len(title) * 1.1, len(note))) + 2 * self.mx)
    self.H = V * cs + self.my + 24
    self.el = []
    self.title, self.note = title, note

  def px(self, x): return self.mx + x * self.cs
  def py(self, y): return self.my + (self.V - y) * self.cs
  def cx(self, p): return self.px(p[0] + 0.5)
  def cy(self, p): return self.py(p[1] + 0.5)

  def grid(self):
    for x in range(self.U + 1):
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="%s" stroke-width="0.5"/>' %
                     (self.px(x), self.py(0), self.px(x), self.py(self.V), GRID))
    for y in range(self.V + 1):
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="%s" stroke-width="0.5"/>' %
                     (self.px(0), self.py(y), self.px(self.U), self.py(y), GRID))

  def fill(self, kind, r):
    self.el.append('<rect x="%g" y="%g" width="%g" height="%g" fill="%s"/>' %
                   (self.px(r[0]), self.py(r[1] + r[3]), r[2] * self.cs, r[3] * self.cs, KIND[kind][0]))

  def border(self, kind, r):
    self.el.append('<rect x="%g" y="%g" width="%g" height="%g" fill="none" stroke="%s" stroke-width="2.5"/>' %
                   (self.px(r[0]), self.py(r[1] + r[3]), r[2] * self.cs, r[3] * self.cs, KIND[kind][1]))

  def label(self, kind, r, text):
    fs = 15
    x, y = self.px(r[0] + r[2] / 2), self.py(r[1] + r[3] * 0.8)
    w = 9 * len(text) + 10
    self.el.append('<rect x="%g" y="%g" width="%g" height="20" rx="4" fill="white" fill-opacity="0.9" stroke="%s"/>' %
                   (x - w / 2, y - 10, w, KIND[kind][1]))
    self.el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="%d" font-weight="bold" fill="%s" text-anchor="middle">%s</text>' %
                   (x, y + 5, fs, KIND[kind][1], text))

  def path(self, P):
    n = len(P)
    lw = max(1.2, self.cs * 0.28)
    for i in range(n - 1):
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="%s" stroke-width="%g" stroke-linecap="round"/>' %
                     (self.cx(P[i]), self.cy(P[i]), self.cx(P[i + 1]), self.cy(P[i + 1]), ramp(i / (n - 1)), lw))

  def end(self, p, name):
    r = max(4.5, self.cs * 0.5)
    self.el.append('<circle cx="%g" cy="%g" r="%g" fill="%s" stroke="white" stroke-width="1.5"/>' % (self.cx(p), self.cy(p), r, INK))
    self.el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="15" font-weight="bold" fill="%s" stroke="white" stroke-width="3" paint-order="stroke">%s</text>' %
                   (self.cx(p) + r + 2, self.cy(p) - r, INK, name))

  def outline(self):
    self.el.append('<rect x="%g" y="%g" width="%g" height="%g" fill="none" stroke="%s" stroke-width="2.5"/>' %
                   (self.px(0), self.py(self.V), self.U * self.cs, self.V * self.cs, INK))

  def legend(self, kinds, has_path):
    x, y = self.px(self.U) + 16, self.py(self.V) + 4
    for k in kinds:
      fill, edge, name = KIND[k]
      self.el.append('<rect x="%g" y="%g" width="14" height="14" fill="%s" stroke="%s" stroke-width="2"/>' % (x, y, fill, edge))
      self.el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="12" fill="%s">%s</text>' % (x + 20, y + 11, INK, name))
      y += 20
    if has_path:
      for i in range(10):
        self.el.append('<rect x="%g" y="%g" width="5" height="10" fill="%s"/>' % (x + 5 * i, y + 2, ramp(i / 9)))
      self.el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="12" fill="%s">path, s to t</text>' % (x + 56, y + 11, INK))
      y += 20
    self.el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="12" fill="%s">numbers: order in</text>' % (x, y + 11, INK))
    self.el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="12" fill="%s">which the path</text>' % (x, y + 26, INK))
    self.el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="12" fill="%s">enters the pieces</text>' % (x, y + 41, INK))

  def svg(self):
    head = ('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">' % (self.W, self.H, self.W, self.H) +
            '<rect width="100%%" height="100%%" fill="white"/>' +
            '<text x="%d" y="20" font-family="sans-serif" font-size="15" font-weight="bold" fill="%s">%s</text>' % (self.mx, INK, self.title) +
            '<text x="%d" y="38" font-family="sans-serif" font-size="12" fill="#555">%s</text>' % (self.mx, self.note))
    return head + "".join(self.el) + "</svg>"

def render(name, U, V, cs, title, note, pieces, labels, s, t, P):
  f = Fig(U, V, cs, title, note)
  for k, r in pieces: f.fill(k, r)
  f.grid()
  if P: f.path(P)
  for k, r in pieces: f.border(k, r)
  f.outline()
  f.end(s, "s"); f.end(t, "t")
  for (k, r), lab in zip(pieces, labels): f.label(k, r, lab)
  kinds = [k for k in "WSC" if any(p[0] == k for p in pieces)]
  f.legend(kinds, bool(P))
  path = os.path.join(HERE, name + ".svg")
  open(path, "w").write(f.svg())
  subprocess.run(["inkscape", path, "--export-type=png", "--export-dpi=110",
                  "--export-filename=" + os.path.join(HERE, name + ".png")], check=True, capture_output=True)
  return name

def main():
  D = { e["name"]: e for e in json.load(open(os.path.join(HERE, "paths.json"))) }
  made = []

  def from_rules(key, name, cs, title, note):
    e = D[key]
    U, V, P = e["U"], e["V"], e["path"]
    pieces = step_pieces(U, V, e["step"])
    made.append(render(name, U, V, cs, title, note, pieces, order_labels(pieces, P), tuple(e["s"]), tuple(e["t"]), P))

  from_rules("split", "fig_split", 14, "Rules' path: 31 x 22, s = (3,5), t = (20,17)",
             "step taken: split at x = 4 (the first cut in the rules' order that works)")
  from_rules("zoom", "fig_zoom", 14, "Rules' path: 31 x 22, s = (2,3), t = (3,3)",
             "step taken: zoom (no cut separates s and t: they are 1 apart, 2-3 cells from the border)")
  from_rules("hsplit", "fig_hsplit", 14, "Rules' path: 31 x 22, s = (3,0), t = (1,17)",
             "step taken: split at y = 6; the 31 x 6 piece (aspect 5.2) is outside the proven range")
  from_rules("classE", "fig_classE", 6, "Rules' path: 27 x 80, s = (1,39), t = (24,39)",
             "step taken: U-turn; its 54 x 12 and 54 x 15 pieces are outside the proven range")

  e = D["band"]
  pieces = list(zip(["S", "S", "C", "S", "S"], e["boxes"]))
  made.append(render("fig_band", e["U"], e["V"], 6, "Proposed band: 27 x 80, s = (1,39), t = (24,39)",
                     "pieces all in the proven range; path assembled in Lean and checked",
                     pieces, order_labels(pieces, e["path"]), tuple(e["s"]), tuple(e["t"]), e["path"]))

  # Long boxes: the path of Long.longPath (Lean), top-level pieces from the
  # deterministic C rules (provable/c/tlong done ...), which the Lean rules mirror.
  #
  TL = os.path.join(HERE, "..", "..", "provable", "c", "tlong")
  def from_long(key, name, cs, title, note):
    e = D[key]
    U, V, P = e["U"], e["V"], e["path"]
    s, t = tuple(e["s"]), tuple(e["t"])
    out = subprocess.run([TL, "done", str(U), str(V), str(s[0]), str(s[1]), str(t[0]), str(t[1])],
                         capture_output=True, text=True, check=True).stdout
    g = json.loads(out)
    pieces = [(k, [x0, y0, w, h]) for (k, x0, y0, w, h) in g["pieces"]]
    made.append(render(name, U, V, cs, title, note, pieces, order_labels(pieces, P), s, t, P))

  from_long("L_split", "fig_longsplit", 6, "Long split: 24 x 80, s = (5,20), t = (18,62)",
            "Lean path (Long.lean); cut across near the middle, two long one-interior jobs")
  from_long("L_band", "fig_longband", 6, "Band: 27 x 80, s = (1,39), t = (24,39)",
            "Lean path (Long.lean); the class-E example")
  from_long("L_bandlow", "fig_bandlow", 6, "Band at the bottom: 24 x 80, s = (5,2), t = (8,2)",
            "Lean path (Long.lean); no part below, no middle column")
  from_long("L_ringP", "fig_ringP", 5, "Ring: 20 x 100, s = (5,70), t = (8,70)",
            "Lean path (Long.lean); two-path box with corner jobs below, beside, above")
  from_long("L_ringO", "fig_ringO", 6, "Ring at the bottom: 24 x 80, s = (3,10), t = (4,10)",
            "Lean path (Long.lean); two-path box on the bottom side")

  print("wrote " + ", ".join(m + ".svg/.png" for m in made))

if __name__ == "__main__":
  main()
