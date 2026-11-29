# SPDX-License-Identifier: CC0-1.0
#
# fig_algorithm.py
#
# Draw GilbertPath for endpoints that pass the IPS test, on three real runs
# of js/stgilbert.js (traced by trace_stgilbert.js): a split into pieces with
# a junction, a loop, and a box finished by the IPS construction.
#
# usage: python3 fig_algorithm.py      writes fig_algorithm.svg and .png
#

import json, os, subprocess, textwrap

HERE = os.path.dirname(os.path.abspath(__file__))
C    = 22

FILL = ["#dbe8f6", "#fbe3cc", "#dcefd9", "#eadcf3"]
INK  = "#222"
CUT  = "#c0392b"
JUN  = "#e67e22"
PATH = "#1f4e8c"

def trace(*a):
  out = subprocess.run(["node", os.path.join(HERE, "trace_stgilbert.js")] + [str(v) for v in a],
                       capture_output=True, text=True, check=True).stdout
  d = json.loads(out)
  assert d["status"] == "ok", d
  return d

def bkey(b):
  return (b["x0"], b["y0"], b["w"], b["h"])

def plan_box(p):
  bs = [g["box"] for g in p["segs"]]
  x0 = min(b["x0"] for b in bs)
  y0 = min(b["y0"] for b in bs)
  x1 = max(b["x0"] + b["w"] for b in bs)
  y1 = max(b["y0"] + b["h"] for b in bs)
  return (x0, y0, x1 - x0, y1 - y0)

# The plan that solved box B starting at a (the last one logged wins, since
# a plan undone higher up was logged before the one that stayed).
#
def plan_for(d, B, a):
  hit = None
  for p in d["plans"]:
    if ( (plan_box(p) == B) and (p["segs"][0]["a"]["x"] == a[0]) and (p["segs"][0]["a"]["y"] == a[1]) ):
      hit = p
  return hit

class Panel:
  def __init__(self, ox, oy, w, h):
    self.ox, self.oy, self.w, self.h = ox, oy, w, h
    self.el = []

  def px(self, x):  return self.ox + (x * C)
  def py(self, y):  return self.oy + ((self.h - y) * C)
  def cx(self, x):  return self.px(x) + (C / 2)
  def cy(self, y):  return self.py(y) - (C / 2)

  def rect(self, b, fill="none", stroke=INK, sw=1.0, dash=None, op=1.0):
    x0, y0, w, h = b
    ds = ( ' stroke-dasharray="%s"' % dash if dash else "" )
    self.el.append('<rect x="%g" y="%g" width="%g" height="%g" fill="%s" fill-opacity="%g" stroke="%s" stroke-width="%g"%s/>'
                   % (self.px(x0), self.py(y0 + h), w * C, h * C, fill, op, stroke, sw, ds))

  def grid(self):
    for x in range(self.w + 1):
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="#ccc" stroke-width="0.5"/>'
                     % (self.px(x), self.py(0), self.px(x), self.py(self.h)))
    for y in range(self.h + 1):
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="#ccc" stroke-width="0.5"/>'
                     % (self.px(0), self.py(y), self.px(self.w), self.py(y)))

  def border(self):
    self.rect((0, 0, self.w, self.h), stroke=INK, sw=1.5)

  def path(self, cells, color=PATH, sw=2.2, op=1.0):
    pts = " ".join("%g,%g" % (self.cx(x), self.cy(y)) for x, y in cells)
    self.el.append('<polyline points="%s" fill="none" stroke="%s" stroke-width="%g" stroke-opacity="%g" stroke-linejoin="round" stroke-linecap="round"/>'
                   % (pts, color, sw, op))

  def end(self, q, label, color):
    x, y = q
    self.el.append('<circle cx="%g" cy="%g" r="%g" fill="%s" stroke="white" stroke-width="1"/>' % (self.cx(x), self.cy(y), C * 0.38, color))
    self.el.append('<text x="%g" y="%g" font-size="11" font-weight="bold" fill="white" text-anchor="middle">%s</text>'
                   % (self.cx(x), self.cy(y) + 4, label))

  def dot(self, q, color, r=0.22):
    x, y = q
    self.el.append('<circle cx="%g" cy="%g" r="%g" fill="%s"/>' % (self.cx(x), self.cy(y), C * r, color))

  def junction(self, p, q):
    x0, x1 = min(p[0], q[0]), max(p[0], q[0])
    y0, y1 = min(p[1], q[1]), max(p[1], q[1])
    self.rect((x0, y0, x1 - x0 + 1, y1 - y0 + 1), stroke=JUN, sw=2.5)
    self.dot(p, JUN)
    self.dot(q, JUN)

  def text(self, x, y, s, size=11, anchor="middle", color=INK, weight="normal"):
    self.el.append('<text x="%g" y="%g" font-size="%g" text-anchor="%s" fill="%s" font-weight="%s">%s</text>'
                   % (x, y, size, anchor, color, weight, s))

  def label_box(self, b, lines, size=11):
    x0, y0, w, h = b
    for i, s in enumerate(lines):
      self.text(self.px(x0) + (w * C / 2), self.py(y0) - 50 + (i * 15), s, size=size, weight="bold")

def pt(o):
  return (o["x"], o["y"])

def caption(el, x, y, lines, width):
  lines = textwrap.wrap(" ".join(lines), int(width / 6.9))
  el.append('<text x="%g" y="%g" font-size="12" fill="%s">' % (x, y, INK))
  for i, ln in enumerate(lines):
    el.append('<tspan x="%g" dy="%g">%s</tspan>' % (x, ( 0 if (i == 0) else 15 ), ln))
  el.append('</text>')

def arrow(p, x0, y0, x1, y1, color, label):
  p.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="%s" stroke-width="2.5" marker-end="url(#ah)"/>' % (x0, y0, x1, y1, color))
  p.text(x1 + ( 10 if (x1 > x0) else 0 ), y1 + ( -6 if (y1 < y0) else 4 ), label, size=12, anchor="start", color=color, weight="bold")

def main():
  A = trace(16, 10, 3, 6, 13, 3)
  L = trace(12, 8, 10, 7, 11, 7)
  E = trace(16, 10, 5, 3, 0, 1)

  PW, PH  = 16 * C, 10 * C
  COLW    = PW + 70
  ROWH    = PH + 140
  X0, Y0  = 30, 40
  el      = []

  def panel(col, row, w, h):
    return Panel(X0 + (col * COLW), Y0 + (row * ROWH), w, h)

  sA, tA = tuple(A["s"]), tuple(A["t"])
  top    = plan_for(A, (0, 0, 16, 10), sA)
  pieces = [(bkey(g["box"]), pt(g["a"]), pt(g["b"])) for g in top["segs"]]

  # (a) frame
  #
  p = panel(0, 0, 16, 10)
  p.grid(); p.border()
  F = A["top_frame"]["F"]
  p.rect((F["px"], F["py"], 1, 1), fill="#555", stroke="#555", op=0.35)
  ex, ey = F["px"] + (F["ax"] * (F["w"] - 1)), F["py"] + (F["ay"] * (F["w"] - 1))
  p.rect((ex, ey, 1, 1), fill="#555", stroke="#555", op=0.35)
  arrow(p, p.cx(F["px"]), p.cy(F["py"]), p.cx(F["px"]) + 110, p.cy(F["py"]), "#555", "a (major)")
  arrow(p, p.cx(F["px"]), p.cy(F["py"]), p.cx(F["px"]), p.cy(F["py"]) - 80, "#555", "b")
  p.text(p.cx(F["px"]) + 4, p.cy(F["py"]) + 26, "origin", size=11, anchor="start", color="#555")
  p.text(p.cx(ex) + 8, p.cy(ey) + 26, "far end of a", size=11, anchor="end", color="#555")
  p.end(sA, "s", "#2e7d32"); p.end(tA, "t", "#b71c1c")
  el += p.el
  caption(el, p.ox, p.oy + PH + 36,
          ["(a) Pick a frame: a corner as origin, an edge from it as major",
           "direction a. Take the frame with the smallest distance from s to",
           "the origin plus distance from t to the far end of a. The Gilbert",
           "curve in that frame runs from the origin to the far end of a."], PW)

  # (b) cut, junction, IPS test per piece
  #
  p = panel(1, 0, 16, 10)
  for i, (b, a, z) in enumerate(pieces):
    p.rect(b, fill=FILL[i], stroke="none")
  p.grid()
  for i, (b, a, z) in enumerate(pieces):
    p.rect(b, stroke=CUT, sw=2)
  p.border()
  for i in range(len(pieces) - 1):
    p.junction(pieces[i][2], pieces[i + 1][1])
  for i, (b, a, z) in enumerate(pieces):
    p.label_box(b, ["piece %d" % (i + 1), "(%d,%d) to (%d,%d)" % (a[0], a[1], z[0], z[1]), "IPS accepts"])
  p.end(sA, "s", "#2e7d32"); p.end(tA, "t", "#b71c1c")
  el += p.el
  caption(el, p.ox, p.oy + PH + 36,
          ["(b) Cut as the Gilbert curve does (here the major side in half).",
           "A junction (orange) is two adjacent cells across the cut: exit of",
           "piece 1, entry of piece 2. Keep it only if IPS accepts every piece."], PW)

  # (c) each piece repeats (a) and (b)
  #
  p = panel(0, 1, 16, 10)
  p.grid()
  sub = []
  for i, (b, a, z) in enumerate(pieces):
    q = plan_for(A, b, a)
    sub.append(q)
    for j, g in enumerate(q["segs"]):
      p.rect(bkey(g["box"]), fill=FILL[j], stroke="none")
  p.grid()
  for q in sub:
    for g in q["segs"]:
      p.rect(bkey(g["box"]), stroke=CUT, sw=1.5)
  for i, (b, a, z) in enumerate(pieces):
    p.rect(b, stroke=INK, sw=2.5)
  for q in sub:
    for j in range(len(q["segs"]) - 1):
      p.junction(pt(q["segs"][j]["b"]), pt(q["segs"][j + 1]["a"]))
  p.junction(pieces[0][2], pieces[1][1])
  p.end(sA, "s", "#2e7d32"); p.end(tA, "t", "#b71c1c")
  el += p.el
  caption(el, p.ox, p.oy + PH + 36,
          ["(c) Recurse: each piece, with its own two endpoints, repeats (a) and",
           "(b). Here both pieces are near square and take the Gilbert curve's",
           "three-piece cut. Recursion stops at single rows and columns."], PW)

  # (d) result
  #
  p = panel(1, 1, 16, 10)
  p.grid()
  for q in sub:
    for g in q["segs"]:
      p.rect(bkey(g["box"]), stroke=CUT, sw=1, op=1, dash="3,2")
  for i, (b, a, z) in enumerate(pieces):
    p.rect(b, stroke=CUT, sw=2)
  p.border()
  p.path(A["path"])
  p.end(sA, "s", "#2e7d32"); p.end(tA, "t", "#b71c1c")
  el += p.el
  caption(el, p.ox, p.oy + PH + 36,
          ["(d) The finished path, 160 cells, every step orthogonal. Solid red:",
           "first cut. Dashed red: second-level cuts from (c)."], PW)

  # (e) loop: s and t in the same piece
  #
  p = panel(0, 2, 12, 8)
  sL, tL = tuple(L["s"]), tuple(L["t"])
  lp = [q for q in L["plans"] if q["loop"] and (plan_box(q) == (0, 0, 12, 8))][-1]
  k  = len(lp["segs"]) - 1
  for j, g in enumerate(lp["segs"][:k]):
    p.rect(bkey(g["box"]), fill=FILL[( 3 if (j == 0) else j )], stroke="none")
  p.grid()
  for g in lp["segs"][:k]:
    p.rect(bkey(g["box"]), stroke=CUT, sw=2)
  p.border()

  # The two visits of the shared piece, as boxes: the cells of each subpath.
  #
  P   = [tuple(c) for c in L["path"]]
  idx = {c: i for i, c in enumerate(P)}
  def span_box(a, z):
    cs = P[idx[a]:idx[z] + 1]
    xs = [c[0] for c in cs]; ys = [c[1] for c in cs]
    return (min(xs), min(ys), max(xs) - min(xs) + 1, max(ys) - min(ys) + 1)
  g0, gk = lp["segs"][0], lp["segs"][k]
  b0 = span_box(pt(g0["a"]), pt(g0["b"]))
  bk = span_box(pt(gk["a"]), pt(gk["b"]))
  p.rect(b0, stroke="#6a1b9a", sw=2, dash="5,3")
  p.rect(bk, stroke="#6a1b9a", sw=2, dash="5,3")
  p.path(P[:idx[pt(g0["b"])] + 1], color="#6a1b9a")
  p.path(P[idx[pt(g0["b"])]:idx[pt(gk["a"])] + 1], color=PATH, op=0.55)
  p.path(P[idx[pt(gk["a"])]:], color="#6a1b9a")
  for j in range(k):
    p.junction(pt(lp["segs"][j]["b"]), pt(lp["segs"][j + 1]["a"]))
  p.end(sL, "s", "#2e7d32"); p.end(tL, "t", "#b71c1c")
  p.text(p.px(12) + 6, p.cy(6), "shared piece", size=10, anchor="start", color="#6a1b9a")
  el += p.el
  caption(el, p.ox, p.oy + (8 * C) + 36,
          ["(e) s and t in the same piece (purple): the path leaves it, covers",
           "the other two pieces, and comes back. A straight cut (dashed) splits",
           "the shared piece into one box per visit, each solved by the",
           "recursion. If no cut works, the two-color ZZN solver fills the piece."], PW)

  # (f) IPS construction where no plan works
  #
  p = panel(1, 2, 16, 10)
  p.grid(); p.border()
  eB = E["exact"][0]
  bE = bkey(eB["B"])
  P  = [tuple(c) for c in E["path"]]
  idx = {c: i for i, c in enumerate(P)}
  i0, i1 = idx[pt(eB["s"])], idx[pt(eB["t"])]
  p.rect(bE, fill="#fff3c4", stroke="#b8860b", sw=2.5)
  p.path(P, op=0.35, sw=1.8)
  p.path(P[i0:i1 + 1], color="#b8860b", sw=2.6)
  p.dot(pt(eB["s"]), "#b8860b", r=0.3); p.dot(pt(eB["t"]), "#b8860b", r=0.3)
  p.end(tuple(E["s"]), "s", "#2e7d32"); p.end(tuple(E["t"]), "t", "#b71c1c")
  el += p.el
  caption(el, p.ox, p.oy + PH + 36,
          ["(f) Inside the yellow 4x4 box, from (%d,%d) to (%d,%d), the search (all frames, cuts, loops, ZZN) finds nothing."
           % (eB["s"]["x"], eB["s"]["y"], eB["t"]["x"], eB["t"]["y"]),
           "The IPS construction fills it instead. It always succeeds, since",
           "IPS accepted those endpoints when the parent plan was kept."], PW)

  W = X0 + (2 * COLW)
  H = Y0 + (3 * ROWH) - 10
  head = ('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" font-family="DejaVu Sans, Arial, sans-serif">\n'
          '<defs><marker id="ah" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="5" markerHeight="5" orient="auto-start-reverse">'
          '<path d="M0,0 L10,5 L0,10 z" fill="#555"/></marker></defs>\n'
          '<rect width="100%%" height="100%%" fill="white"/>\n'
          '<text x="%d" y="24" font-size="15" font-weight="bold" fill="%s">GilbertPath(B, s, t) when IPS accepts s, t</text>\n'
          % (W, H, W, H, X0, INK))
  svg = head + "\n".join(el) + "\n</svg>\n"

  out = os.path.join(HERE, "fig_algorithm.svg")
  with open(out, "w") as f:
    f.write(svg)
  subprocess.run(["inkscape", out, "--export-type=png", "--export-dpi=150",
                  "--export-filename=" + os.path.join(HERE, "fig_algorithm.png")],
                 check=True, capture_output=True)
  print("wrote fig_algorithm.svg, fig_algorithm.png")

main()
