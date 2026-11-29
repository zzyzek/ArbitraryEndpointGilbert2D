# SPDX-License-Identifier: CC0-1.0
#
# fig_design.py
#
# Figure of the deterministic construction (design.js) on one real run:
# the boxes at each depth with their jobs, ports, junctions and chosen cuts,
# the ranked candidate choices at the top box, and the final path.
#
# usage: LEAF_MAX=11 LOOKAHEAD=1 LEAF_SOLVER=stgilbert python3 fig_design.py
#        writes fig_design.svg and fig_design.png
#

import json, os, subprocess, textwrap

HERE = os.path.dirname(os.path.abspath(__file__))
INST = [32, 24, 5, 4, 5, 5]

INK, CUT, JUN, GOOD, BAD = "#222", "#c0392b", "#e67e22", "#2e7d32", "#c62828"
ONE, TWO, ONE_D, TWO_D   = "#dbe8f6", "#eadcf3", "#1f4e8c", "#6a1b9a"

def trace(n=8):
  out = subprocess.run(["node", os.path.join(HERE, "trace_design.js")] + [str(v) for v in INST] + [str(n)],
                       capture_output=True, text=True, check=True, env=os.environ).stdout
  d = json.loads(out)
  assert d["status"] == "ok", d
  return d

def bk(b): return (b["x0"], b["y0"], b["w"], b["h"])

def junction(B, ax, c, z):
  x0, y0 = B["x0"], B["y0"]
  if ax == 0: return [(x0 + c - 1, y0 + z), (x0 + c, y0 + z)]
  return [(x0 + z, y0 + c - 1), (x0 + z, y0 + c)]

def window(n):
  r = max(1, n // 8)
  return set(range(n // 2 - r, n // 2 + r + 1))

class Panel:
  def __init__(self, el, ox, oy, c, w, h):
    self.el, self.ox, self.oy, self.c, self.w, self.h = el, ox, oy, c, w, h

  def px(self, x):  return self.ox + x * self.c
  def py(self, y):  return self.oy + (self.h - y) * self.c
  def cx(self, x):  return self.px(x) + self.c / 2
  def cy(self, y):  return self.py(y) - self.c / 2

  def rect(self, b, fill="none", stroke=INK, sw=1.0, dash=None):
    x0, y0, w, h = b
    ds = ' stroke-dasharray="%s"' % dash if dash else ""
    self.el.append('<rect x="%g" y="%g" width="%g" height="%g" fill="%s" stroke="%s" stroke-width="%g"%s/>'
                   % (self.px(x0), self.py(y0 + h), w * self.c, h * self.c, fill, stroke, sw, ds))

  def grid(self):
    for x in range(self.w + 1):
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="#d0d0d0" stroke-width="0.4"/>'
                     % (self.px(x), self.py(0), self.px(x), self.py(self.h)))
    for y in range(self.h + 1):
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="#d0d0d0" stroke-width="0.4"/>'
                     % (self.px(0), self.py(y), self.px(self.w), self.py(y)))

  def cutline(self, B, ax, c):
    x0, y0, w, h = bk(B)
    if ax == 0:
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="%s" stroke-width="2" stroke-dasharray="5,3"/>'
                     % (self.px(x0 + c), self.py(y0), self.px(x0 + c), self.py(y0 + h), CUT))
    else:
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="%s" stroke-width="2" stroke-dasharray="5,3"/>'
                     % (self.px(x0), self.py(y0 + c), self.px(x0 + w), self.py(y0 + c), CUT))

  def dot(self, q, color, r=0.3):
    self.el.append('<circle cx="%g" cy="%g" r="%g" fill="%s"/>' % (self.cx(q[0]), self.cy(q[1]), self.c * r, color))

  def junction(self, p, q):
    x0, x1 = min(p[0], q[0]), max(p[0], q[0])
    y0, y1 = min(p[1], q[1]), max(p[1], q[1])
    self.rect((x0, y0, x1 - x0 + 1, y1 - y0 + 1), stroke=JUN, sw=2)

  def end(self, q, label, color):
    self.el.append('<circle cx="%g" cy="%g" r="%g" fill="%s" stroke="white" stroke-width="1"/>'
                   % (self.cx(q[0]), self.cy(q[1]), self.c * 0.62, color))
    self.el.append('<text x="%g" y="%g" font-size="%g" font-weight="bold" fill="white" text-anchor="middle">%s</text>'
                   % (self.cx(q[0]), self.cy(q[1]) + 2.8, self.c * 0.85, label))

  def path(self, cells, color=ONE_D, sw=1.3):
    pts = " ".join("%g,%g" % (self.cx(x), self.cy(y)) for x, y in cells)
    self.el.append('<polyline points="%s" fill="none" stroke="%s" stroke-width="%g" stroke-linejoin="round"/>' % (pts, color, sw))

def caption(el, x, y, title, body, width, color=INK):
  tl = textwrap.wrap(title, int(width / 7.2)) if title else []
  for i, ln in enumerate(tl):
    el.append('<text x="%g" y="%g" font-size="11.5" font-weight="bold" fill="%s">%s</text>' % (x, y + i * 15, color, ln))
  y += 15 * max(0, len(tl) - 1)
  lines = textwrap.wrap(body, int(width / 6.2))
  el.append('<text x="%g" y="%g" font-size="11" fill="%s">' % (x, y + (15 if tl else 0), INK))
  for i, ln in enumerate(lines):
    el.append('<tspan x="%g" dy="%g">%s</tspan>' % (x, 0 if i == 0 else 14, ln))
  el.append('</text>')
  return y + (15 if tl else 0) + 14 * len(lines)

def main():
  d    = trace()
  W, H = d["w"], d["h"]
  s, t = tuple(d["s"]), tuple(d["t"])
  L    = d["params"]["LEAF_MAX"]
  tree = d["tree"]
  maxd = max(r["d"] for r in tree)

  # The facts the captions state, checked on the data.
  #
  assert all(not (min(s[0], t[0]) < c <= max(s[0], t[0])) for c in window(W))
  assert all(not (min(s[1], t[1]) < c <= max(s[1], t[1])) for c in window(H))
  for dd in range(maxd + 1):
    assert sum(1 for r in tree if r["d"] == dd and r["k"] == 2) <= 1

  C, GAP = 8, 46
  PW, PH = W * C, H * C
  COL    = PW + GAP
  X0     = 30
  el     = []

  y = 30
  el.append('<text x="%g" y="%g" font-size="16" font-weight="bold" fill="%s">The deterministic construction (design v0) on a %d x %d rectangle, s = (%d,%d), t = (%d,%d)</text>'
            % (X0, y, INK, W, H, s[0], s[1], t[0], t[1]))
  y += 20
  y = caption(el, X0, y, "",
              "Every box gets a job: one path between its two ports (blue), or two paths, i.e. a k = 2 ZZN instance (purple). "
              "Ports are s, t, or junction cells (orange pairs: two adjacent cells across a cut). Each box is cut in two "
              "(red dashes: the cut chosen for it); a box whose long side is at most %d is a leaf and is solved directly. "
              "Coordinates (x, y), x to the right, y up. Everything drawn is from one run of provable/design.js." % L,
              3 * COL - GAP) + 18

  # Boxes at depth dd, with ports, the junctions made by the cuts at depth
  # dd - 1, and the cuts chosen at depth dd.
  #
  def depth_panel(col, row_y, dd):
    x = X0 + col * COL
    p = Panel(el, x, row_y, C, W, H)
    boxes = [r for r in tree if r["d"] == dd]
    shallow_leaves = [r for r in tree if r["d"] < dd and "cut" not in r]
    for r in shallow_leaves:
      p.rect(bk(r["B"]), fill="#eeeeee", stroke="none")
    for r in boxes:
      p.rect(bk(r["B"]), fill=(TWO if r["k"] == 2 else ONE), stroke="none")
    p.grid()
    for r in boxes + shallow_leaves:
      p.rect(bk(r["B"]), stroke=INK, sw=1.4)
    for r in tree:
      if r["d"] == dd - 1 and "cut" in r:
        for z in r["cut"]["zs"]:
          j = junction(r["B"], r["cut"]["ax"], r["cut"]["c"], z)
          p.junction(j[0], j[1])
    for r in boxes:
      for pc in r["pieces"]:
        for q in (pc["a"], pc["b"]):
          p.dot(q, TWO_D if r["k"] == 2 else ONE_D)
      if "cut" in r:
        p.cutline(r["B"], r["cut"]["ax"], r["cut"]["c"])
    p.end(s, "s", GOOD); p.end(t, "t", BAD)
    return p, x

  caps = {}
  r0  = [r for r in tree if r["d"] == 0][0]
  caps[0] = ("Depth 0: top box, one path s to t",
             "No cut in the window (within 1/8 of the side from the middle) separates s from t, so one child must hold both: "
             "a two-path job. The cut is x = %d; junctions at both ends of it." % r0["cut"]["c"])
  def chain_at(dd):
    return [r for r in tree if r["d"] == dd and r["k"] == 2]
  for dd in range(1, maxd + 1):
    ch = chain_at(dd)
    if ch and "cut" in ch[0]:
      r = ch[0]; B = r["B"]; pc = r["pieces"]
      ax, cc = r["cut"]["ax"], r["cut"]["c"]
      sd = lambda q: (q[0] < B["x0"] + cc) if ax == 0 else (q[1] < B["y0"] + cc)
      assert sd(pc[0]["b"]) != sd(pc[1]["a"]), "exit and entry on one side at depth %d" % dd
      caps[dd] = ("Depth %d: one two-path box (%d x %d)" % (dd, B["w"], B["h"]),
                  "Two paths: s to (%d,%d) and (%d,%d) to t. Its exit and entry lie on opposite sides of its next cut, "
                  "so that cut gives one two-path child, not two. The other boxes are one-path jobs."
                  % (pc[0]["b"][0], pc[0]["b"][1], pc[1]["a"][0], pc[1]["a"][1]))
    else:
      caps[dd] = ("Depth %d: leaves" % dd,
                  "Every box now has long side at most %d and is solved directly: one-path leaves by the st-Gilbert "
                  "reference code (js/stgilbert.js), the two-path leaf (s, t and two ports) by the ZZN plug DP. In a "
                  "proof these become a fixed table of checked solutions." % L)

  row_y = y
  for dd in range(maxd + 1):
    col = dd % 3
    if dd > 0 and col == 0:
      row_y += PH + 150
    p, x = depth_panel(col, row_y + 10, dd)
    caption(el, x, row_y + 10 + PH + 18, caps[dd][0], caps[dd][1], PW)

  # The final path.
  #
  col = (maxd + 1) % 3
  if col == 0:
    row_y += PH + 150
  x = X0 + col * COL
  p = Panel(el, x, row_y + 10, C, W, H)
  p.grid()
  for r in tree:
    if "cut" not in r:
      p.rect(bk(r["B"]), fill=(TWO if r["k"] == 2 else ONE), stroke=INK, sw=1)
  p.path([tuple(q) for q in d["path"]])
  p.end(s, "s", GOOD); p.end(t, "t", BAD)
  caption(el, x, row_y + 10 + PH + 18, "The path",
          "%d cells, every step orthogonal, checked cell by cell. Leaves outlined." % (W * H), PW)

  # The decision at the top box: candidates in priority order.
  #
  row_y += PH + 175
  el.append('<text x="%g" y="%g" font-size="14" font-weight="bold" fill="%s">How the top box chose its cut: candidates in priority order, first valid one wins</text>'
            % (X0, row_y, INK))
  row_y += 14
  top = d["top"]
  pick = [0]
  for i, c in enumerate(top):
    if c["why"] is not None:
      pick.append(i); break
  for col, i in enumerate(pick):
    c = top[i]
    x = X0 + col * COL
    p = Panel(el, x, row_y + 10, C, W, H)
    for k in range(2):
      p.rect(bk(c["boxes"][k]), fill=(TWO if len(c["kids"][k]) == 2 else ONE), stroke="none")
    p.grid()
    p.rect((0, 0, W, H), stroke=INK, sw=1.4)
    p.cutline({"x0": 0, "y0": 0, "w": W, "h": H}, c["cut"]["ax"], c["cut"]["c"])
    for z in c["zs"]:
      j = junction({"x0": 0, "y0": 0}, c["cut"]["ax"], c["cut"]["c"], z)
      p.junction(j[0], j[1])
    for k in range(2):
      for pc in c["kids"][k]:
        for q in (pc["a"], pc["b"]):
          p.dot(q, TWO_D if len(c["kids"][k]) == 2 else ONE_D)
    p.end(s, "s", GOOD); p.end(t, "t", BAD)
    js = [junction({"x0": 0, "y0": 0}, c["cut"]["ax"], c["cut"]["c"], z) for z in c["zs"]]
    jtxt = " and ".join("(%d,%d)|(%d,%d)" % (j[0][0], j[0][1], j[1][0], j[1][1]) for j in js)
    if c["why"] is None:
      caption(el, x, row_y + 10 + PH + 18, "Rank %d: valid, chosen" % (i + 1),
              "Cut x = %d, junctions %s. Priority %s. Children pass shape, feasibility and lookahead."
              % (c["cut"]["c"], jtxt, tuple(c["score"])), PW, GOOD)
    else:
      kid = c["kids"][c["why"]["child"]]
      sg  = lambda q: 1 if (q[0] + q[1]) % 2 == 0 else -1
      cc  = sum(sg(q["a"]) + sg(q["b"]) for q in kid)
      caption(el, x, row_y + 10 + PH + 18, "Rank %d: rejected" % (i + 1),
              "Junctions %s. The two-path child fails the two-path check (%s): its four ports' colors sum to %d, "
              "an even box needs 0." % (jtxt, c["why"]["check"], cc), PW, BAD)

  x = X0 + 2 * COL
  caption(el, x, row_y + 18, "The rule at every box",
          "Candidates: cuts across the long side, then the short side, at positions within 1/8 of the side from the middle; "
          "for each, junction positions along the cut (all of them on cuts up to 24 cells, otherwise those within 3 of the "
          "ends, the middle and the endpoints' positions). Priority: (1) fewer two-path children, (2) fewer two-path "
          "grandchildren the children cannot avoid, (3) cut nearer the middle, (4) long side first, (5) junctions nearer "
          "the ends of the cut. A candidate is valid when each child has sides at least 4 and aspect at most 3, its job is "
          "feasible (one path: IPS, ported from Lean; two paths: decide() of the GitHub R2K2ZZN JS library, not Lean), and it is a leaf or has a valid candidate "
          "itself. No backtracking.", PW + 10)

  Wd = X0 + 3 * COL
  Hd = row_y + 10 + PH + 110
  svg = ('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" font-family="DejaVu Sans, Arial, sans-serif">\n'
         '<rect width="100%%" height="100%%" fill="white"/>\n' % (Wd, Hd, Wd, Hd)) + "\n".join(el) + "\n</svg>\n"
  out = os.path.join(HERE, "fig_design.svg")
  with open(out, "w") as f:
    f.write(svg)
  subprocess.run(["inkscape", out, "--export-type=png", "--export-dpi=150",
                  "--export-filename=" + os.path.join(HERE, "fig_design.png")], check=True, capture_output=True)
  print("wrote fig_design.svg, fig_design.png")

main()
