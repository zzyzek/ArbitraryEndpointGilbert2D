# SPDX-License-Identifier: CC0-1.0
#
# fig_loop_steps.py
#
# Step-by-step figure of the search in the top box of the 12 x 8 run from
# s = (10,7) to t = (11,7): every decision in the order js/stgilbert.js made
# it, read from trace_steps.js. The asserts tie each panel to the logged
# events, so a change in the search breaks the script instead of the figure
# silently going stale.
#
# usage: python3 fig_loop_steps.py      writes fig_loop_steps.svg and .png
#

import json, os, subprocess, textwrap

HERE = os.path.dirname(os.path.abspath(__file__))
INST = [12, 8, 10, 7, 11, 7]

INK, CUT, JUN, BAD, GOOD = "#222", "#c0392b", "#e67e22", "#c62828", "#2e7d32"
FILL = {"purple": "#eadcf3", "orange": "#fbe3cc", "green": "#dcefd9",
        "blue": "#dbe8f6", "grey": "#eeeeee"}

def run(script):
  out = subprocess.run(["node", os.path.join(HERE, script)] + [str(v) for v in INST],
                       capture_output=True, text=True, check=True).stdout
  return [json.loads(ln) for ln in out.strip().split("\n")]

def P(o):    return (o["x"], o["y"])
def bk(b):   return (b["x0"], b["y0"], b["w"], b["h"])

class Panel:
  def __init__(self, el, ox, oy, c, w=12, h=8):
    self.el, self.ox, self.oy, self.c, self.w, self.h = el, ox, oy, c, w, h

  def px(self, x):  return self.ox + (x * self.c)
  def py(self, y):  return self.oy + ((self.h - y) * self.c)
  def cx(self, x):  return self.px(x) + (self.c / 2)
  def cy(self, y):  return self.py(y) - (self.c / 2)

  def rect(self, b, fill="none", stroke=INK, sw=1.0, dash=None):
    x0, y0, w, h = b
    ds = ( ' stroke-dasharray="%s"' % dash if dash else "" )
    self.el.append('<rect x="%g" y="%g" width="%g" height="%g" fill="%s" stroke="%s" stroke-width="%g"%s/>'
                   % (self.px(x0), self.py(y0 + h), w * self.c, h * self.c, fill, stroke, sw, ds))

  def grid(self):
    for x in range(self.w + 1):
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="#c8c8c8" stroke-width="0.5"/>'
                     % (self.px(x), self.py(0), self.px(x), self.py(self.h)))
    for y in range(self.h + 1):
      self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="#c8c8c8" stroke-width="0.5"/>'
                     % (self.px(0), self.py(y), self.px(self.w), self.py(y)))

  def pieces(self, boxes, names):
    for b, n in zip(boxes, names):
      self.rect(b, fill=FILL[n], stroke="none")
    self.grid()
    for b in boxes:
      self.rect(b, stroke=CUT, sw=1.8)
    self.rect((0, 0, self.w, self.h), stroke=INK, sw=1.5)

  def line(self, x0, y0, x1, y1, color, sw, dash=None):
    ds = ( ' stroke-dasharray="%s"' % dash if dash else "" )
    self.el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="%s" stroke-width="%g"%s/>' % (x0, y0, x1, y1, color, sw, ds))

  def path(self, cells, color="#1f4e8c", sw=2.0, op=1.0):
    pts = " ".join("%g,%g" % (self.cx(x), self.cy(y)) for x, y in cells)
    self.el.append('<polyline points="%s" fill="none" stroke="%s" stroke-width="%g" stroke-opacity="%g" stroke-linejoin="round" stroke-linecap="round"/>'
                   % (pts, color, sw, op))

  def end(self, q, label, color):
    self.el.append('<circle cx="%g" cy="%g" r="%g" fill="%s" stroke="white" stroke-width="1"/>' % (self.cx(q[0]), self.cy(q[1]), self.c * 0.42, color))
    self.el.append('<text x="%g" y="%g" font-size="10" font-weight="bold" fill="white" text-anchor="middle">%s</text>'
                   % (self.cx(q[0]), self.cy(q[1]) + 3.5, label))

  def junction(self, p, q, label=None, side="left"):
    x0, x1 = min(p[0], q[0]), max(p[0], q[0])
    y0, y1 = min(p[1], q[1]), max(p[1], q[1])
    self.rect((x0, y0, x1 - x0 + 1, y1 - y0 + 1), stroke=JUN, sw=2.2)
    for r in (p, q):
      self.el.append('<circle cx="%g" cy="%g" r="%g" fill="%s"/>' % (self.cx(r[0]), self.cy(r[1]), self.c * 0.2, JUN))
    if label:
      tx = ( self.px(x0) - 3 if (side == "left") else self.px(x1 + 1) + 3 )
      self.text(tx, self.cy((y0 + y1) / 2) + 4, label, size=10, anchor=( "end" if (side == "left") else "start" ),
                color="#a04000", weight="bold")

  def text(self, x, y, s, size=11, anchor="middle", color=INK, weight="normal"):
    self.el.append('<text x="%g" y="%g" font-size="%g" text-anchor="%s" fill="%s" font-weight="%s">%s</text>'
                   % (x, y, size, anchor, color, weight, s))

  def mark(self, ok):
    self.text(self.px(self.w) + 18, self.py(self.h) + 14, ( "&#10003;" if ok else "&#10007;" ), size=18,
              anchor="end", color=( GOOD if ok else BAD ), weight="bold")

def caption(el, x, y, title, body, width, color=INK):
  tl = ( textwrap.wrap(title, int(width / 7.2)) if title else [] )
  for i, ln in enumerate(tl):
    el.append('<text x="%g" y="%g" font-size="11.5" font-weight="bold" fill="%s">%s</text>' % (x, y + (i * 15), color, ln))
  y += 15 * max(0, len(tl) - 1)
  lines = textwrap.wrap(body, int(width / 6.2))
  el.append('<text x="%g" y="%g" font-size="11" fill="%s">' % (x, y + ( 15 if tl else 0 ), INK))
  for i, ln in enumerate(lines):
    el.append('<tspan x="%g" dy="%g">%s</tspan>' % (x, ( 0 if (i == 0) else 14 ), ln))
  el.append('</text>')

def section(el, x, y, s):
  el.append('<text x="%g" y="%g" font-size="14" font-weight="bold" fill="%s">%s</text>' % (x, y, INK, s))

def main():
  ev    = run("trace_steps.js")
  assert (ev[-1]["ev"] == "result") and (ev[-1]["stats"]["zzn_calls"] == 0)
  ev    = ev[:-1]
  final = run("trace_stgilbert.js")[0]["path"]

  # Split the log by template.
  #
  T = []
  for e in ev:
    if e["ev"] == "template": T.append({"t": e, "ev": []})
    elif T:                   T[-1]["ev"].append(e)

  s, t = (INST[2], INST[3]), (INST[4], INST[5])

  # What the log must say for the panels below to be right.
  #
  assert [x["t"]["mode"] for x in T] == ["line"] * 9 + ["loop_rec"]
  assert T[0]["t"]["gilbert"] and (T[0]["t"]["kind"] == 3) and (T[0]["t"]["is"] == T[0]["t"]["it"])
  assert (T[1]["t"]["kind"] == 2) and (T[1]["t"]["is"] == T[1]["t"]["it"])
  assert all( (len(x["ev"]) == 0) for x in T[0:2] )
  moved = T[2:9]
  assert all( (x["t"]["boxes"][0]["x0"] == 11) for x in moved )
  rr = [e for e in moved[0]["ev"] if e["ev"] == "run_reject"]
  assert (len(rr) == 1) and (rr[0]["run"] == 8)
  L  = T[9]["ev"]
  lc = [e for e in L if e["ev"] == "lcand"]
  assert [(P(e["c0"]["x"]), P(e["cL"]["y"]), e["res"]) for e in lc] == \
         [((6, 7), (11, 4), "two_quick"), ((6, 7), (10, 4), "pass"), ((6, 6), (11, 4), "pass")]
  sv = [e for e in L if e["ev"] == "solve"]
  assert len(sv) == 3
  assert L[-1] == {"ev": "solved", "ok": True}

  boxes0 = [bk(b) for b in T[0]["t"]["boxes"]]
  green, orange, purple = boxes0
  el = []

  CW, GAP = 17, 44
  PW, PH  = 12 * CW, 8 * CW
  COL     = PW + GAP
  X0      = 30
  CAPH    = 168

  def at(col, y):
    return X0 + (col * COL), y

  y = 32
  el.append('<text x="%g" y="%g" font-size="16" font-weight="bold" fill="%s">The search in the top box, 12 x 8, from s = (10,7) to t = (11,7), in the order the code ran it</text>' % (X0, y, INK))
  y += 22
  caption(el, X0, y, "",
          "Each panel is one decision. The search stops at the first plan whose pieces are all solved. "
          "Coordinates (x, y), x to the right, y up. Throughout this search every finished plan must have no "
          "straight run longer than 6 cells (the first of two rounds; the second, without that limit, was not needed).",
          4 * COL - GAP)
  y += 48

  # Row 0: the box and the frame.
  #
  section(el, X0, y, "0. The frame"); y += 12
  x, _ = at(0, y)
  p = Panel(el, x, y, CW)
  p.grid(); p.rect((0, 0, 12, 8), stroke=INK, sw=1.5)
  F = T[0]["t"]["F"]
  p.rect((F["px"], F["py"], 1, 1), fill="#999", stroke="#666")
  p.line(p.cx(11), p.cy(0), p.cx(11), p.cy(5), "#555", 2.5)
  p.text(p.cx(11) - 6, p.cy(5) + 2, "a", size=12, anchor="end", color="#555", weight="bold")
  p.line(p.cx(11), p.cy(0), p.cx(6), p.cy(0), "#555", 2.5)
  p.text(p.cx(6), p.cy(0) - 6, "b", size=12, color="#555", weight="bold")
  p.end(s, "s", GOOD); p.end(t, "t", BAD)
  caption(el, x, y + PH + 18, "Best frame",
          "Origin (11,0), major direction a up. Its Gilbert curve would run from (11,0) to (11,7) = t. "
          "Score: s to origin 8, t to far end 0.", PW)

  # Row 1: visit each piece once.
  #
  y += PH + 120
  section(el, X0, y, "1. Try plans that visit each piece once (s's piece first, t's piece last)"); y += 16

  x, _ = at(0, y)
  p = Panel(el, x, y, CW)
  p.pieces(boxes0, ["green", "orange", "purple"])
  p.end(s, "s", GOOD); p.end(t, "t", BAD); p.mark(False)
  caption(el, x, y + PH + 18, "1a. Gilbert cut (three pieces)",
          "s and t are both in the purple piece. No order can visit it both first and last.", PW, BAD)

  x, _ = at(1, y)
  p = Panel(el, x, y, CW)
  p.pieces([bk(b) for b in T[1]["t"]["boxes"]], ["blue", "purple"])
  p.end(s, "s", GOOD); p.end(t, "t", BAD); p.mark(False)
  caption(el, x, y + PH + 18, "1b. The other kind of cut (halves)",
          "s and t are both in the top half. Same problem.", PW, BAD)

  # 1c: the first moved cut, with the path it produced and its run of 8.
  #
  x, _ = at(2, y)
  mb = [bk(b) for b in moved[0]["t"]["boxes"]]
  p  = Panel(el, x, y, CW)
  p.pieces(mb, ["green", "orange", "purple"])
  cells = list(zip(rr[0]["xs"], rr[0]["ys"]))
  p.path(cells, op=0.8, sw=1.6)
  p.rect((11, 0, 1, 8), stroke=BAD, sw=3)
  p.end(s, "s", GOOD); p.end(t, "t", BAD); p.mark(False)
  caption(el, x, y + PH + 18, "1c. Cut moved: column x=11 on its own, split at y 3|4",
          "Now s and t are apart. The plan with Gilbert's junctions is solved, but the path runs straight up "
          "column x=11 for 8 cells (red), more than 6. Its other junctions fail the endpoint checks.", PW, BAD)

  # 1d: the other split heights.
  #
  x, _ = at(3, y)
  p = Panel(el, x, y, CW)
  p.pieces([(0, 0, 11, 8), (11, 0, 1, 8)], ["orange", "grey"])
  for m in moved[1:]:
    yy = m["t"]["boxes"][0]["h"]
    p.line(p.px(11) - 4, p.py(yy), p.px(12) + 4, p.py(yy), CUT, 2.2)
  p.end(s, "s", GOOD); p.end(t, "t", BAD); p.mark(False)
  caption(el, x, y + PH + 18, "1d. The other 6 split heights",
          "Same outcome: column x=11 is again one straight run of 8, or that is already forced before "
          "solving, or the junctions fail the checks.", PW, BAD)

  # Row 2: the loop.
  #
  y += PH + CAPH + 10
  section(el, X0, y, "2. Loop in the Gilbert cut: leave purple, cover orange and green, come back to purple"); y += 16

  def loop_base(col, exit_pair, mid_pair, entry_pair):
    x, _ = at(col, y)
    p = Panel(el, x, y, CW)
    p.pieces(boxes0, ["green", "orange", "purple"])
    p.junction(exit_pair[0], exit_pair[1], "exit", "left")
    if mid_pair:
      p.junction(mid_pair[0], mid_pair[1])
    p.junction(entry_pair[0], entry_pair[1], "entry", "right")
    return p, x

  # 2a: color count.
  #
  e0 = lc[0]
  ex, en = (P(e0["c0"]["x"]), P(e0["c0"]["y"])), (P(e0["cL"]["x"]), P(e0["cL"]["y"]))
  x, _ = at(0, y)
  p = Panel(el, x, y, CW)
  p.pieces(boxes0, ["green", "orange", "purple"])
  for cx in range(6, 12):
    for cy in range(4, 8):
      if ((cx + cy) % 2) == 0:
        p.rect((cx, cy, 1, 1), fill="#b39ccb", stroke="none")
  p.rect(purple, stroke=CUT, sw=1.8)
  p.junction(ex[0], ex[1], "exit", "left")
  p.junction(en[0], en[1], "entry", "right")
  p.end(s, "s", GOOD); p.end(t, "t", BAD); p.mark(False)
  caption(el, x, y + PH + 18, "2a. Exit (6,7), entry (11,4)",
          "Purple has 12 shaded and 12 white cells. Inside purple the path has two parts, s to exit and "
          "entry to t, and colors alternate along each. s and the exit are both white, so that part has "
          "one more white than shaded. The entry is white and t is shaded, so that part is balanced. Total: one white too many. Rejected before solving.", PW, BAD)

  # 2b: no straight cut separates the two parts in purple.
  #
  s1 = sv[0]["segs"]
  ex = (P(s1[0]["b"]), P(s1[1]["a"]))
  md = (P(s1[1]["b"]), P(s1[2]["a"]))
  en = (P(s1[2]["b"]), P(s1[3]["a"]))
  p, x = loop_base(1, ex, md, en)
  p.line(p.px(11), p.py(4), p.px(11), p.py(8), BAD, 2, "4,3")
  p.end(s, "s", GOOD); p.end(t, "t", BAD); p.mark(False)
  caption(el, x, y + PH + 18, "2b. Exit (6,7), entry (10,4)",
          "Passes the checks; orange and green get endpoints they accept. Purple must be cut straight into one box "
          "for s to exit and one for entry to t. s and t share row 7, and the only cut between them (dashed) "
          "leaves the entry (10,4) on s's side. No cut works. The other orange-to-green junctions fail the same way or fail the checks.", PW, BAD)

  # 2c: orange endpoints the same color.
  #
  bad = [e for e in L if (e["ev"] == "shape") and (e["res"] == "rejected") and
         (P(e["jn"][0]["x"]) == (6, 6)) and (P(e["jn"][1]["x"]) == (5, 0))]
  assert (len(bad) == 1) and ("color" in bad[0]["why"])
  p, x = loop_base(2, ((6, 6), (5, 6)), ((5, 0), (6, 0)), ((11, 3), (11, 4)))
  p.end(s, "s", GOOD); p.end(t, "t", BAD); p.mark(False)
  caption(el, x, y + PH + 18, "2c. Exit (6,6), entry (11,4), orange-to-green junction at (5,0)",
          "Orange would run from (5,6) to (5,0). Both cells have the same color, and orange has an even "
          "number of cells, so no path covers it between them. Rejected before solving.", PW, BAD)

  # 2d: success.
  #
  s3 = sv[2]["segs"]
  ex = (P(s3[0]["b"]), P(s3[1]["a"]))
  md = (P(s3[1]["b"]), P(s3[2]["a"]))
  en = (P(s3[2]["b"]), P(s3[3]["a"]))
  assert (ex, md, en) == (((6, 6), (5, 6)), ((5, 1), (6, 1)), ((11, 3), (11, 4)))
  p, x = loop_base(3, ex, md, en)
  p.line(p.px(11), p.py(4), p.px(11), p.py(8), "#6a1b9a", 2.2, "5,3")
  p.path(final, op=0.85, sw=1.6)
  p.end(s, "s", GOOD); p.end(t, "t", BAD); p.mark(True)
  caption(el, x, y + PH + 18, "2d. Same exit and entry, orange-to-green junction at (5,1)",
          "All checks pass. Purple is cut between x=10 and x=11 (dashed): a 5 x 4 box from s to the exit, and "
          "column x=11 from the entry up to t. Each box, and orange and green, is solved by the same search one "
          "level down. Done.", PW, GOOD)

  W = X0 + (4 * COL)
  H = y + PH + CAPH + 36
  svg = ('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" font-family="DejaVu Sans, Arial, sans-serif">\n'
         '<rect width="100%%" height="100%%" fill="white"/>\n' % (W, H, W, H)) + "\n".join(el) + "\n</svg>\n"

  out = os.path.join(HERE, "fig_loop_steps.svg")
  with open(out, "w") as f:
    f.write(svg)
  subprocess.run(["inkscape", out, "--export-type=png", "--export-dpi=150",
                  "--export-filename=" + os.path.join(HERE, "fig_loop_steps.png")],
                 check=True, capture_output=True)
  print("wrote fig_loop_steps.svg, fig_loop_steps.png")

main()
