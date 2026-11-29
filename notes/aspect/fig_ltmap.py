# SPDX-License-Identifier: CC0-1.0
#
# fig_ltmap.py
#
# Figure for notes/aspect/aspect.html: for a fixed end s in a long box, the
# step the deterministic rules take for every other end t (cut, band, ring,
# or a one-interior job when t is next to a corner). The steps come from the
# C copy of the rules (provable/c/tlong ldmap), which mirrors
# Long.longPath in lean/StGilbert/Long.lean.
#
# usage: python3 fig_ltmap.py   (needs provable/c/tlong and inkscape)
#        writes fig_ltmap.svg and fig_ltmap.png next to this script
#

import os, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
TL = os.path.join(HERE, "..", "..", "provable", "c", "tlong")
INK, MUTED, GRID = "#222", "#555", "#e3e3e3"

# Categorical slots 1-3 of the reference palette (validated all-pairs,
# light surface); one-interior jobs in a neutral grey. Letters in the
# band and ring cells carry the identity as well as the colour.
#
CAT = {
  "S": ("#2a78d6", "",  "cut across between s and t"),
  "b": ("#eb6834", "b", "band (three pieces side by side)"),
  "m": ("#eb6834", "b", None),
  "o": ("#1baf7a", "r", "ring (two-path box holding s and t)"),
  "p": ("#1baf7a", "r", None),
  "k": ("#8a8984", "k", "t next to a corner: one-interior job"),
}

def ldmap(U, V, s):
  out = subprocess.run([TL, "ldmap", str(U), str(V), str(s[0]), str(s[1])],
                       capture_output=True, text=True, check=True).stdout.split("\n")
  rows = [r for r in out if r]
  assert len(rows) == V
  return { (x, V - 1 - i): ch for i, r in enumerate(rows) for x, ch in enumerate(r) }

def panel(el, ox, oy, U, V, cs, s, title):
  M = ldmap(U, V, s)
  el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="14" font-weight="bold" fill="%s">%s</text>' %
            (ox, oy - 8, INK, title))
  for (x, y), ch in M.items():
    px, py = ox + x * cs, oy + (V - 1 - y) * cs
    if ch in CAT:
      col, lab, _ = CAT[ch]
      el.append('<rect x="%g" y="%g" width="%g" height="%g" fill="%s"/>' % (px, py, cs, cs, col))
      if lab:
        el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="%d" font-weight="bold" fill="white" text-anchor="middle">%s</text>' %
                  (px + cs / 2, py + cs * 0.78, int(cs * 0.8), lab))
    elif ch == "X":
      el.append('<rect x="%g" y="%g" width="%g" height="%g" fill="%s"/>' % (px, py, cs, cs, INK))
      el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="%d" font-weight="bold" fill="white" text-anchor="middle">s</text>' %
                (px + cs / 2, py + cs * 0.78, int(cs * 0.85)))
    elif ch != ".":
      raise SystemExit("unexpected step %r at %s (no path?)" % (ch, (x, y)))
  for x in range(U + 1):
    el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="%s" stroke-width="0.5"/>' % (ox + x * cs, oy, ox + x * cs, oy + V * cs, GRID))
  for y in range(V + 1):
    el.append('<line x1="%g" y1="%g" x2="%g" y2="%g" stroke="%s" stroke-width="0.5"/>' % (ox, oy + y * cs, ox + U * cs, oy + y * cs, GRID))
  el.append('<rect x="%g" y="%g" width="%g" height="%g" fill="none" stroke="%s" stroke-width="1.5"/>' % (ox, oy, U * cs, V * cs, INK))
  # row numbers of s, on the left
  el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="11" fill="%s" text-anchor="end">y=%d</text>' %
            (ox - 4, oy + (V - 1 - s[1]) * cs + cs * 0.8, MUTED, s[1]))

def main():
  U, V, cs = 20, 46, 11
  ends = [((10, 23), "s = (10, 23)"), ((9, 2), "s = (9, 2)"), ((4, 6), "s = (4, 6)")]
  gap, mx, my = 70, 40, 70
  el = []
  for i, (s, title) in enumerate(ends):
    panel(el, mx + i * (U * cs + gap), my, U, V, cs, s, title)
  W = mx + len(ends) * (U * cs + gap) - gap + 20
  ly = my + V * cs + 24
  x = mx
  for ch in ["S", "b", "o", "k"]:
    col, lab, text = CAT[ch]
    el.append('<rect x="%g" y="%g" width="14" height="14" fill="%s"/>' % (x, ly, col))
    if lab:
      el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="11" font-weight="bold" fill="white" text-anchor="middle">%s</text>' % (x + 7, ly + 11, lab))
    el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="12" fill="%s">%s</text>' % (x + 20, ly + 11, INK, text))
    x += 20 + 7 * len(text) + 24
    if x > W - 200:
      x, ly = mx, ly + 22
  ly += 22
  el.append('<text x="%g" y="%g" font-family="sans-serif" font-size="12" fill="%s">white: t has the same checkerboard colour as s; in a box with an even number of cells no Hamiltonian path joins them</text>' % (mx, ly + 11, MUTED))
  H = ly + 30
  head = ('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">'
          '<rect width="100%%" height="100%%" fill="white"/>'
          '<text x="%g" y="24" font-family="sans-serif" font-size="16" font-weight="bold" fill="%s">Which step joins s to t: 20 x 46 box (aspect 2.3)</text>'
          '<text x="%g" y="44" font-family="sans-serif" font-size="12" fill="%s">steps of the deterministic rules (Long.lean, via the C copy tlong ldmap); every cell t is a separate end pair</text>'
          % (W, H, W, H, mx, INK, mx, MUTED))
  path = os.path.join(HERE, "fig_ltmap.svg")
  open(path, "w").write(head + "".join(el) + "</svg>\n")
  subprocess.run(["inkscape", path, "--export-type=png", "--export-dpi=110",
                  "--export-filename=" + os.path.join(HERE, "fig_ltmap.png")], check=True, capture_output=True)
  print("wrote fig_ltmap.svg/.png")

if __name__ == "__main__":
  main()
