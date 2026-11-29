# SPDX-License-Identifier: CC0-1.0
#
# build_page.py: aspect.html from page.html.in, inlining the figure SVGs
# and the tiers table (tiers.txt, output of provable/c/tarch tiers 7 2000000 20 150).
#
import os, re

HERE = os.path.dirname(os.path.abspath(__file__))

def svg(name, width=None):
  s = open(os.path.join(HERE, name + ".svg")).read()
  if width:
    s = re.sub(r'width="\d+" height="\d+"', 'width="%d"' % width, s, count=1)
  return s

def tiers():
  rows = [l.split() for l in open(os.path.join(HERE, "tiers.txt")) if re.match(r"^\d\.\d-", l)]
  out = ['<table><tr><th>aspect</th><th>split</th><th>zoom</th><th>U-turn</th><th>arch</th><th>none</th><th>% beyond split, zoom</th></tr>']
  for r in rows:
    n = [int(v) for v in r[1:]]
    tot = sum(n)
    out.append('<tr><td>%s</td>%s<td>%.2f</td></tr>' % (r[0], "".join("<td>%d</td>" % v for v in n), 100.0 * sum(n[2:]) / tot))
  out.append('</table><p class="k">arch: a further step (three corner jobs around a two-path box) tried only in the C checker, not in the rules.</p>')
  return "\n".join(out)

page = open(os.path.join(HERE, "page.html.in")).read()
for f in ["fig_split", "fig_zoom", "fig_hsplit", "fig_classE", "fig_band", "fig_longsplit", "fig_longband", "fig_bandlow", "fig_ringP", "fig_ringO", "fig_ltmap"]:
  page = page.replace("{{%s}}" % f, svg(f))
page = page.replace("{{tiers}}", tiers())
open(os.path.join(HERE, "aspect.html"), "w").write(page)
print("wrote aspect.html", len(page))
