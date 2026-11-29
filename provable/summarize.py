# SPDX-License-Identifier: CC0-1.0
#
# summarize.py
#
# Table of closure-run results (run_closure.js JSON lines).
#
# usage: python3 summarize.py results/*.jsonl
#

import json, sys

tot = {"ok": 0, "stuck": 0, "invalid": 0}
print("%-12s %-10s %8s %6s %6s %5s %8s  %s" % ("file", "size", "n", "stuck", "inval", "run", "D", "two-path/depth (all non-leaf; long side >= 24)"))
for fn in sys.argv[1:]:
  for ln in open(fn):
    d = json.loads(ln)
    a = d["agg"]
    c = d["counts"]
    for k in tot:
      tot[k] += c.get(k, 0)
    print("%-12s %-10s %8d %6d %6d %5d %8.2f  %d; %s%s" % (
      fn.split("/")[-1][:12], "%dx%d" % tuple(d["size"]), d["n"], c["stuck"], c["invalid"], a["maxrun"],
      a["dil"], a["two"], a.get("two24", "-"), "" if d.get("dil_kind", "all pairs") == "all pairs" else "   (D over index gap <= 4096)"))
    for e in d["examples"]:
      print("    %s s=%s t=%s box %s pieces %s" % (e["status"], e["s"], e["t"], e["B"], e["pieces"]))
print("total ok %d, stuck %d, invalid %d" % (tot["ok"], tot["stuck"], tot["invalid"]))
