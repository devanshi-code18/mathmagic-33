"""Collate out/*.jsonl into markdown tables (best record per (obj,K,N))."""
import glob
import json
import sys
from fractions import Fraction

from friedman import FRIEDMAN

recs = {}
for f in sorted(glob.glob("out/*.jsonl")):
    for line in open(f):
        try:
            r = json.loads(line)
        except Exception:
            continue
        if "value" not in r or "obj" not in r:
            continue
        k = (r["obj"], r["K"], r["N"])
        if k in recs and recs[k]["value"] != r["value"]:
            print("INTERNAL DISAGREEMENT", k, recs[k]["value"], r["value"], file=sys.stderr)
            sys.exit(1)
        recs[k] = r

for obj in ("R", "W"):
    print(f"\n## {obj}\n")
    print("| K | N | exact optimum | decimal | Friedman | vs Friedman |")
    print("|---|---|---|---|---|---|")
    for (o, K, N) in sorted(k for k in recs if k[0] == obj):
        r = recs[(o, K, N)]
        f = FRIEDMAN[obj].get((K, N))
        fs = f"{f.numerator}/{f.denominator}" if f is not None else "-"
        print(f"| {K} | {N} | {r['value']} | {float(Fraction(r['value'])):.6f} | {fs} | {r['cmp']} |")
missing = [k for o in ("R", "W") for k in FRIEDMAN[o] if (o,) + k not in recs]
print("\nFriedman entries not yet computed:", sorted(missing) if missing else "none")
bad = [k for k, r in recs.items() if r["cmp"] not in ("equal", "n/a")]
print("Discrepancies vs Friedman:", bad if bad else "none")
