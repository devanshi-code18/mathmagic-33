"""Generate REPORT.md: M2 verification summary (exact values, agreements, replays)."""
import glob
import json
from fractions import Fraction

from friedman import FRIEDMAN

recs = {}
engines = {}
for f in sorted(glob.glob("out/*.jsonl")):
    for line in open(f):
        try:
            r = json.loads(line)
        except Exception:
            continue
        if "value" not in r or "obj" not in r:
            continue
        k = (r["obj"], r["K"], r["N"])
        if k in recs and recs[k] != r["value"]:
            raise SystemExit(f"INTERNAL DISAGREEMENT {k}: {recs[k]} vs {r['value']} ({f})")
        recs[k] = r["value"]
        engines.setdefault(k, set()).add(r.get("engine", "core"))

m1 = {("R",) + tuple(map(int, k.split(","))): v for k, v in json.load(open("m1_R_values.json")).items()}
m3 = {("W",) + tuple(map(int, k.split(","))): v for k, v in json.load(open("m3_W_values.json")).items()}
ext = {**m1, **m3}

L = []
L.append("# M2 independent verification, Math Magic #33\n")
L.append("All values exact (integer DP; posterior by Bayes from game counts; no net-result reduction).\n")

# Friedman
for obj in ("R", "W"):
    fr = FRIEDMAN[obj]
    eq = [k for k in fr if recs.get((obj,) + k) == f"{fr[k].numerator}/{fr[k].denominator}"]
    ne = [k for k in fr if (obj,) + k in recs and k not in eq]
    miss = [k for k in fr if (obj,) + k not in recs]
    L.append(f"- Friedman {obj}: {len(eq)}/{len(fr)} entries equal the exact optimum; "
             f"discrepancies {sorted(ne) or 'none'}; not computed {sorted(miss) or 'none'}.")
L.append("")

# agreement tables
for obj, other, name in (("R", m1, "M1"), ("W", m3, "M3")):
    L.append(f"## {obj}: M2 vs {name}\n")
    L.append(f"| K | N with M2 = {name} | M2-only N | {name} max N | disagreements |")
    L.append("|---|---|---|---|---|")
    for K in range(2, 10):
        mine = sorted(N for (o, k, N) in recs if o == obj and k == K)
        if not mine:
            continue
        agree = [N for N in mine if other.get((obj, K, N)) == recs[(obj, K, N)]]
        dis = [N for N in mine if (obj, K, N) in other and other[(obj, K, N)] != recs[(obj, K, N)]]
        only = [N for N in mine if (obj, K, N) not in other]
        omax = max([N for (o, k, N) in other if k == K], default="-")

        def rng(xs):
            if not xs:
                return "-"
            out, s, p = [], xs[0], xs[0]
            for x in xs[1:]:
                if x == p + 1:
                    p = x
                    continue
                out.append(f"{s}..{p}" if s != p else f"{s}")
                s = p = x
            out.append(f"{s}..{p}" if s != p else f"{s}")
            return ", ".join(out)
        L.append(f"| {K} | {rng(agree)} | {rng(only)} | {omax} | {dis or 'none'} |")
    L.append("")

# replays
try:
    rs = [json.loads(l) for l in open("out/m3_dag_replays.txt")]
    L.append(f"- M3 DAG policies replayed: {len(rs)}, equal to M3's claims: {sum(r.get('match', False) for r in rs)}.")
except FileNotFoundError:
    pass
L.append("")
open("REPORT_AUTO.md", "w").write("\n".join(L) + "\n")
print("\n".join(L))
