#!/usr/bin/env python3
"""Build results/SUMMARY.md: every exact W optimum computed, with Friedman and M2 comparisons and optimal game 2."""
import glob
import re
from fractions import Fraction


def table(path, k_col=0, n_col=1, v_col=2):
    out = {}
    for line in open(path):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        t = line.split()
        out[(int(t[0]), int(t[1]))] = Fraction(t[2])
    return out


fr = table("data/friedman_W.txt")
try:
    m2 = table("data/m2_W.txt")
except FileNotFoundError:
    m2 = {}
ours = {}
for p in glob.glob("results/values_W_K*.tsv"):
    for i, line in enumerate(open(p)):
        if i == 0:
            continue
        t = line.rstrip("\n").split("\t")
        ours[(int(t[0]), int(t[1]))] = Fraction(int(t[3]), int(t[4]))
g2 = {}
try:
    for i, line in enumerate(open("results/openings_summary_W.tsv")):
        if i == 0:
            continue
        k, n, c = line.rstrip("\n").split("\t")
        g2[(int(k), int(n))] = c
except FileNotFoundError:
    pass


def dec(x, d=6):
    q = (x.numerator * 10**d * 2 + x.denominator) // (2 * x.denominator)  # rounded
    return f"{q // 10**d}.{q % 10**d:0{d}d}"


lines = ["# Winner objective (W): exact optima", "",
         "P(K,N) = max over adaptive N-game schedules of P(final guess is the best player), p = 2/3.",
         "All values exact (CHECKED: DP + literal-model replay of an optimal strategy). Decimals rounded to 6 places.",
         "Friedman: equal / BETTER / IMPOSSIBLE (Friedman claims more than the optimum). M2: independent implementation.", ""]
for k in sorted({k for k, _ in ours}):
    lines += [f"## K = {k}", "", "| N | exact | decimal | Friedman | M2 | optimal game 2 (after A beats B) |", "|---|---|---|---|---|---|"]
    for n in sorted(n for kk, n in ours if kk == k):
        o = ours[(k, n)]
        f = fr.get((k, n))
        fs = "-" if f is None else ("equal" if f == o else ("BETTER" if o > f else "IMPOSSIBLE"))
        m = m2.get((k, n))
        ms = "-" if m is None else ("agree" if m == o else "DISAGREE")
        lines.append(f"| {n} | {o} | {dec(o)} | {fs} | {ms} | {g2.get((k, n), '-')} |")
    lines.append("")
open("results/SUMMARY.md", "w").write("\n".join(lines) + "\n")
print("wrote results/SUMMARY.md", len(ours), "entries")
