#!/usr/bin/env python3
"""Compare solver values (results/values_W_K*.tsv) with Friedman's best-known W table."""
import glob
import sys
from fractions import Fraction

res_dir = sys.argv[1] if len(sys.argv) > 1 else "results"
fr = {}
for line in open("data/friedman_W.txt"):
    line = line.strip()
    if not line or line.startswith("#"):
        continue
    k, n, v = line.split()
    fr[(int(k), int(n))] = Fraction(v)

ours = {}
for path in sorted(glob.glob(f"{res_dir}/values_W_K*.tsv")):
    for i, line in enumerate(open(path)):
        if i == 0:
            continue
        k, n, F, num, den, dec = line.split("\t")
        ours[(int(k), int(n))] = Fraction(int(num), int(den))

print("K\tN\toptimum\tdecimal\tFriedman\tstatus")
for key in sorted(set(ours) | set(fr)):
    o = ours.get(key)
    f = fr.get(key)
    if o is None:
        st = "not computed"
    elif f is None:
        st = "new"
    elif o == f:
        st = "equal"
    elif o > f:
        st = "BETTER (optimum exceeds Friedman)"
    else:
        st = "FRIEDMAN IMPOSSIBLE (claimed above optimum)"
    od = f"{float(o):.6f}" if o is not None else "-"
    print(f"{key[0]}\t{key[1]}\t{o if o is not None else '-'}\t{od}\t{f if f is not None else '-'}\t{st}")
