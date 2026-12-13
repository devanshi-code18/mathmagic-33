#!/usr/bin/env python3
"""Merge values_lm_W_K*_N*.tsv (low-memory solver, one parity per file) into values_W_K*.tsv.
Rows present in both must agree exactly (else abort)."""
import glob
import re
import sys

res = sys.argv[1] if len(sys.argv) > 1 else "results"
HDR = "K\tN\tF\tnum\tden\tdecimal"


def read(path):
    rows = {}
    for i, line in enumerate(open(path)):
        if i == 0 or not line.strip():
            continue
        t = line.rstrip("\n").split("\t")
        rows[(int(t[0]), int(t[1]))] = t
    return rows


by_k = {}
for p in glob.glob(f"{res}/values_W_K*.tsv"):
    k = int(re.search(r"values_W_K(\d+)\.tsv", p).group(1))
    by_k[k] = read(p)
conflicts = 0
for p in sorted(glob.glob(f"{res}/values_lm_W_K*_N*.tsv")):
    k = int(re.search(r"_K(\d+)_", p).group(1))
    cur = by_k.setdefault(k, {})
    for key, t in read(p).items():
        if key in cur and cur[key][2] != t[2]:
            print("CONFLICT", p, key, cur[key][2], t[2])
            conflicts += 1
        cur[key] = t
if conflicts:
    sys.exit(1)
for k, rows in by_k.items():
    with open(f"{res}/values_W_K{k}.tsv", "w") as f:
        f.write(HDR + "\n")
        for key in sorted(rows):
            f.write("\t".join(rows[key]) + "\n")
print("merged", {k: max(n for _, n in rows) for k, rows in sorted(by_k.items())})
