#!/usr/bin/env python3
"""Rewrite the decimal column of values_W_K*.tsv from the exact fraction (12 digits, truncated)."""
import glob, sys
for path in glob.glob((sys.argv[1] if len(sys.argv) > 1 else "results") + "/values_W_K*.tsv"):
    lines = open(path).read().splitlines()
    out = [lines[0]]
    for line in lines[1:]:
        k, n, F, num, den, dec = line.split("\t")
        q = int(num) * 10**12 // int(den)
        out.append("\t".join([k, n, F, num, den, f"{q // 10**12}.{q % 10**12:012d}"]))
    open(path, "w").write("\n".join(out) + "\n")
