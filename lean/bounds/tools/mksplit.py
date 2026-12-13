#!/usr/bin/env python3
"""Split a negative certificate (T4 format, header line first) into an info file and n part files.
Usage: mksplit.py neg_file n out_prefix [parts_repr] (parts_repr: explicit (offset, length) list). Writes out_prefix.info (one line 't P' per entry),
out_prefix.part<j>.neg (consecutive entry lines, no header) and prints N and the (offset, length) list.
Untrusted: the Lean checker verifies every part against the info table."""
import sys, ast
neg, n, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
N = 0
with open(neg) as f:
    f.readline()
    for _ in f: N += 1
base, extra = divmod(N, n)
lens = [base + (1 if j < extra else 0) for j in range(n)]
if len(sys.argv) > 4:
    lens = [l for _, l in ast.literal_eval(sys.argv[4])]
    assert len(lens) == n and sum(lens) == N
offs = [sum(lens[:j]) for j in range(n)]
with open(neg) as f, open(out + ".info", "w") as fi:
    f.readline()
    for j in range(n):
        with open(f"{out}.part{j}.neg", "w") as fp:
            for _ in range(lens[j]):
                l = f.readline()
                w = l.split()
                fi.write(f"{w[2]} {w[3]}\n")
                fp.write(l)
print("N", N)
print("parts", [(offs[j], lens[j]) for j in range(n)])
