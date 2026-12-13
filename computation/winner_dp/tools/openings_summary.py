#!/usr/bin/env python3
"""Summarise optimal second games (after A beats B in game 1) from results/openings_W_K*.txt."""
import glob
import re
import sys

res_dir = sys.argv[1] if len(sys.argv) > 1 else "results"


def cls(p):
    a, b = p
    if p == "AB":
        return "rematch"
    if a == "A":
        return "winner-new"
    if a == "B":
        return "loser-new"
    return "new-new"


rows = {}
for path in sorted(glob.glob(f"{res_dir}/openings_W_K*.txt") + glob.glob(f"{res_dir}/openings_lm_W_K*_N*.txt")):
    cur = None
    for line in open(path):
        m = re.match(r"K=(\d+) N=(\d+)", line)
        if m:
            cur = (int(m.group(1)), int(m.group(2)))
            continue
        m = re.match(r"\s+depth 1 d=\[1(,0)*\] optimal: (.*)", line)
        if m and cur:
            c = sorted({cls(p) for p in m.group(2).split()}, key=["rematch", "winner-new", "loser-new", "new-new"].index)
            rows[(cur[0], cur[1])] = ", ".join(c)
print("K\tN\toptimal game 2 after A beats B")
for (k, n), c in sorted(rows.items()):
    print(f"{k}\t{n}\t{c}")
