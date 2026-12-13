#!/usr/bin/env python3
"""Compare Lean-computed hDP root values with Friedman's best-known values.
P = v / (K! 3^N). Usage: compare.py vals.txt  (lines: R|W K N v)"""
import sys, re
from fractions import Fraction
from math import factorial
from pathlib import Path

repository = Path(__file__).resolve().parents[3]
fr = {}
for line in (repository / 'computation/ranking_dp/results/friedman_compare.txt').read_text().splitlines():
    m = re.match(r'K=(\d+) N=(\d+)\s+opt=\S+\s+friedman=(\S+)', line)
    if m: fr[('R', int(m[1]), int(m[2]))] = Fraction(m[3])
for line in (repository / 'computation/winner_dp/data/friedman_W.txt').read_text().splitlines():
    if line.startswith('#') or not line.strip(): continue
    k, n, v = line.split(); fr[('W', int(k), int(n))] = Fraction(v)
seen = set()
for f in sys.argv[1:]:
    for line in open(f):
        p = line.split()
        if len(p) != 4 or p[0] not in 'RW': continue
        t, K, N, v = p[0], int(p[1]), int(p[2]), int(p[3])
        P = Fraction(v, factorial(K) * 3**N)
        key = (t, K, N); seen.add(key)
        f0 = fr.get(key)
        st = 'n/a' if f0 is None else ('equal' if f0 == P else ('BETTER' if P > f0 else 'FRIEDMAN>OPT?'))
        print(f"{t} K={K} N={N} v={v} P={P} ({float(P):.6f}) friedman={f0} {st}")
missing = sorted(k for k in fr if k not in seen)
print(f"# Friedman entries covered: {len(fr)-len(missing)}/{len(fr)}; missing: {missing}")
