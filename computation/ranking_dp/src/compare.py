#!/usr/bin/env python3
"""Compare solver results (results/R_K*.tsv) with Friedman's best-known R table."""
import glob, sys
from fractions import Fraction
fr = {}
for line in open(sys.argv[1] if len(sys.argv) > 1 else 'src/friedman_R.txt'):
    if line.startswith('#') or not line.strip(): continue
    k, n, v = line.split(); fr[(int(k), int(n))] = Fraction(v)
res = {}
for f in glob.glob('results/R_K*.tsv'):
    if 'noneg' in f: continue
    for line in open(f):
        t = line.split('\t')
        if t[0] == 'K': continue
        res[(int(t[0]), int(t[1]))] = Fraction(t[3])
bad = 0
for key in sorted(fr):
    if key not in res: print(key, 'missing'); bad += 1; continue
    a, b = res[key], fr[key]
    st = 'equal' if a == b else ('Friedman below optimum' if b < a else 'Friedman ABOVE optimum (impossible)')
    if a != b: bad += 1
    print(f"K={key[0]} N={key[1]}  opt={a}  friedman={b}  {st}")
print('discrepancies:', bad)
