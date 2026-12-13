#!/usr/bin/env python3
"""Summary table of results/R_K*.tsv (exact fraction, decimal, Friedman comparison)."""
import glob, sys
from fractions import Fraction
from decimal import Decimal, getcontext
getcontext().prec = 40
fr = {}
for line in open('src/friedman_R.txt'):
    if line.startswith('#') or not line.strip(): continue
    k, n, v = line.split(); fr[(int(k), int(n))] = Fraction(v)
rows = []
for f in sorted(glob.glob('results/R_K*.tsv')):
    if 'noneg' in f: continue
    for line in open(f):
        t = line.rstrip('\n').split('\t')
        if t[0] == 'K': continue
        rows.append((int(t[0]), int(t[1]), Fraction(t[3]), t[5] if len(t) > 5 else ''))
rows.sort()
def types(o):
    if not o or o == '-': return '-'
    ts = []
    for pr in o.split(','):
        t = 'rematch' if pr == 'AB' else ('winner-new' if pr[0] == 'A' else ('loser-new' if pr[0] == 'B' else 'fresh'))
        if t not in ts: ts.append(t)
    return '+'.join(ts)
print('| K | N | optimum | decimal | vs Friedman | optimal 2nd games after A beats B |')
print('|---|---|---|---|---|---|')
for k, n, v, o in rows:
    dec = Decimal(v.numerator) / Decimal(v.denominator)
    if (k, n) in fr:
        b = fr[(k, n)]
        st = 'equal' if b == v else ('better (Friedman lower)' if b < v else 'Friedman impossible')
    else:
        st = 'new'
    print(f'| {k} | {n} | {v} | {dec:.12f} | {st} | {types(o)} |')
