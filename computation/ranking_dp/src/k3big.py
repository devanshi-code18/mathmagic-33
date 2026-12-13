#!/usr/bin/env python3
"""K=3 ranking optimum with Python big integers (no 128-bit limit).

Same recursion as rsolve: V(d,0) = 2^{max_s A_s(d)},
V(d,r) = max_pair f+ V(d+e,r-1) + f- V(d-e,r-1), P = V(0,N) / (6 * 3^N).
States: canonical d = (d01, d02, d12) under S_3 x global reversal, ordered by D.
usage: k3big.py Nmax > results/R_K3_big.tsv
"""
import sys
from fractions import Fraction
from itertools import permutations

NMAX = int(sys.argv[1])
PAIRS = [(0, 1), (0, 2), (1, 2)]
PERMS = list(permutations(range(3)))


def mat(d):
    m = [[0] * 3 for _ in range(3)]
    for (i, j), x in zip(PAIRS, d):
        m[i][j] = x; m[j][i] = -x
    return m


def canon(d):
    m = mat(d)
    best = None
    for s in (1, -1):
        for p in PERMS:  # new label of old i is p[i]
            q = [[0] * 3 for _ in range(3)]
            for i in range(3):
                for j in range(3):
                    q[p[i]][p[j]] = s * m[i][j]
            t = (q[0][1], q[0][2], q[1][2])
            if best is None or t < best:
                best = t
    return best


def amax(d):
    m = mat(d)
    return max(sum(max(m[o[a]][o[b]], 0) for a in range(3) for b in range(a + 1, 3)) for o in PERMS)


# enumerate canonical states with D <= NMAX-1 (r >= 1 tables); leaves handled via amax
D1 = NMAX
states = []
seen = set()
for x in range(-D1, D1 + 1):
    for y in range(-(D1 - abs(x)), D1 - abs(x) + 1):
        rz = D1 - abs(x) - abs(y)
        for z in range(-rz, rz + 1):
            c = canon((x, y, z))
            if c not in seen:
                seen.add(c); states.append(c)
states.sort(key=lambda c: (sum(map(abs, c)), c))
index = {c: n for n, c in enumerate(states)}
Dof = [sum(map(abs, c)) for c in states]
# children: for each state and pair, (factor+, child+, factor-, child-)
ch = []
for c in states:
    row = []
    for p in range(3):
        x = c[p]
        cp = list(c); cp[p] = x + 1
        cm = list(c); cm[p] = x - 1
        row.append((1 if x >= 0 else 2, index.get(canon(tuple(cp))), 1 if x <= 0 else 2, index.get(canon(tuple(cm)))))
    ch.append(row)
# r = 0 values on all states with D <= NMAX
V = [2 ** amax(c) for c in states]
cnt = {}
for n, Dd in enumerate(Dof):
    cnt[Dd] = cnt.get(Dd, 0) + 1
prefix = []
s = 0
for Dd in range(NMAX + 2):
    s += cnt.get(Dd, 0); prefix.append(s)
print("K\tN\tweight\tprob\tdecimal")
print(f"3\t0\t1\t1/6\t{1/6:.15f}")
for r in range(1, NMAX + 1):
    n = prefix[NMAX - r]
    W = [0] * n
    for k in range(n):
        b = 0
        for fp, a, fm, m2 in ch[k]:
            v = fp * V[a] + fm * V[m2]
            if v > b:
                b = v
        W[k] = b
    V = W
    w = V[0]
    pr = Fraction(w, 6 * 3 ** r)
    num, den = pr.numerator, pr.denominator
    dec = num * 10 ** 15 // den
    print(f"3\t{r}\t{w}\t{num}/{den}\t0.{dec:015d}", flush=True)
