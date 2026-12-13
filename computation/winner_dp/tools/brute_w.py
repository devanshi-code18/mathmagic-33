#!/usr/bin/env python3
"""Brute-force optimum for the winner objective, small K and N, straight from the definition.

State = full win-count matrix w[u][v] (#games u beat v), which is a sufficient statistic for
the likelihood (game order is irrelevant), so no net-result reduction and no symmetry is used.
Value = max over adaptive schedules of sum over outcomes of max_x sum_{s: top(s)=x} P(s, outcomes).
Exact Fractions.  usage: brute_w.py K Nmax
"""
import itertools
import sys
from fractions import Fraction
from functools import lru_cache
from math import factorial

K = int(sys.argv[1])
NMAX = int(sys.argv[2])
orders = list(itertools.permutations(range(K)))
pairs = [(i, j) for i in range(K) for j in range(i + 1, K)]
THIRD = Fraction(1, 3)


def lik(order, w):
    rank = {v: p for p, v in enumerate(order)}
    e_good = 0
    e_bad = 0
    for u in range(K):
        for v in range(K):
            c = w[u * K + v]
            if c:
                if rank[u] < rank[v]:
                    e_good += c
                else:
                    e_bad += c
    return Fraction(2**e_good, 3 ** (e_good + e_bad))


def leaf(w):
    best = Fraction(0)
    for x in range(K):
        s = sum(lik(o, w) for o in orders if o[0] == x)
        best = max(best, s)
    return best / factorial(K)


@lru_cache(maxsize=None)
def V(w, r):
    if r == 0:
        return leaf(w)
    best = Fraction(0)
    for i, j in pairs:
        a = list(w)
        a[i * K + j] += 1
        b = list(w)
        b[j * K + i] += 1
        val = V(tuple(a), r - 1) + V(tuple(b), r - 1)
        best = max(best, val)
    return best


for N in range(NMAX + 1):
    V.cache_clear()
    v = V(tuple([0] * (K * K)), N)
    print(f"{K}\t{N}\t{v}", flush=True)
