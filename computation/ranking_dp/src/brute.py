#!/usr/bin/env python3
"""Brute-force reference for the ranking objective (R), no d-reduction.

Optimal weight W(K,N) = max over adaptive strategies of
  sum over leaves of max_s prod_games (2 if s ranks the winner above the loser else 1),
P = W / (K! 3^N).  Memo key = multiset of (winner, loser) results so far
(the leaf weight is a product over games, so order of games is irrelevant).
usage: brute.py K N
"""
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import factorial

K, NMAX = int(sys.argv[1]), int(sys.argv[2])
orders = [tuple(p) for p in permutations(range(K))]
rank = [{x: i for i, x in enumerate(o)} for o in orders]
pairs = [(i, j) for i in range(K) for j in range(i + 1, K)]


def solve(N):
    @lru_cache(maxsize=None)
    def W(games):
        r = N - len(games)
        if r == 0:
            best = 0
            for rk in rank:
                w = 1
                for (a, b) in games:
                    if rk[a] < rk[b]:
                        w *= 2
                best = max(best, w)
            return best
        best = 0
        for (i, j) in pairs:
            v = W(tuple(sorted(games + ((i, j),)))) + W(tuple(sorted(games + ((j, i),))))
            best = max(best, v)
        return best
    return W(())


for N in range(NMAX + 1):
    w = solve(N)
    print(K, N, w, Fraction(w, factorial(K) * 3 ** N), flush=True)
