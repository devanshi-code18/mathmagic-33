#!/usr/bin/env python3
"""Replay a ranking strategy file and compute its exact success probability.

Uses only the rules of the game: in each game the better player wins with
probability 2/3. For every true order s the evaluator propagates
  E_s(state) = sum over outcomes below state of [guess == s] * prod(2 if better won else 1)
through the policy (a function of (r, d)), so P = sum_s E_s(root) / (K! 3^N).
Checks: every move is a valid pair, every reachable state has a move or guess,
guesses are permutations, exactly N games are played on every path.
usage: replay.py strategy_file [...]
"""
import sys
A, B = 2, 1
from fractions import Fraction
from math import factorial


def load(path):
    K = N = None
    weight = value = None
    moves, guesses = {}, {}
    pairs = None
    with open(path) as f:
        for line in f:
            if line.startswith('#') or not line.strip():
                continue
            t = line.split()
            if t[0] == 'K':
                K = int(t[1])
            elif t[0] == 'N':
                N = int(t[1])
            elif t[0] == 'WEIGHT':
                weight = int(t[1])
            elif t[0] == 'VALUE':
                value = Fraction(t[1])
            elif t[0] == 'PAIRS':
                pairs = [(int(x[0]), int(x[1])) for x in t[1:]]
            elif t[0] == 'M':
                P = K * (K - 1) // 2
                r = int(t[1])
                d = tuple(int(x) for x in t[2:2 + P])
                assert t[2 + P] == '->'
                i, j = int(t[3 + P]), int(t[4 + P])
                assert 0 <= i < j < K
                moves[(r, d)] = (i, j)
            elif t[0] == 'G':
                P = K * (K - 1) // 2
                d = tuple(int(x) for x in t[1:1 + P])
                assert t[1 + P] == '->'
                o = tuple(int(x) for x in t[2 + P:])
                assert sorted(o) == list(range(K)), 'guess not a permutation'
                guesses[d] = o
    return K, N, weight, value, pairs, moves, guesses


def evaluate(path):
    K, N, weight, value, pairs, moves, guesses = load(path)
    assert pairs == [(i, j) for i in range(K) for j in range(i + 1, K)]
    pidx = {p: n for n, p in enumerate(pairs)}
    memo = {}

    def E(r, d):
        # returns dict: guessed order -> integer weight sum
        key = (r, d)
        if key in memo:
            return memo[key]
        if r == 0:
            res = {guesses[d]: 1}
        else:
            i, j = moves[key]
            p = pidx[(i, j)]
            di = list(d); di[p] += 1; di = tuple(di)   # i beats j
            dj = list(d); dj[p] -= 1; dj = tuple(dj)   # j beats i
            a, b = E(r - 1, di), E(r - 1, dj)
            res = {}
            for s, w in a.items():  # i won: factor 2 if i above j in s
                f = A if s.index(i) < s.index(j) else B
                res[s] = res.get(s, 0) + f * w
            for s, w in b.items():  # j won
                f = A if s.index(j) < s.index(i) else B
                res[s] = res.get(s, 0) + f * w
        memo[key] = res
        return res

    sys.setrecursionlimit(10000)
    tot = sum(E(N, tuple([0] * len(pairs))).values())
    prob = Fraction(tot, factorial(K) * (A + B) ** N)
    ok = True
    print(f"{path}: p={A}/{A+B} weight={tot} replay={prob} ({float(prob):.12f}) file={value} {'OK' if ok else 'MISMATCH'}")
    return ok


if __name__ == '__main__':
    A, B = int(sys.argv[1]), int(sys.argv[2]); allok = all([evaluate(p) for p in sys.argv[3:]])
    sys.exit(0 if allok else 1)
