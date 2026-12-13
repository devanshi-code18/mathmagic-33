#!/usr/bin/env python3
"""Referee's own K=3 winner-objective solver (independent of T2 code).
State d = (dAB, dAC, dBC): net wins (first minus second). Players A=0, B=1, C=2.
Real model: order s uniform over 6; likelihood of results given s ∝ U^{#better wins} V^{#upsets}, p = U/(U+V).
F(d,0) = max_y sum_{s: top y} U^{(M+S_s)/2} V^{(M-S_s)/2};  F(d,r) = max_e [c+ F(d+e) + c- F(d-e)],
c = 1 if |d_e| grows, U*V if it shrinks.  P_W(3,N) = F(0,N) / (6 (U+V)^N).
Generic over a 'ring' (ints at fixed U,V, or polynomials in x with V=1 compared at x -> infinity)."""
import itertools
from functools import lru_cache
from fractions import Fraction

PAIRS = [(0, 1), (0, 2), (1, 2)]           # d index 0: AB, 1: AC, 2: BC
ORDERS = list(itertools.permutations(range(3)))

def dval(d, i, j):
    """net wins of i over j"""
    if i < j:
        return d[PAIRS.index((i, j))]
    return -d[PAIRS.index((j, i))]

def S_of(d, s):
    return sum(dval(d, s[a], s[b]) for a in range(3) for b in range(a + 1, 3))

def M_of(d):
    return sum(abs(v) for v in d)

def exps(d, y):
    """the two (alpha, beta) exponents (alpha >= beta) of Z_y = x^alpha + x^beta, alpha=(M+S)/2"""
    M = M_of(d)
    es = sorted([(M + S_of(d, s)) // 2 for s in ORDERS if s[0] == y], reverse=True)
    return tuple(es)

def perm_d(d, pm):
    """relabel players: new player pm[i] is old i"""
    nd = [0, 0, 0]
    for t, (i, j) in enumerate(PAIRS):
        a, b = pm[i], pm[j]
        if a < b:
            nd[PAIRS.index((a, b))] += d[t]
        else:
            nd[PAIRS.index((b, a))] -= d[t]
    return tuple(nd)

def canon(d):
    return min(perm_d(d, pm) for pm in ORDERS)

def step(d, t, sign):
    l = list(d); l[t] += sign; return tuple(l)


class FixedX:
    """exact integer DP at x = U/V"""
    def __init__(self, U, V):
        self.U, self.V = U, V
        self.memo = {}

    def Zs(self, d):
        M = M_of(d)
        return [sum(self.U ** a * self.V ** (M - a) for a in exps(d, y)) for y in range(3)]

    def F(self, d, r):
        key = (canon(d), r)
        v = self.memo.get(key)
        if v is not None:
            return v
        if r == 0:
            v = max(self.Zs(d))
        else:
            v = max(self.game_vals(d, r))
        self.memo[key] = v
        return v

    def game_vals(self, d, r):
        UV = self.U * self.V
        out = []
        for t in range(3):
            vals = 0
            for sg in (1, -1):
                nd = step(d, t, sg)
                c = 1 if abs(nd[t]) > abs(d[t]) else UV
                vals += c * self.F(nd, r - 1)
            out.append(vals)
        return out

    def opt_set(self, d, r):
        if r == 0:
            Z = self.Zs(d); m = max(Z)
            return frozenset(y for y in range(3) if Z[y] == m)
        g = self.game_vals(d, r); m = max(g)
        return frozenset(t for t in range(3) if g[t] == m)

    def PW(self, N):
        return Fraction(self.F((0, 0, 0), N), 6 * (self.U + self.V) ** N)


class Poly:
    """polynomials in x with integer coefficients, tuple of coeffs low->high; order = value at x -> infinity"""
    @staticmethod
    def add(a, b):
        n = max(len(a), len(b)); r = [0] * n
        for i, c in enumerate(a): r[i] += c
        for i, c in enumerate(b): r[i] += c
        while len(r) > 1 and r[-1] == 0: r.pop()
        return tuple(r)
    @staticmethod
    def shift(a, k):
        return tuple([0] * k + list(a))
    @staticmethod
    def key(a):
        # compare at infinity: by degree then coefficients from the top
        return (len(a), tuple(reversed(a)))


class AtInfinity:
    """DP with polynomial values, max taken in the x -> infinity order (the liar-optimal piece)"""
    def __init__(self):
        self.memo = {}
    def Z(self, d, y):
        a, b = exps(d, y)
        p = [0] * (a + 1); p[a] += 1; p[b] += 1
        return tuple(p)
    def F(self, d, r):
        key = (canon(d), r)
        v = self.memo.get(key)
        if v is not None:
            return v
        if r == 0:
            v = max((self.Z(d, y) for y in range(3)), key=Poly.key)
        else:
            cands = []
            for t in range(3):
                acc = (0,)
                for sg in (1, -1):
                    nd = step(d, t, sg)
                    f = self.F(nd, r - 1)
                    acc = Poly.add(acc, f if abs(nd[t]) > abs(d[t]) else Poly.shift(f, 1))
                cands.append(acc)
            v = max(cands, key=Poly.key)
        self.memo[key] = v
        return v
