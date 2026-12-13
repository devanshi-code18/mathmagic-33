#!/usr/bin/env python3
"""Search for a counterexample to the 'Hence' sentence of T2's Corollary 5:
'when a game e is optimal at t for all p, the p-thresholds at which another game joins the optimal set at t are
thresholds of the children of e.'  We look for (t, r, e, f, theta): e optimal at t on the whole grid, f's membership in
the optimal set at t changes at theta, while both children of e have the SAME value polynomial (hence also the same
optimal sets) on both sides of theta."""
import sys
from fractions import Fraction
from w3ref import FixedX, exps, M_of, step, canon
from checks import canon_states, GAMES

class PolyAt:
    """F(d,r) as an integer polynomial in x (V=1), argmax decided by exact evaluation at x0"""
    def __init__(self, x0):
        self.x0 = x0; self.memo = {}
    @staticmethod
    def ev(p, x):
        v = Fraction(0)
        for c in reversed(p): v = v * x + c
        return v
    @staticmethod
    def add(a, b):
        n = max(len(a), len(b)); r = [0] * n
        for i, c in enumerate(a): r[i] += c
        for i, c in enumerate(b): r[i] += c
        return tuple(r)
    def F(self, d, r):
        key = (canon(d), r)
        if key in self.memo: return self.memo[key]
        if r == 0:
            cands = []
            for y in range(3):
                a, b = exps(d, y); p = [0] * (a + 1); p[a] += 1; p[b] += 1; cands.append(tuple(p))
        else:
            cands = [self.G(d, r, t) for t in range(3)]
        best = max(cands, key=lambda p: self.ev(p, self.x0))
        self.memo[key] = best
        return best
    def G(self, d, r, t):
        acc = (0,)
        for sg in (1, -1):
            nd = step(d, t, sg); f = self.F(nd, r - 1)
            acc = self.add(acc, f if abs(nd[t]) > abs(d[t]) else (0,) + f)
        return acc

def search(Rmax):
    grid = [Fraction(n, 20) for n in range(21, 200)] + [Fraction(n, 2) for n in range(20, 80)]
    fxs = {x: FixedX(x.numerator, x.denominator) for x in grid}
    found = 0; tested = 0
    for r in range(2, Rmax + 1):
        for d in canon_states(Rmax - r):
            sets = [fxs[x].opt_set(d, r) for x in grid]
            always = set.intersection(*[set(s) for s in sets])
            for e in always:
                for f in range(3):
                    if f == e: continue
                    for i in range(len(grid) - 1):
                        a, b = grid[i], grid[i + 1]
                        if (f in sets[i]) != (f in sets[i + 1]):
                            tested += 1
                            # bisect exact threshold of f's membership
                            lo, hi = a, b; inlo = f in sets[i]
                            for _ in range(45):
                                mid = (lo + hi) / 2
                                if (f in FixedX(mid.numerator, mid.denominator).opt_set(d, r)) == inlo: lo = mid
                                else: hi = mid
                            dl, dh = lo - (hi - lo) * 4, hi + (hi - lo) * 4
                            same = True
                            for sg in (1, -1):
                                u = step(d, e, sg)
                                if PolyAt(dl).F(u, r - 1) != PolyAt(dh).F(u, r - 1): same = False
                            if same:
                                found += 1
                                if found <= 8:
                                    print(f'COUNTEREXAMPLE: t=(dAB,dAC,dBC)={d} r={r} e={GAMES[e]} (optimal on whole grid) '
                                          f'f={GAMES[f]} joins/leaves at x~{float(lo):.10f}; children of e have identical value polynomials on both sides', flush=True)
    print(f'Cor5 search M+r<={Rmax}: threshold events tested={tested}, counterexamples={found}', flush=True)

if __name__ == '__main__':
    search(int(sys.argv[1]))
