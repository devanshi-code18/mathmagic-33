# exact thresholds in rho for the optimal game set at one state d with r games left
import sys
from fractions import Fraction
import sympy as sp
from locpoly import make, peval
from w3 import PN
x = sp.symbols('x')
def optset(d, r, rho):
    V, child = make(rho)
    vals = [child(d, r, e) for e in range(3)]
    m = max(v for v,_ in vals)
    return frozenset(e for e in range(3) if vals[e][0] == m), [p for _,p in vals]
def topoly(p): return sp.Poly(list(reversed(p)) if p else [0], x)
def thresholds(d, r, grid):
    sets = [optset(d, r, g) for g in grid]
    out = []
    for i in range(len(grid)-1):
        (s1, p1), (s2, p2) = sets[i], sets[i+1]
        if s1 != s2:
            # candidate polynomials: winner on left vs winner on right
            e1 = min(s1); e2 = min(s2 - s1) if (s2 - s1) else min(s2)
            cands = []
            for (pa, pb) in [(p1[e1], p1[e2]), (p2[e1], p2[e2])]:
                diff = topoly(pa) - topoly(pb)
                for fac, mult in sp.factor_list(diff.as_expr())[1]:
                    fp = sp.Poly(fac, x)
                    for rt in fp.real_roots():
                        if float(grid[i]) <= float(rt) <= float(grid[i+1]): cands.append((sp.factor(fac), rt))
            out.append((float(grid[i]), float(grid[i+1]), '/'.join(PN[e] for e in sorted(s1)), '/'.join(PN[e] for e in sorted(s2)), sorted(set(str(c[0]) for c in cands))))
    return out
if __name__ == '__main__':
    d = tuple(int(v) for v in sys.argv[1].split(','))
    rs = [int(v) for v in sys.argv[2].split(',')]
    grid = [Fraction(100+k,100) for k in range(1,100)] + [Fraction(200+5*k,100) for k in range(0,60)] + [Fraction(5+k,1)+Fraction(1,2) for k in range(0,16)] + [Fraction(30),Fraction(100),Fraction(1000)]
    for r in rs:
        for t in thresholds(d, r, grid): print(d, r, t, flush=True)
