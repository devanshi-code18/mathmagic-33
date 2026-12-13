# piecewise structure of the optimal value V(0,N)(rho) via local polynomials on a grid
import sys
from fractions import Fraction
import sympy as sp
from locpoly import make, peval
x = sp.symbols('x')
def pieces(d, r, grid):
    out = []
    for rho0 in grid:
        V, child = make(rho0)
        val, pol = V(d, r)
        if not out or out[-1][1] != pol: out.append((rho0, pol))
    return out
if __name__ == '__main__':
    Nmax = int(sys.argv[1])
    grid = [Fraction(100+k,100) for k in range(1,100)] + [Fraction(200+5*k,100) for k in range(0,60)] + [Fraction(5+k,1)+Fraction(1,2) for k in range(0,16)] + [Fraction(30),Fraction(100),Fraction(1000)]
    for N in range(1, Nmax+1):
        ps = pieces((0,0,0), N, grid)
        bps = []
        for (r1,p1),(r2,p2) in zip(ps, ps[1:]):
            diff = sp.Poly(list(reversed([ (p2[i] if i<len(p2) else 0)-(p1[i] if i<len(p1) else 0) for i in range(max(len(p1),len(p2)))])), x)
            fac = sp.factor_list(diff.as_expr())
            roots = [rt for rt in sp.Poly(diff, x).real_roots() if float(r1) - 0.06 <= float(rt) <= float(r2) + 0.06]
            bps.append((float(r1), float(r2), [sp.nsimplify(rt) if True else rt for rt in roots], sp.factor(diff.as_expr())))
        print(N, 'pieces', len(ps))
        for b in bps: print('   ', b)
