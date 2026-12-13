# breakpoints of V(0,N) as a function of rho = p/q on a grid up to 1000; exact roots of local polynomial differences
import sys
from fractions import Fraction
import sympy as sp
from locpoly import make
x = sp.symbols('x')
N1, N2 = int(sys.argv[1]), int(sys.argv[2])
grid = sorted(set([Fraction(1000+k*5,1000) for k in range(1,200)] + [Fraction(200+k*2,100) for k in range(0,150)] + [Fraction(5,1)+Fraction(k,10) for k in range(0,150)] + [Fraction(20+k,1) for k in range(0,80)] + [Fraction(100+20*k) for k in range(46)]))
for N in range(N1, N2+1):
    prev = None; out = []
    for g in grid:
        V, child = make(g)
        val, pol = V((0,0,0), N)
        if prev is not None and pol != prev[1]:
            diff = sp.Poly(list(reversed(pol)), x) - sp.Poly(list(reversed(prev[1])), x)
            roots = []
            for fac, m in sp.factor_list(diff.as_expr())[1]:
                for rt in sp.Poly(fac, x).real_roots():
                    if float(prev[0]) - 1e-12 <= float(rt) <= float(g) + 1e-12 and float(rt) > 1: roots.append((str(fac), float(rt)))
            out.append(roots)
        prev = (g, pol)
    print(N, len(out)+1, 'pieces; breakpoints:', [r for rr in out for r in rr], flush=True)
