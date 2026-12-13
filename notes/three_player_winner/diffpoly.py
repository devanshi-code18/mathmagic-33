import sys
from fractions import Fraction
import sympy as sp
from locpoly import make
from w3 import PN
x = sp.symbols('x')
rho0 = Fraction(sys.argv[1]); d = tuple(int(v) for v in sys.argv[2].split(',')); rs = [int(v) for v in sys.argv[3].split(',')]
V, child = make(rho0)
for r in rs:
    ps = [sp.Poly(list(reversed(child(d, r, e)[1])), x) for e in range(3)]
    print(d, r, 'AB-AC:', sp.factor((ps[0]-ps[1]).as_expr()), '| AB-BC:', sp.factor((ps[0]-ps[2]).as_expr()), '| AC-BC:', sp.factor((ps[1]-ps[2]).as_expr()))
