# independent check: symbolic piecewise F(d,r) vs exact rational DP (w3.make) at random rational rho, incl. points near breakpoints
import sys, pickle, random
from fractions import Fraction
import flint
from pw import Alg, PW, peval
from w3 import make, canon
R = int(sys.argv[1]); ntest = int(sys.argv[2])
D = pickle.load(open(f'w3pw_R{R}.pkl','rb'))
from pwio import parsepoly
cache = {}
def toPW(ser):
    bps = [Alg(parsepoly(f), i) for f, i in ser[0]]
    polys = [flint.fmpz_poly(c) for c in ser[1]]
    return PW(bps, polys)
random.seed(7)
keys = list(D['F'].keys())
bad = 0
pts = [Fraction(random.randint(1001, 9000), 1000) for _ in range(ntest)] + [Fraction(2), Fraction(3), Fraction(4), Fraction(5), Fraction(3,2)]
for rho in pts:
    F, opt = make(rho.numerator, rho.denominator)
    for k in random.sample(keys, min(400, len(keys))):
        d, r = k
        h = toPW(D['F'][k])
        sym = h.eval(rho)
        ex = Fraction(F(d, r), rho.denominator ** (r + sum(map(abs, d))))
        if sym != ex: bad += 1; print('MISMATCH', k, rho, sym, ex)
print('checked', len(pts), 'rho values x 400 states; mismatches:', bad)
