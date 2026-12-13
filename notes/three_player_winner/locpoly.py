# local value polynomials (in rho = p/q) of each first game at (d, r), with the optimal continuation at rational rho0
import sys
from fractions import Fraction
from functools import lru_cache
from w3 import PAIRS, PN, ORDERS, S, canon
sys.setrecursionlimit(100000)
def padd(a, b):
    n = max(len(a), len(b)); return tuple((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n))
def pshift(a, k): return (0,)*k + tuple(a)
def peval(a, x): 
    s = 0
    for c in reversed(a): s = s*x + c
    return s
def make(rho0):
    @lru_cache(maxsize=None)
    def V(d, r):   # returns (value at rho0, polynomial)
        M = sum(map(abs, d))
        if r == 0:
            Zp = [(), (), ()]
            for s in ORDERS:
                Ss = S(d, s); Zp[s[0]] = padd(Zp[s[0]], pshift((1,), (M+Ss)//2))
            vals = [peval(z, rho0) for z in Zp]
            m = max(vals); x = vals.index(m)
            return m, Zp[x]
        best = None
        for e in range(3):
            val, pol = child(d, r, e)
            if best is None or val > best[0]: best = (val, pol)
        return best
    def child(d, r, e):
        val = 0; pol = ()
        for sg in (1, -1):
            d1 = list(d); d1[e] += sg; d1 = canon(tuple(d1))
            v1, p1 = V(d1, r-1)
            if abs(d[e] + sg) > abs(d[e]): val += v1; pol = padd(pol, p1)
            else: val += rho0 * v1; pol = padd(pol, pshift(p1, 1))
        return val, pol
    return V, child
if __name__ == '__main__':
    rho0 = Fraction(sys.argv[1]); r = int(sys.argv[2]); d = tuple(int(x) for x in sys.argv[3].split(','))
    V, child = make(rho0)
    for e in range(3):
        val, pol = child(d, r, e)
        print(PN[e], float(val), pol)
