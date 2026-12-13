# check: Z_x (sum of weights of the two orders with x on top) is proportional to sigma(d_xy)*sigma(d_xz),
# sigma(k) = rho^k/(1+rho^k), with a factor independent of x. Exact, random states, random rational rho.
import random, itertools
from fractions import Fraction
from w3 import ORDERS, S, PAIRS
def sig(k, rho): return rho**k/(1+rho**k)
random.seed(1)
for trial in range(2000):
    d = tuple(random.randint(-7,7) for _ in range(3))
    rho = Fraction(random.randint(101,999), random.randint(1,100))
    M = sum(map(abs,d))
    Z = [Fraction(0)]*3
    for s in ORDERS: Z[s[0]] += rho**Fraction(S(d,s)+M, 1) if False else rho**((S(d,s)+M)//2)
    D = {(0,1):d[0],(0,2):d[1],(1,2):d[2]}
    def dd(i,j): return D[(i,j)] if i<j else -D[(j,i)]
    prod = [sig(dd(x,y),rho)*sig(dd(x,z),rho) for x,y,z in [(0,1,2),(1,0,2),(2,0,1)]]
    ratios = set(Z[x]/prod[x] for x in range(3))
    assert len(ratios) == 1, (d, rho)
print('factorization OK on 2000 random states')
