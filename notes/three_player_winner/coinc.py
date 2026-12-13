# find value coincidences beyond S3 symmetry: states (same r, same M) with equal normalized value at generic rho
import sys
from fractions import Fraction
from collections import defaultdict
from w3 import make, canon
sys.setrecursionlimit(100000)
rho = Fraction(sys.argv[1]); Mmax = int(sys.argv[2]); r = int(sys.argv[3])
F, opt = make(rho.numerator, rho.denominator)
states = sorted({canon((a,b,c)) for a in range(-Mmax,Mmax+1) for b in range(-Mmax,Mmax+1) for c in range(-Mmax,Mmax+1) if abs(a)+abs(b)+abs(c)<=Mmax})
groups = defaultdict(list)
for d in states:
    M = sum(map(abs,d))
    # normalized value: F(d,r) / (product of duel totals at state d, with n_e = |d_e| games)  -> E[max reward] style
    groups[(M, F(d, r))].append(d)
for k, v in groups.items():
    if len(v) > 1: print(k[0], v)
