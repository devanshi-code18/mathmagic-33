# on-path top breakpoints of V(0,N) for rho in [lo, 1e4], log grid; reports pieces of the local polynomial of V(0,N)
import sys
from fractions import Fraction
from locpoly import make
N1, N2, lo = int(sys.argv[1]), int(sys.argv[2]), Fraction(sys.argv[3])
grid = []
g = lo
while g < 10000:
    grid.append(g); g = g * Fraction(21,20); g = Fraction(round(g*100), 100)
for N in range(N1, N2+1):
    prev = None; bps = []
    for g in grid:
        V, child = make(g)
        val, pol = V((0,0,0), N)
        if prev is not None and pol != prev[1]: bps.append((float(prev[0]), float(g)))
        prev = (g, pol)
    print(N, 'breakpoint brackets above', float(lo), ':', bps, flush=True)
