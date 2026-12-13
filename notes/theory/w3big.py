import sys, time
sys.setrecursionlimit(100000)
from solve import solve
Nmax=int(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3])
import itertools
from fractions import Fraction
# only compute selected N
for N in [int(x) for x in sys.argv[4].split(',')]:
    t=time.time()
    res=solve(3,N,'W',a,b,verbose=False) if False else None
