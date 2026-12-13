import sys
from k3poly import run
from math import comb
mode=sys.argv[1]; Nmax=int(sys.argv[2]); a=int(sys.argv[3]) if len(sys.argv)>3 else 2; b=int(sys.argv[4]) if len(sys.argv)>4 else 1
for N in range(Nmax+1):
    v,poly,t=run(N,mode,a,b)
    js=sorted((N-k,c) for k,c in poly.items())
    print(N,'ties',t,' '.join(f"j{j}:{c}{'*' if c==6*comb(N,j) else ''}" for j,c in js),flush=True)
