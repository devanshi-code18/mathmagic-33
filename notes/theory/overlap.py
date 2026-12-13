import sys; sys.path.insert(0,'.')
from hexpol import run
from math import comb
Nmax=int(sys.argv[1])
res,_=run(Nmax)
for N,t in enumerate(res):
    row=[]; G=0
    for e in range(0,N//2+1):
        G+=t.get(e,0)
        V=sum(comb(N,j) for j in range(e+1))
        row.append(6*V-G)
    print(N, row)
