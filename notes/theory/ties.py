import sys; sys.path.insert(0,'.')
from hexpol import *
from collections import defaultdict
Nmax=int(sys.argv[1])
dist={(0,)*6:{0:1}}
for n in range(Nmax+1):
    t=defaultdict(int); tot=defaultdict(int)
    for D,cs in dist.items():
        nz=sum(1 for v in D if v==0)
        for u,c in cs.items():
            tot[u]+=c
            if nz>=2: t[u]+=c
    print(n,'ties',dict(sorted(t.items())))
    nd=defaultdict(lambda: defaultdict(int))
    for D,cs in dist.items():
        for E,inc in children(D):
            cE=canon(E)
            for u,c in cs.items(): nd[cE][u+inc]+=c
    dist=nd
