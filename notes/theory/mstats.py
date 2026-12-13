import sys; sys.path.insert(0,'.')
from hexpol import children, canon
from collections import defaultdict
from math import comb
# track full u-profile (not normalized) to get w; use canonical D plus S* tracking
def ws(D):
    # D profile normalized min 0; antipodal sum = S*
    S=D[0]+D[3]
    # |w| values: for antipodal pair i,i+3: S_{v_i}=S-2D_i, |w_i| = |S-2D_i|
    return sorted([abs(S-2*D[i]) for i in range(3)], reverse=True)
Nmax=int(sys.argv[1])
dist={(0,)*6:1}
for N in range(Nmax):
    nd=defaultdict(int)
    for D,c in dist.items():
        for E,inc in children(D): nd[canon(E)]+=c
    dist=nd
m2d=defaultdict(int); m3d=defaultdict(int); m1d=defaultdict(int)
for D,c in dist.items():
    m1,m2,m3=ws(D); m1d[m1]+=c; m2d[m2]+=c; m3d[m3]+=c
print('N',Nmax)
print('m1',dict(sorted(m1d.items())))
print('m2',dict(sorted(m2d.items())))
print('m3',dict(sorted(m3d.items())))
print('SRW |X| counts',{k:(comb(Nmax,(Nmax+k)//2)*(2 if k else 1)) for k in range(Nmax%2,Nmax+1,2)})
