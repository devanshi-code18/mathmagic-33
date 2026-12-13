# envpieces.py file N : upper envelope of the root candidate set over w in (1, inf), located on the rational grid
# w = a/b (b = 16, a = 17..3200, plus w = 1 + 2^-k); exact integer evaluation; prints consecutive maximisers and
# the exact difference polynomial at each switch.
import sys
f=sys.argv[1]; N=int(sys.argv[2])
for line in open(f):
    t=line.split('|'); h=t[0].split()
    if int(h[3])==N: polys=[list(map(int,x.split())) for x in t[1:] if x.strip()]
print('candidates', len(polys))
def G(F,a,b):
    n=len(F)-1; return sum(c*a**i*b**(n-i) for i,c in enumerate(F))
grid=[(2**k+1,2**k) for k in range(12,3,-1)]+[(a,16) for a in range(17,3201)]
seq=[]
for a,b in grid:
    vals=[G(F,a,b) for F in polys]; m=max(vals); am=[i for i,v in enumerate(vals) if v==m]
    if not seq or seq[-1][1]!=am: seq.append(((a,b),am))
for (w,am) in seq: print('from w=%d/%d (%.4f): argmax %s' % (w[0],w[1],w[0]/w[1], am[:8]))
for (w1,a1),(w2,a2) in zip(seq,seq[1:]):
    if set(a1)&set(a2): continue
    d=[x-y for x,y in zip(polys[a2[0]],polys[a1[0]])]
    lo=next(i for i,x in enumerate(d) if x); hi=max(i for i,x in enumerate(d) if x)
    print('switch in (%.4f, %.4f): G%d - G%d = w^%d * %s' % (w1[0]/w1[1], w2[0]/w2[1], a2[0], a1[0], lo, d[lo:hi+1]))
