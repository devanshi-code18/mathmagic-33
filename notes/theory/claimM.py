# Claim M: for every d, every min-margin edge P, every edge P' != P: P is min-margin in both children d +- e_{P'}.
from k3marg import margins
import itertools
import sys
B=int(sys.argv[1]) if len(sys.argv)>1 else 9
viol=[]
for d in itertools.product(range(-B,B+1),repeat=3):
    mg=margins(d); mm=min(mg)
    MM=[k for k in range(3) if mg[k]==mm]
    for P in MM:
        for Pp in range(3):
            if Pp==P: continue
            for s in (1,-1):
                c=list(d); c[Pp]+=s; c=tuple(c)
                mgc=margins(c)
                if mgc[P]!=min(mgc): viol.append((d,P,Pp,s,mg,mgc))
print('violations',len(viol))
for v in viol[:12]: print(v)
vA=[v for v in viol if v[4][v[2]]!=min(v[4])]
print('Case A violations (P\' non-min-margin):',len(vA)); print(vA[:5])
# Case B: P, P' both min-margin. Check weaker: in each child of P', is P OPTIMAL?  -> test with DP values later.
vB=[v for v in viol if v[4][v[2]]==min(v[4])]
print('Case B violations:',len(vB))
# symmetry check for Case B violations: exists relabeling g (and optional reversal) with g(d)=d and g(P)=P'
pairs=[(0,1),(0,2),(1,2)]; pidx={p:i for i,p in enumerate(pairs)}
def act(g,rev,d):
    e=[0,0,0]; emap={}
    for k,(i,j) in enumerate(pairs):
        gi,gj=g[i],g[j]
        if gi<gj: t,sg=pidx[(gi,gj)],1
        else: t,sg=pidx[(gj,gi)],-1
        if rev: sg=-sg
        e[t]=sg*d[k]; emap[k]=t
    return tuple(e),emap
nosym=[]
for (d,P,Pp,s,mg,mgc) in vB:
    ok=False
    for g in itertools.permutations(range(3)):
        for rev in (0,1):
            e,emap=act(g,rev,d)
            if e==d and emap[P]==Pp: ok=True
    if not ok: nosym.append((d,P,Pp,mg))
print('Case B violations without symmetry:',len(nosym)); print(nosym[:10])
