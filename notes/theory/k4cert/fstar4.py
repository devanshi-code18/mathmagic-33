import sys, collections, pickle; sys.path.insert(0,'.')
from k4pot import *
T=int(sys.argv[1])
# reachable graph
seen={(0,0,0,0,0,0):0}; frontier=[(0,0,0,0,0,0)]; ch={}
for t in range(1,T+1):
    nf=[]
    for w in frontier:
        cs=(step(w,1),step(w,-1)); ch[w]=cs
        for c in cs:
            if c not in seen: seen[c]=t; nf.append(c)
    frontier=nf
tau={w:tau2(w) for w in seen}
F={w:tau[w] for w in seen}
for it in range(400):
    changed=0
    for w,cs in ch.items():
        v=max(tau[w], max(F[c] for c in cs)-2)
        if v>F[w]: F[w]=v; changed+=1
    if not changed: break
print('states',len(seen),'iterations',it,'F*(0)-2tau(0)=',F[(0,0,0,0,0,0)]-tau[(0,0,0,0,0,0)])
phi={w:F[w]-tau[w] for w in seen if seen[w]<=T-14}
print('phi values',sorted(collections.Counter(phi.values()).items()))
pickle.dump((seen,ch,F,tau),open('fstar4.pkl','wb'))
def keyA(w,L):
    a,b,c,x,y,z=w; cl=lambda v:min(v,L)
    rel=lambda u,v:max(-L,min(L,u-v))
    return (cl(a),cl(b),cl(c),cl(x),cl(y),cl(z),rel(a,b),rel(b,c),rel(a,c))
for L in (2,3,4,5,6):
    tab=collections.defaultdict(set)
    for w,v in phi.items(): tab[keyA(w,L)].add(v)
    print('L',L,'keys',len(tab),'inconsistent',sum(1 for s in tab.values() if len(s)>1))
