import sys, pickle, collections, itertools; sys.path.insert(0,'.')
from k4pot import *
seen,ch,F,tau=pickle.load(open('fstar4.pkl','rb'))
def keyA(w,L=2):
    a,b,c,x,y,z=w; cl=lambda v:min(v,L); rel=lambda u,v:max(-L,min(L,u-v))
    return (cl(a),cl(b),cl(c),cl(x),cl(y),cl(z),rel(a,b),rel(b,c),rel(a,c))
phi={}
for w in seen:
    if seen[w]<=26:
        k=keyA(w); v=F[w]-tau[w]
        assert phi.get(k,v)==v; phi[k]=v
print('phi table size',len(phi),'max',max(phi.values()))
pickle.dump(phi,open('phi.pkl','wb'))
def Fpot(w):
    k=keyA(w)
    return None if k not in phi else tau2(w)+phi[k]
# 1) reachable states up to depth 40
bad=0; miss=0
for w,cs in ch.items():
    f=Fpot(w)
    if f is None: miss+=1; continue
    for c in cs:
        fc=Fpot(c)
        if fc is None: miss+=1; continue
        if fc>f+2: bad+=1
print('reachable check: violations',bad,'missing keys',miss)
# 2) box of canonical states
B=int(sys.argv[1]) if len(sys.argv)>1 else 6
bad=0; miss=0; n=0; badex=[]
for w in itertools.product(range(B+1),repeat=6):
    if not is_canonical(w): continue
    f=Fpot(w)
    if f is None: continue   # key outside table: not reachable type
    n+=1
    for o in (1,-1):
        c=step(w,o); fc=Fpot(c)
        if fc is None: miss+=1; badex.append(('miss',w,o,c)); continue
        if fc>f+2: bad+=1; badex.append(('viol',w,o,c))
print('box B=%d canonical states with table key:'%B,n,'violations',bad,'children with missing key',miss)
for e in badex[:8]: print(e)
