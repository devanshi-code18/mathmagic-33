# Abstract game: questioner chooses any adjacent pair of the canonical leader; adversary chooses outcome and concretization type.
# Value iteration V_r(s) = min_g max_{o,type} [ (2*dS2 - 1) + V_{r-1}(child) ]; certificate if V_{r+4} == V_r on all states.
import sys, itertools, collections, pickle, time; sys.path.insert(0,'.')
from k4pot import *
C=int(sys.argv[1]) if len(sys.argv)>1 else 3
Rmax=int(sys.argv[2]) if len(sys.argv)>2 else 60
def compress(w):
    vals=sorted(set(w)); m={}; prev=None; pv=None
    for v in vals:
        nv=min(v,C) if prev is None else pv+min(v-prev,C)
        m[v]=nv; prev=v; pv=nv
    return tuple(m[v] for v in w)
def concretizations(s):
    vals=sorted(set(s)); base=vals[0]; diffs=[vals[i+1]-vals[i] for i in range(len(vals)-1)]
    ob=[base] if base<C else [C,C+1]; opts=[[d] if d<C else [C,C+1] for d in diffs]
    for b in ob:
        for ds in itertools.product(*opts):
            nv=[b]
            for x in ds: nv.append(nv[-1]+x)
            mp=dict(zip(vals,nv)); yield tuple(mp[v] for v in s)
def S2(w):
    Ss=gaps(w); return Ss[1]
def Qv(w):
    Ss=gaps(w); return 3*Ss[1]+Ss[0]
def stepg(w,r,o):
    d=from_w(w); d[idx[(r,r+1)]]+=o; return canon(d)
t0=time.time()
s0=compress((0,0,0,0,0,0)); ids={s0:0}; states=[s0]; trans=[]   # trans[i] = list over g of list of (child_id, inc)
i=0
while i<len(states):
    s=states[i]; per_g=[]
    reps=[w for w in concretizations(s) if is_canonical(w)]
    for r in range(3):
        out=set()
        for w in reps:
            q=Qv(w)
            for o in (1,-1):
                c=stepg(w,r,o); cs=compress(c); inc=(Qv(c)-q)-2
                if cs not in ids: ids[cs]=len(states); states.append(cs)
                out.add((ids[cs],inc))
        per_g.append(sorted(out))
    trans.append(per_g); i+=1
    if i%50000==0: print('expanded',i,'of',len(states),'time',int(time.time()-t0),flush=True)
print('abstract states',len(states),'time',int(time.time()-t0),flush=True)
V=[-2*min(s[0],s[1],s[2],C) for s in states]; hist=[V[:]]   # terminal: -2*min(m,C) (m = min adjacent; exact below C)
for r in range(1,Rmax+1):
    NV=[0]*len(states)
    for k,per_g in enumerate(trans):
        NV[k]=min(max(inc+V[c] for c,inc in lst) for lst in per_g)
    V=NV; hist.append(V)
    per = (r>=4 and hist[r]==hist[r-4])
    print('r',r,'V(s0)',V[0],'period-4 stable' if per else '',flush=True)
    if per and r>=8 and hist[r-1]==hist[r-5] and hist[r-2]==hist[r-6] and hist[r-3]==hist[r-7]: 
        print('periodic from r0 =',r-4); break
pickle.dump((states,trans,hist),open('abstractQ_C%d.pkl'%C,'wb'))
