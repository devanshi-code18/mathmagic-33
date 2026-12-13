# Abstract (compressed) system for the canonical adjacent-only K=4 policy; computes a potential certificate.
import sys, itertools, collections, pickle; sys.path.insert(0,'.')
from k4pot import *
C=int(sys.argv[1]) if len(sys.argv)>1 else 4
def compress(w):
    vals=sorted(set(w)); m={}; prev=None; pv=None
    for v in vals:
        if prev is None: nv=min(v,C)
        else: nv=pv+min(v-prev,C)
        m[v]=nv; prev=v; pv=nv
    return tuple(m[v] for v in w)
def concretizations(s):
    vals=sorted(set(s)); gaps=[]; 
    base=vals[0]; diffs=[vals[i+1]-vals[i] for i in range(len(vals)-1)]
    opts_base=[base] if base<C else [C,C+1]
    opts=[[d] if d<C else [C,C+1] for d in diffs]
    for b in opts_base:
        for ds in itertools.product(*opts):
            newvals=[b]
            for dd_ in ds: newvals.append(newvals[-1]+dd_)
            mp=dict(zip(vals,newvals))
            yield tuple(mp[v] for v in s)
s0=compress((0,0,0,0,0,0))
edges={}   # s -> list of (child, delta)
queue=[s0]; seenA={s0}
while queue:
    s=queue.pop()
    out=set()
    for w in concretizations(s):
        if not is_canonical(w):
            continue
        t2=tau2(w)
        for o in (1,-1):
            c=step(w,o); cs=compress(c); delta=tau2(c)-t2
            out.add((cs,delta))
    edges[s]=sorted(out)
    for cs,dl in out:
        if cs not in seenA: seenA.add(cs); queue.append(cs)
print('C',C,'abstract states',len(seenA))
# check delta consistency per (s,child)
incons=0
for s,lst in edges.items():
    dct=collections.defaultdict(set)
    for cs,dl in lst: dct[cs].add(dl)
    incons+=sum(1 for v in dct.values() if len(v)>1)
print('edges with inconsistent delta:',incons)
# longest path potential Phi(s) = max(0, max over edges (delta-2+Phi(child)))
Phi={s:0 for s in seenA}
for it in range(5000):
    ch=0
    for s,lst in edges.items():
        v=max([0]+[dl-2+Phi[cs] for cs,dl in lst])
        if v>Phi[s]: Phi[s]=v; ch+=1
    if ch==0: break
print('iterations',it,'converged' if ch==0 else 'NOT converged (positive cycle?)','Phi(s0)=',Phi[s0],'max Phi',max(Phi.values()))
pickle.dump((edges,Phi,s0,C),open('abstract_C%d.pkl'%C,'wb'))
