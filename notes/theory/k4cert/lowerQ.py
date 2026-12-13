# Lower-bound certificate for N_4(e) >= 4e+5 (adversary keeps u_(2) <= e at N = 4e+4).
# Adversary: non-adjacent games (w.r.t. canonical leader) answered in the leader's favour; adjacent games chosen by adversary.
# Abstraction: compressed states; QUESTIONER chooses the game and the concretization type (sound for a lower bound).
# L_r(s) = min_{g,type} max_{allowed o} [ dG + L_{r-1}(child) ], dG = 2*dS2 - 1, L_0 = 0. Need L_N(s0) >= 4 for N = 0 mod 4.
import sys, itertools, time, pickle
from array import array
sys.path.insert(0,'.')
from k4pot import *
C=int(sys.argv[1]) if len(sys.argv)>1 else 3
Rmax=int(sys.argv[2]) if len(sys.argv)>2 else 60
GAMES=[(0,1),(1,2),(2,3),(0,2),(1,3),(0,3)]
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
def S2(w): return gaps(w)[1]
def child(w,g,o):
    d=from_w(w); d[idx[g]]+=o; return canon(d)
t0=time.time()
s0=compress((0,0,0,0,0,0)); ids={s0:0}; states=[s0]
# options[k] = list of options; each option = list of (child_id, dG) over allowed outcomes; store flat
opt_start=array('i',[0]); out_start=array('i'); out_child=array('i'); out_inc=array('b')
i=0
while i<len(states):
    s=states[i]
    reps=[w for w in concretizations(s) if is_canonical(w)]
    for gi,g in enumerate(GAMES):
        seen_opts=set()
        for w in reps:
            s2=S2(w); outs=[]
            for o in ((1,-1) if gi<3 else (1,)):
                c=child(w,g,o); cs=compress(c)
                if cs not in ids: ids[cs]=len(states); states.append(cs)
                outs.append((ids[cs],2*(S2(c)-s2)-1))
            key=tuple(sorted(outs))
            if key in seen_opts: continue
            seen_opts.add(key)
            out_start.append(len(out_child))
            for cid,inc in key: out_child.append(cid); out_inc.append(inc)
    opt_start.append(len(out_start))
    i+=1
    if i%100000==0: print('expanded',i,'of',len(states),'time',int(time.time()-t0),flush=True)
out_start.append(len(out_child))
print('abstract states',len(states),'options',len(out_start)-1,'time',int(time.time()-t0),flush=True)
nS=len(states)
L=[0]*nS; hist=[L]
for r in range(1,Rmax+1):
    NL=[0]*nS
    for k in range(nS):
        best=None
        for oi in range(opt_start[k],opt_start[k+1]):
            a,b=out_start[oi],out_start[oi+1]
            v=max(out_inc[j]+L[out_child[j]] for j in range(a,b))
            if best is None or v<best: best=v
        NL[k]=best
    L=NL; hist.append(L)
    per=(r>=4 and hist[r]==hist[r-4])
    print('r',r,'L(s0)',L[0],'period-4 stable' if per else '',flush=True)
    if per and r>=8: print('periodic from r0 =',r-4); break
pickle.dump([h[0] for h in hist],open('lowerQ_C%d.pkl'%C,'wb'))
