# Liar game for sorting K elements: min N such that the questioner can always identify the order when at most e answers are lies.
import sys, itertools
from functools import lru_cache
K=int(sys.argv[1]); e=int(sys.argv[2]); Ns=[int(x) for x in sys.argv[3].split(',')]
pairs=list(itertools.combinations(range(K),2))
perms=list(itertools.permutations(range(K))); PI={p:i for i,p in enumerate(perms)}
above=[[None]*len(pairs) for _ in perms]
for i,s in enumerate(perms):
    pos={x:r for r,x in enumerate(s)}
    for k,(a,b) in enumerate(pairs): above[i][k]= pos[a]<pos[b]
# symmetry: relabel players by g (perm of range(K)) and optional reversal; acts on orders
syms=[]
for g in itertools.permutations(range(K)):
    for rev in (False,True):
        m=[]
        for s in perms:
            t=tuple(g[x] for x in s)
            if rev: t=t[::-1]
            m.append(PI[t])
        syms.append(m)
from math import comb
def vol(r,b):  # number of answer patterns with <= b lies in r questions
    return sum(comb(r,i) for i in range(b+1)) if b>=0 else 0
def canon(state):
    best=None
    for m in syms:
        t=tuple(sorted((m[o],l) for o,l in state))
        if best is None or t<best: best=t
    return best
memo={}
def win(state,r):
    if len(state)<=1: return True
    if r==0: return False
    if sum(vol(r,e-l) for o,l in state) > 2**r: return False
    key=(canon(state),r)
    if key in memo: return memo[key]
    res=False
    # restrict to minimum-margin games: margin(k) = 0 if two min-lie orders disagree on k, else min over orders disagreeing with an MLE of (lies - minlies)
    lm=min(l for o,l in state); Z=[o for o,l in state if l==lm]
    def margin(k):
        best=None
        for z in Z:
            for o,l in state:
                if above[o][k]!=above[z][k]:
                    v=l-lm
                    if best is None or v<best: best=v
        return best if best is not None else 10**9
    mgs=[margin(k) for k in range(len(pairs))]; mm=min(mgs)
    for k in [k for k in range(len(pairs)) if mgs[k]==mm]:
        A=[]; B=[]
        for o,l in state:
            if above[o][k]: A.append((o,l)); 
            else: B.append((o,l))
        # answer 'a beats b': orders with a above b keep, others +1
        s1=tuple(sorted(A+[(o,l+1) for o,l in B if l+1<=e]))
        s2=tuple(sorted(B+[(o,l+1) for o,l in A if l+1<=e]))
        if win(s1,r-1) and win(s2,r-1): res=True; break
    memo[key]=res; return res
init=tuple((i,0) for i in range(len(perms)))
for N in Ns:
    memo.clear()
    print('K',K,'e',e,'N',N,'questioner wins' if win(init,N) else 'adversary wins',flush=True)
