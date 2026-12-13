"""T(K): max r such that some comparison strategy plays r games where every game is between players
incomparable in the transitive closure of earlier results (so every leaf is consistent with some order).
Equality P_R = (2p)^N/K! holds iff N <= T(K). Exact search with memo over canonical posets; prune e(P) >= 2^r."""
import sys, itertools
from functools import lru_cache
K=int(sys.argv[1])
perms=list(itertools.permutations(range(K)))
def close(rel):
    # rel: tuple of K bitmasks: below[i] = set of j with i>j (i beats j transitively)
    b=list(rel)
    changed=True
    while changed:
        changed=False
        for i in range(K):
            m=b[i]; acc=m
            x=m
            while x:
                j=(x&-x).bit_length()-1; x&=x-1
                acc|=b[j]
            if acc!=m: b[i]=acc; changed=True
    return tuple(b)
def canon(b):
    best=None
    for g in perms:
        nb=[0]*K
        for i in range(K):
            m=b[i]; t=0
            while m:
                j=(m&-m).bit_length()-1; m&=m-1
                t|=1<<g[j]
            nb[g[i]]=t
        nb=tuple(nb)
        if best is None or nb<best: best=nb
    return best
@lru_cache(maxsize=None)
def ext(b):
    # number of linear extensions via subset DP: build order top-down; a player can be placed next if all players above it are placed
    above=[0]*K
    for i in range(K):
        m=b[i]
        while m:
            j=(m&-m).bit_length()-1; m&=m-1
            above[j]|=1<<i
    f=[0]*(1<<K); f[0]=1
    for S in range(1<<K):
        if not f[S]: continue
        for i in range(K):
            if not (S>>i)&1 and (above[i]&~S)==0:
                f[S|1<<i]+=f[S]
    return f[(1<<K)-1]
@lru_cache(maxsize=None)
def feas(b,r):
    if r==0: return True
    if ext(b) < (1<<r): return False
    for i in range(K):
        for j in range(i+1,K):
            if (b[i]>>j)&1 or (b[j]>>i)&1: continue
            b1=list(b); b1[i]|=1<<j; c1=canon(close(tuple(b1)))
            b2=list(b); b2[j]|=1<<i; c2=canon(close(tuple(b2)))
            if feas(c1,r-1) and feas(c2,r-1): return True
    return False
import math
start=tuple([0]*K)
r=0
while feas(start,r+1): r+=1
print('K',K,'T(K)=',r,' floor(log2 K!)=',int(math.floor(math.log2(math.factorial(K)))), 'states',feas.cache_info().currsize)
