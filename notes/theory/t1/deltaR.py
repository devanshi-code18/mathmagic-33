# Restricted-adversary liar values on canonical nonnegative leader coordinates w=(a,b,c,x,y,z).
# Questioner: any of 6 games (leader coords). Adversary: non-adjacent games answered for the leader; adjacent games free.
# DR(w,r) = max_g min_{allowed o} [inc + DR(child,r-1)], inc = increase of u_(2) (0 or 1).
import sys, itertools, pickle; sys.path.insert(0,'.')
from k4pot import *
from functools import lru_cache
GAMES=[(0,1),(1,2),(2,3),(0,2),(1,3),(0,3)]
def S2w(w): return gaps(w)[1]
@lru_cache(maxsize=None)
def trans(w):
    out=[]
    s2=S2w(w)
    for k,g in enumerate(GAMES):
        opts=[]
        for o in ((1,-1) if k<3 else (1,)):
            d=from_w(w); d[idx[g]]+=o; c=canon(d)
            opts.append((c,(1-(S2w(c)-s2))//2))
        out.append(opts)
    return out
@lru_cache(maxsize=None)
def DR(w,r):
    if r==0: return 0
    return max(min(inc+DR(c,r-1) for c,inc in opts) for opts in trans(w))
if __name__=='__main__':
    R=int(sys.argv[1])
    print([DR((0,0,0,0,0,0),r) for r in range(1,R+1)])
