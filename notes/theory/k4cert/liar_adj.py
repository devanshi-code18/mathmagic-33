# Can the questioner restricted to adjacent pairs of the canonical leader (any of the 3) win the liar game at N=4e+5?
import sys; sys.path.insert(0,'.')
from k4pot import *
from functools import lru_cache
e=int(sys.argv[1]); N=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else 'adj3'
def stepg(w,r,o):
    d=from_w(w); d[idx[(r,r+1)]]+=o; return canon(d)
@lru_cache(maxsize=None)
def win(w,rem):
    t=N-rem
    if rem==0:
        Ss=gaps(w); u2=(t-Ss[1])//2; return u2>=e+1
    # prune: if already hopeless? (no)
    choices=range(3) if mode=='adj3' else [policy(w)]
    for r in choices:
        if win(stepg(w,r,1),rem-1) and win(stepg(w,r,-1),rem-1): return True
    return False
print('e',e,'N',N,mode,'questioner wins' if win((0,0,0,0,0,0),N) else 'adversary wins',flush=True)
