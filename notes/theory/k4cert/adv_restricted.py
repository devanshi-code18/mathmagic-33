# Lower-bound test: questioner plays any of 6 games; adversary answers non-adjacent games (w.r.t. canonical leader) in the leader's favour,
# adjacent games freely. Does the adversary keep u_(2) <= e at N = 4e+4 ?
import sys; sys.path.insert(0,'.')
from k4pot import *
from functools import lru_cache
e=int(sys.argv[1]); N=int(sys.argv[2])
# pairs in leader coordinates: (0,1),(1,2),(2,3) adjacent; (0,2),(1,3),(0,3) non-adjacent; leader orientation: lower index above
GAMES=[(0,1),(1,2),(2,3),(0,2),(1,3),(0,3)]
def child(w,g,o):
    d=from_w(w); d[idx[g]]+=o; return canon(d)
@lru_cache(maxsize=None)
def adv_wins(w,rem):   # adversary to keep u2<=e at the end, questioner moves now
    t=N-rem
    if rem==0:
        Ss=gaps(w); return (t-Ss[1])//2<=e
    for k,g in enumerate(GAMES):
        if k<3: ok = adv_wins(child(w,g,1),rem-1) or adv_wins(child(w,g,-1),rem-1)
        else:   ok = adv_wins(child(w,g,1),rem-1)
        if not ok: return False
    return True
print('e',e,'N',N,'ADVERSARY HOLDS' if adv_wins((0,0,0,0,0,0),N) else 'questioner wins',flush=True)
