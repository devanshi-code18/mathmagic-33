# Adversary game in the unconstrained 3-particle model: questioner picks partition, adversary picks sign.
# W(m,r) = min_partition max_sign W(child,r-1); W(m,0)=m2. Check W(0,r) = r - 2 floor(r/3).
import sys
from functools import lru_cache
PARTS=[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]
def step(m,e,s): return tuple(sorted((abs(mi+s*ei) for mi,ei in zip(m,e)),reverse=True))
@lru_cache(maxsize=None)
def W(m,r):
    if r==0: return m[1]
    return min(max(W(step(m,e,1),r-1),W(step(m,e,-1),r-1)) for e in PARTS)
R=int(sys.argv[1])
print([W((0,0,0),r) for r in range(R+1)])
print([r-2*(r//3) for r in range(R+1)])
# guess G: find min over r of 3W(m,r)-r for states
for m in [(0,0,0),(1,1,1),(2,2,0),(2,0,0),(3,1,1),(2,2,2),(4,2,2),(3,3,1),(5,1,1),(4,4,0),(6,2,0)]:
    print(m, [3*W(m,r)-r for r in range(0,16)])
