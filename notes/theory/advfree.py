# Free model (no reflection), sorted coordinates m1>=m2>=m3 integers. State (g,h)=(m1-m2, m2-m3).
# Questioner picks partition (which sorted coordinate is odd, or none); adversary picks sign.
# Value: A_r(g,h) = min_P max_s [dm2 + A_{r-1}(g',h')], A_0=0  (gain in m2 over r steps)
import sys
from functools import lru_cache
PARTS=[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]
def child(g,h,e,s):
    m=(g+h,h,0)  # m3=0 reference, m2=h
    v=sorted((mi+s*ei for mi,ei in zip(m,e)),reverse=True)
    return (v[0]-v[1], v[1]-v[2]), v[1]-h
@lru_cache(maxsize=None)
def A(g,h,r):
    if r==0: return 0
    best=None
    for e in PARTS:
        w=max(dm+A(*gh,r-1) for gh,dm in (child(g,h,e,1),child(g,h,e,-1)))
        if best is None or w<best: best=w
    return best
if __name__=='__main__':
    R=int(sys.argv[1])
    print('free from (0,0):',[A(0,0,r) for r in range(R+1)])
    print('target          ',[r-2*(r//3) for r in range(R+1)])
    # 3A - r periodic? print for several start states
    for gh in [(0,0),(0,2),(2,0),(2,2),(4,0),(0,4),(4,2),(2,4),(6,0),(0,6)]:
        print(gh,[3*A(*gh,r)-r for r in range(0,R+1)])
