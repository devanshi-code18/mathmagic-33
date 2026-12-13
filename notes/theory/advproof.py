# Verify the adversary condition for V'(g,h,r) = min(2r, Per(g,h,r)) in the free 3-particle model:
# for all g,h even >=0, r>=1 and all 4 partitions, exists sign s with 3*dm2 - 1 + V'(child, r-1) >= V'(g,h,r).
from advfree import child, PARTS
from advformula import Per
from advformula import Vf
def Vp(g,h,r): return Vf(g,h,r)
import sys
G=int(sys.argv[1]); R=int(sys.argv[2])
fails=[]
for g in range(0,G+1,2):
    for h in range(0,G+1,2):
        for r in range(1,R+1):
            for e in PARTS:
                ok=False
                for s in (1,-1):
                    (g2,h2),dm=child(g,h,e,s)
                    if 3*dm-1+Vp(g2,h2,r-1)>=Vp(g,h,r): ok=True; break
                if not ok: fails.append((g,h,r,e))
print('fails',len(fails),fails[:10])
# base: V'(g,h,0) <= 0
print('base max',max(Vp(g,h,0) for g in range(0,G+1,2) for h in range(0,G+1,2)))
