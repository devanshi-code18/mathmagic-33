# Verify adversary certificate for the free 3-particle model:
# V_r(g,h) = min(2r, B(g,h,r mod 3)), B(g,h,rho)=g+beta(g mod 6,h,rho), h in {0,2}.
# Condition: for all g<=GMAX,h in{0,2}, r in 1..RMAX, all 4 partitions: exists sign s with child (g',h') having h' in {0,2} and
#   3*dm2 - 1 + V_{r-1}(g',h') >= V_r(g,h).
# Also check V_r equals the exact game value A (3A-r) for small g,r.
from advfree import A, child, PARTS
beta={}
for g0 in range(6):
    for h in (0,2):
        for rho in range(3):
            r=60+((rho-60)%3)
            beta[(g0,h,rho)]=3*A(g0+6,h,r)-r-(g0+6)
def B(g,h,rho): return g+beta[(g%6,h,rho)]
def V(g,h,r): return min(2*r,B(g,h,r%3))
GMAX,RMAX=72,120
fails=0
for g in range(0,GMAX+1,2):
    for h in (0,2):
        for r in range(1,RMAX+1):
            for e in PARTS:
                okk=False
                for s in (1,-1):
                    (g2,h2),dm=child(g,h,e,s)
                    if h2 in (0,2) and 3*dm-1+V(g2,h2,r-1)>=V(g,h,r): okk=True; break
                if not okk: fails+=1
print('certificate failures',fails)
mism=0
for g in range(0,24,2):
    for h in (0,2):
        for r in range(0,30):
            if 3*A(g,h,r)-r!=V(g,h,r): mism+=1
print('exact-value mismatches (g<24,r<30):',mism)
print('beta table',beta)
