from advfree import A, child, PARTS
import sys
HS=list(range(0,int(sys.argv[1])+1,2))
beta={}
for g0 in range(6):
    for h in HS:
        for rho in range(3):
            r=90+((rho-90)%3)
            beta[(g0,h,rho)]=3*A(g0+6,h,r)-r-(g0+6)
def V(g,h,r):
    return min(2*r, g+beta[(g%6,h,r%3)])
# check exactness of V on a range
mism=[]
for g in range(0,30,2):
    for h in HS:
        for r in range(0,40):
            if 3*A(g,h,r)-r!=V(g,h,r): mism.append((g,h,r,3*A(g,h,r)-r,V(g,h,r)))
print('HS',HS,'exact mismatches',len(mism),mism[:6])
fails=[]
for g in range(0,73,2):
    for h in HS:
        for r in range(1,121):
            for e in PARTS:
                okk=False
                for s in (1,-1):
                    (g2,h2),dm=child(g,h,e,s)
                    if h2 in HS and 3*dm-1+V(g2,h2,r-1)>=V(g,h,r): okk=True; break
                if not okk: fails.append((g,h,r,e))
print('cert failures',len(fails),'by h:',{hh:sum(1 for f in fails if f[1]==hh) for hh in HS})
print(fails[:5])
