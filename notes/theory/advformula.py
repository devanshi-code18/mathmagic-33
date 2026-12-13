import sys; sys.path.insert(0,'.')
from advfree import A, child, PARTS
def nu(j,rho):
    for v in (j-1,j,j+1):
        if (v-rho)%3==0: return v
def Per(g,h,r): return 2*nu((g-h)//2, r%3)
def T2(g,r):
    if r<=g//2: return 2*r
    return 3*(g//2)-3*((r-g//2)%2)-r
def Vf(g,h,r):
    return min(2*r, max(T2(g,r), Per(g,h,r)))
if __name__=='__main__':
    mism=[]
    for g in range(0,24,2):
        for h in range(0,24,2):
            for r in range(0,45):
                ex=3*A(g,h,r)-r
                if ex!=Vf(g,h,r): mism.append((g,h,r,ex,Vf(g,h,r)))
    print('mismatches',len(mism),mism[:12])
