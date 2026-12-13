# Build a finite certificate for the free-model adversary: periodic potential B(g,h,rho) with
#   for all partitions P exists sign s: 3*dm2 - 1 + B(child, rho-1) >= B(g,h,rho), child in S.
from advfree import A, child, PARTS
R=60
def B(g,h,rho):
    # periodic value from large r
    r=R-((R-rho)%3)
    return 3*A(g,h,r)-r
S=set(); todo=[(0,2)]
ok=True
while todo:
    st=todo.pop()
    if st in S: continue
    S.add(st)
    g,h=st
    if g>30 or h>30: ok=False; print('escaping',st); break
    for rho in range(3):
        for e in PARTS:
            good=None
            for s in (1,-1):
                gh,dm=child(g,h,e,s)
                if 3*dm-1+B(*gh,(rho-1)%3)>=B(g,h,rho): good=gh; break
            if good is None: ok=False; print('FAIL',st,rho,e)
            else: todo.append(good)
print('closed set size',len(S),'ok',ok)
print(sorted(S))
print({(st,rho):B(*st,rho) for st in sorted(S) for rho in range(3)})
