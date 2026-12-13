import sys
from dineq import chl
def phi(xs,s):
    NEG=-10**9; best=[0]+[NEG]*s
    for x in xs:
        nb=[best[0]+x]
        for k in range(1,s+1):
            sg=1 if k%2==0 else -1
            nb.append(max(best[k-1],best[k])+sg*x)
        best=nb
    return max(best)
N=int(sys.argv[1])
worst=[]
stack=[((0,0,0),[],[])]
while stack:
    st,xs,hist=stack.pop()
    if len(xs)==N:
        d1=3*st[1]-phi(xs,1); d3=3*st[1]-phi(xs,3)
        worst.append((d1,d3,xs,hist,st))
        continue
    for c,l in chl(st):
        stack.append((c,xs+[l],hist+[c]))
worst.sort(key=lambda t:-t[0])
for d1,d3,xs,hist,st in worst[:3]:
    print('def1',d1,'def3',d3,'final',st)
    print(' labels',''.join('+' if x>0 else '-' for x in xs))
    print(' states',' '.join('%d.%d.%d'%h for h in hist))
