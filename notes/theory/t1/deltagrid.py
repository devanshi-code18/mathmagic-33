import sys; sys.path.insert(0,'.')
from delta import *
def from_w(w):
    a,b,c,x,y,z=w; d=[0]*6
    d[idx[(0,1)]]=a; d[idx[(1,2)]]=b; d[idx[(2,3)]]=c; d[idx[(0,2)]]=x; d[idx[(1,3)]]=y; d[idx[(0,3)]]=z
    return tuple(d)
L=int(sys.argv[1]); R=int(sys.argv[2])
import itertools
for (a,b,c) in [(a,b,c) for a in range(L+1) for b in range(a,L+1) for c in range(b,L+1)]:
    row=[]
    for r in range(1,R+1):
        row.append(Delta(canon(from_w((a,b,c,L+R,L+R,L+R))),r))
    print((a,b,c),row,flush=True)
