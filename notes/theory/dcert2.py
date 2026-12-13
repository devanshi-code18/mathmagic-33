# Check inductiveness of the type-indexed certificate:
#   B_k >= L_k(state) - a_k(type), k=1,2,3, with L1=y, L2=2cap-y, L3=2cap+y; final: B3 >= 2cap+y-a3 >= 3y - 4.
from dineq import chl
A={}
tab='''(0, 0, 1, 1) [0, 2, 2, 4]
(0, 0, 2, 1) [22, 0, 0, 2]
(0, 2, 2, 0) [0, 0, 2, 4]
(0, 2, 2, 1) [22, 0, 2, 4]
(1, 0, 0, 0) [2, 0, 0, 2]
(1, 0, 1, 1) [4, 2, 2, 4]
(1, 0, 2, 1) [26, 0, 2, 2]
(1, 2, 2, 0) [4, 0, 0, 4]
(1, 2, 2, 1) [24, 0, 0, 4]
(2, 0, 0, 0) [38, 0, 0, 2]
(2, 0, 1, 1) [36, 2, 0, 4]
(2, 0, 2, 1) [34, 0, 0, 2]
(2, 2, 2, 0) [32, 0, 0, 4]
(2, 2, 2, 1) [32, 0, 0, 4]'''
for line in tab.splitlines():
    t,v=line.split(') [')
    T=tuple(int(u) for u in t.strip('(').split(','))
    vals=[int(u) for u in v.strip(']').split(',')]
    A[T]=vals
def typ(st):
    x,y,z=st; G=(x-y)//2; h=y-z
    return (min(G,2), min(h,4), min(y,2), min(z,1))
def L(k,st):
    x,y,z=st; cap=(x+y)//2
    return [None, y, 2*cap-y, 2*cap+y][k]
fails=[]; checked=0
states=set()
for x in range(0,40):
    for y in range(0,x+1):
        for z in range(0,y+1):
            if (x-y)%2 or (y-z)%2: continue
            st=(x,y,z)
            if typ(st) not in A: continue
            for c,l in chl(st):
                Tc=typ(c)
                if Tc not in A: fails.append((st,c,'child type unseen')); continue
                T=typ(st)
                # lower bounds at st
                lb={k:L(k,st)-A[T][k] for k in (1,2,3)}
                for k in (1,2,3):
                    sg=1 if k%2==0 else -1
                    opts=[lb[k]]
                    if k-1>=1: opts.append(lb[k-1])
                    newlb=max(opts)+sg*l
                    need=L(k,c)-A[Tc][k]
                    checked+=1
                    if newlb<need: fails.append((st,T,c,Tc,l,k,newlb,need))
print('checked',checked,'fails',len(fails))
for f in fails[:15]: print(f)
