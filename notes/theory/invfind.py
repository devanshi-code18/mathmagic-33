import sys
from pathineq import children
from pathineq_dp2 import upd, pareto
s=int(sys.argv[1]); Nmax=int(sys.argv[2])
front={(0,0,0):[tuple([0]*(s+1))]}
L={}
def rec(st,B):
    cur=L.get(st)
    if cur is None: L[st]=list(B)
    else:
        for k in range(s+1): cur[k]=min(cur[k],B[k])
rec((0,0,0),tuple([0]*(s+1)))
for N in range(1,Nmax+1):
    nf={}
    for st,Bs in front.items():
        for ch,l,typ in children(st):
            for B in Bs: nf.setdefault(ch,[]).append(upd(B,l))
    front={st:pareto(Bs) for st,Bs in nf.items()}
    for st,Bs in front.items():
        for B in Bs: rec(st,B)
# inductive check on states with small values (to avoid boundary-of-horizon effects)
lim=Nmax//4
bad=0; tot=0
for st in L:
    a,C,R=st
    if C+R>lim: continue
    for ch,l,typ in children(st):
        if ch not in L: continue
        for k in range(s+1):
            sg=1 if k%2==0 else -1
            lhs=max(L[st][k-1],L[st][k]) if k>0 else L[st][0]
            tot+=1
            if lhs+sg*l < L[ch][k]: bad+=1
print('s',s,'N',Nmax,'states',len(L),'inductive violations',bad,'of',tot)
print('final: min over states (C+R<=lim) of L_s - 3Q:',min(L[st][s]-3*(st[1]+st[2]-st[0]) for st in L if st[1]+st[2]<=lim))
# print L for some states
for st in sorted(L)[:0]: pass
for st in [(0,0,0),(0,1,0),(1,1,1),(0,2,2),(2,3,1),(0,4,4),(3,5,2),(0,6,3),(5,6,0),(2,6,4)]:
    if st in L: print(st,'Q',st[1]+st[2]-st[0],'L',L[st])
