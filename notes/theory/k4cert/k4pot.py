# K=4 liar-game potential certificate for an adjacent-only policy in canonical MLE coordinates.
# Coordinates w=(a,b,c,x,y,z) = (d12,d23,d34,d13,d24,d14) relative to the leading order pi=1234 (players 0..3).
import itertools, sys, collections
K=4
pairs=list(itertools.combinations(range(K),2)); idx={pr:e for e,pr in enumerate(pairs)}
perms=list(itertools.permutations(range(K)))
def dd(d,u,v): return d[idx[(u,v)]] if u<v else -d[idx[(v,u)]]
def coords_rel(d,s):  # coordinates of d relative to order s
    return (dd(d,s[0],s[1]),dd(d,s[1],s[2]),dd(d,s[2],s[3]),dd(d,s[0],s[2]),dd(d,s[1],s[3]),dd(d,s[0],s[3]))
def S_of(d,s):
    pos={x:r for r,x in enumerate(s)}
    return sum((d[e] if pos[i]<pos[j] else -d[e]) for e,(i,j) in enumerate(pairs))
def from_w(w):  # d in labeling where pi = identity
    a,b,c,x,y,z=w; d=[0]*6
    d[idx[(0,1)]]=a; d[idx[(1,2)]]=b; d[idx[(2,3)]]=c; d[idx[(0,2)]]=x; d[idx[(1,3)]]=y; d[idx[(0,3)]]=z
    return d
def canon(d):
    Ss=[S_of(d,s) for s in perms]; Sm=max(Ss)
    cands=[coords_rel(d,perms[i]) for i,S in enumerate(Ss) if S==Sm]
    return min(cands)
def gaps(w):
    d=from_w(w); Ss=sorted((S_of(d,s) for s in perms),reverse=True); return Ss
def tau2(w):  # 2*tau = 3*S2 + S*  (keep integers)
    Ss=gaps(w); return 3*Ss[1]+Ss[0]
def policy(w):
    a,b,c=w[:3]; vals=[a,b,c]; r=vals.index(min(vals)); return r   # adjacent pair (r,r+1), leftmost min
def step(w,outcome):  # outcome +1: upper (r) wins, -1: lower wins
    r=policy(w); d=from_w(w); e=idx[(r,r+1)]; d[e]+=outcome
    return canon(d)
def is_canonical(w):
    if min(w)<0: return False
    d=from_w(w); Ss=[S_of(d,s) for s in perms]; Sm=max(Ss)
    if S_of(d,perms[0])!=Sm: return False
    return canon(d)==tuple(w)
