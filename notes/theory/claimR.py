# Relaxed signed model: w in Z^3, objects (i,sigma) with S = sigma*w_i; splits = 4 sign patterns delta (up to global sign).
# D(obj) = (S* - S)/2 with S* = max|w_i|.  Margin(split) as in true model. Check Lemma A' and B' (with B_3 symmetry).
import itertools, sys
B=int(sys.argv[1]) if len(sys.argv)>1 else 8
DEL=[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]
OBJ=[(i,s) for i in range(3) for s in (1,-1)]
def margins(w):
    Ss={o:o[1]*w[o[0]] for o in OBJ}; Sm=max(Ss.values())
    D={o:(Sm-Ss[o]) for o in OBJ}  # (times 2, fine)
    Z=[o for o in OBJ if D[o]==0]
    out=[]
    for dl in DEL:
        side={o: o[1]*dl[o[0]] for o in OBJ}   # +1 or -1
        zs=set(side[o] for o in Z)
        if len(zs)>1: out.append(0); continue
        zsd=zs.pop()
        out.append(min(D[o] for o in OBJ if side[o]!=zsd))
    return out
def child(w,k,s):
    return tuple(w[i]+s*DEL[k][i] for i in range(3))
syms=[]
for perm in itertools.permutations(range(3)):
    for sg in itertools.product((1,-1),repeat=3):
        syms.append((perm,sg))
def act(sym,w):
    perm,sg=sym; e=[0,0,0]
    for i in range(3): e[perm[i]]=sg[i]*w[i]
    return tuple(e)
def act_split(sym,k):
    perm,sg=sym; dl=DEL[k]; e=[0,0,0]
    for i in range(3): e[perm[i]]=sg[i]*dl[i]
    e=tuple(e)
    for j,d in enumerate(DEL):
        if d==e or tuple(-x for x in d)==e: return j
vA=0; vBns=0; vB=0
for w in ((a,b,c) for a in range(0,B+1) for b in range(0,a+1) for c in range(-b,b+1)):
    if (w[0]-w[1])%2 or (w[1]-w[2])%2: continue   # same parity (reachable class)
    mg=margins(w); mm=min(mg)
    MM=[k for k in range(4) if mg[k]==mm]
    for P in MM:
        for Pp in range(4):
            if Pp==P: continue
            fail=False
            for s in (1,-1):
                c=child(w,Pp,s); mgc=margins(c)
                if mgc[P]!=min(mgc): fail=True
            if not fail: continue
            if mg[Pp]!=mm: vA+=1; continue
            vB+=1
            if not any(act(sy,w)==w and act_split(sy,Pp)==P for sy in syms): vBns+=1
print('B',B,'LemmaA violations',vA,'LemmaB fails',vB,'without symmetry',vBns)
