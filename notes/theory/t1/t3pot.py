import sys, collections, pickle
K=int(sys.argv[1]); T=int(sys.argv[2])
exec(open('t3test.py').read().split("layer={tuple([0]*P)}")[0].replace("K=int(sys.argv[1]); T=int(sys.argv[2])",""))
def u2us(d,t):
    Ss=sorted(Svals(d),reverse=True); return (t-Ss[1])//2,(t-Ss[0])//2
# Psi increment is state-determined: dPsi = 1 - (K-1)*du2 - dus ; du2, dus from S changes
def dpsi(d,c):
    S=sorted(Svals(d),reverse=True); S2=sorted(Svals(c),reverse=True)
    du2=(1-(S2[1]-S[1]))//2; dus=(1-(S2[0]-S[0]))//2
    return 1-(K-1)*du2-dus
depth={tuple([0]*P):0}; fr=[tuple([0]*P)]; ch={}
for t in range(1,T+1):
    nf=[]
    for d in fr:
        e=choose(d); cs=[]
        for o in (1,-1):
            c=list(d); c[e]+=o; c=canonD(tuple(c)); cs.append((c,dpsi(d,c)))
            if c not in depth: depth[c]=t; nf.append(c)
        ch[d]=cs
    fr=nf
F={d:0 for d in depth}
for it in range(200):
    chg=0
    for d,cs in ch.items():
        v=max(0,max(dp+F[c] for c,dp in cs))
        if v>F[d]: F[d]=v; chg+=1
    if not chg: break
print('K',K,'states',len(depth),'F*(0)=',F[tuple([0]*P)])
pickle.dump((depth,ch,F),open('t3pot_K%d.pkl'%K,'wb'))
