import sys, itertools
K=int(sys.argv[1]); T=int(sys.argv[2])
exec(open('gbound.py').read().split("layer={tuple([0]*P)}")[0].split("K=int(sys.argv[1]); T=int(sys.argv[2]); tb=sys.argv[3] if len(sys.argv)>3 else 'first'")[1])
layer={tuple([0]*P)}
for t in range(1,T+1):
    nl=set()
    for d in layer:
        e=moves(d)[0]
        for s in (1,-1):
            d1=list(d); d1[e]+=s; nl.add(tuple(d1))
    layer=nl
    w=-99; w2=-99
    for d in layer:
        Ss=sorted(Svals(d),reverse=True); us=(t-Ss[0])//2; u2=(t-Ss[1])//2
        w=max(w, t-(K-1)*u2-us); w2=max(w2,t-K*u2)
    print('t',t,'max t-(K-1)u2-u*',w,' max t-K u2',w2,flush=True)
