import itertools, collections, sys
exec(open('fstar.py').read().split("def tau(d)")[0].replace("T=int(sys.argv[1]); pol=sys.argv[2] if len(sys.argv)>2 else 'adj'","T=0; pol='adj'"))
T=int(sys.argv[1])
def mlecoords(d):
    Ss=Svals(d); Sm=max(Ss); o=[i for i,S in enumerate(Ss) if S==Sm][0]; s=perms[o]
    def dd(u,v):  # d oriented u above v
        return d[idx[(u,v)]] if u<v else -d[idx[(v,u)]]
    a,b,c=dd(s[0],s[1]),dd(s[1],s[2]),dd(s[2],s[3]); x,y,z=dd(s[0],s[2]),dd(s[1],s[3]),dd(s[0],s[3])
    gaps=sorted((Sm-S)//2 for S in Ss)
    return (a,b,c,x,y,z), gaps[1]
layer={tuple([0]*P)}
for t in range(1,T+1):
    nl=set()
    for d in layer:
        e=move(d)
        for s in (1,-1):
            d1=list(d); d1[e]+=s; nl.add(tuple(d1))
    layer=nl
st=collections.Counter(); neg=collections.Counter(); mless=0
for d in layer:
    (a,b,c,x,y,z),m=mlecoords(d)
    for v,nm in ((x,'x'),(y,'y'),(z,'z')):
        if v<0: neg[nm]+=1
    if m<min(a,b,c): mless+=1
    st[(x,y,z)]+=1
print('t',T,'states',len(layer),'negative counts',dict(neg),'states with runner-up gap < min adjacent',mless)
print('most common (x,y,z):',st.most_common(12))
print('range x',min(k[0] for k in st),max(k[0] for k in st),'y',min(k[1] for k in st),max(k[1] for k in st),'z',min(k[2] for k in st),max(k[2] for k in st))
