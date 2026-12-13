import sys, collections, pickle, itertools
K=int(sys.argv[1]); T=int(sys.argv[2])
exec(open('t3cmp.py').read().split("diff=collections.Counter()")[0].replace("K=int(sys.argv[1]); T=int(sys.argv[2])",""))
NM='ABCDEFG'
def describe(d):
    Ss=Svals(d); Sm=max(Ss); Z=[i for i,S in enumerate(Ss) if S==Sm]; o=Z[0]; s=perms[o]
    def dd(u,v): return d[idx[(u,v)]] if u<v else -d[idx[(v,u)]]
    adj=[dd(s[i],s[i+1]) for i in range(K-1)]
    non=[(NM[s[i]]+NM[s[j]],dd(s[i],s[j])) for i in range(K) for j in range(i+2,K)]
    return ''.join(NM[x] for x in s), adj, non
cnt=collections.Counter(); shown=collections.Counter()
for d,t in sorted(depth.items(), key=lambda kv:kv[1]):
    if t>T-12: continue
    k,typ=kcost(d)
    ex=F[d]-(k-1)
    if ex>0:
        lead,adj,non=describe(d)
        zero_non=[p for p,v in non if v==0]
        key=(typ,ex,tuple(sorted(adj)),len(zero_non))
        cnt[key]+=1
        if shown[(typ,ex)]<4:
            shown[(typ,ex)]+=1
            print('t',t,typ,'excess',ex,'k',k,'leader',lead,'adj',adj,'nonadj',non)
print(sorted(cnt.items())[:40])
