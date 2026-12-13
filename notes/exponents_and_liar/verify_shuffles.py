#!/usr/bin/env python3
"""Efficient independent checking of post-deletion sign-mask successors."""
from functools import cache
from itertools import combinations


class CutVerifier:
    def __init__(self,k,j,pairs):
        self.full_order=tuple(range(k))
        self.pairs=pairs
        perms=[]
        for places in combinations(range(k),j):
            first=set(places)
            counts=[0,j]
            ans=[]
            for t in range(k):
                c=int(t not in first)
                ans.append(counts[c])
                counts[c]+=1
            perms.append(tuple(ans))
        self.perms=tuple(sorted(perms))
        dims=len(self.perms)
        self.all=(1<<dims)-1
        self.rank=dict(zip(self.perms,range(dims)))
        self.map={pair:i for i,pair in enumerate(pairs)}
        self.split=[]
        self.cross=0
        for e,(a,b) in enumerate(pairs):
            v=sum(1<<i for i,p in enumerate(self.perms) if p.index(a)>p.index(b))
            self.split.append(v)
            if v:
                self.cross|=1<<e
        self.move=[]
        self.reorder=[]
        self.relabel=[]
        for p in self.perms:
            idx=[p.index(x) for x in range(k)]
            self.reorder.append(tuple(sorted(range(dims),key=lambda v:tuple(map(idx.__getitem__,self.perms[v])))))
            options=[]
            for a,b in pairs:
                x,y=p[a],p[b]
                e=self.map[(x,y) if x<y else (y,x)]
                options.append((e,x<y))
            self.move.append(tuple(options))
            tab=[]
            for start in range(0,len(pairs),7):
                values=[]
                for x in range(min(128,1 << (len(pairs)-start))):
                    out=0
                    while x:
                        low=x&-x
                        a,b=pairs[start+low.bit_length()-1]
                        u,v=idx[a],idx[b]
                        out |= 1 << self.map[(u,v) if u<v else (v,u)]
                        x ^= low
                    values.append(out)
                tab.append(values)
            self.relabel.append(tab)

    @cache
    def allow(self,mask):
        if not mask:
            return self.all
        low=mask&-mask
        n=low.bit_length()-1
        return self.allow(mask^low)&~self.split[n]

    @cache
    def decide(self,a,t):
        if a & (a-1)==0:
            return True
        if a.bit_count()>(1<<t):
            return False
        for split in self.split:
            x=a&split
            y=a^x
            if x and y and self.decide(x,t-1) and self.decide(y,t-1):
                return True
        return False

    @cache
    def depth(self,a):
        for t in range((a.bit_count()-1).bit_length(),len(self.pairs)+1):
            if self.decide(a,t):
                return t
        raise AssertionError('exact comparison-depth search failed')

    @cache
    def destinations(self,a,p):
        if a & (a-1)==0:
            assert a==(1<<p)
            return ((p,0),)
        t=self.depth(a)-1
        for e,retain in self.move[p]:
            x=a&self.split[e]
            y=a^x
            if not x or not y or not self.decide(x,t) or not self.decide(y,t):
                continue
            stay,change=(y,x) if retain else (x,y)
            alt=next(i for i in self.reorder[p] if change>>i&1)
            return tuple((n,m|(1<<e)) for branch,old in ((stay,p),(change,alt))
                         for n,m in self.destinations(branch,old))
        raise AssertionError('missing optimal zero query')

    def normalize(self,m,p):
        out=0
        for lookup in self.relabel[p]:
            out|=lookup[m&127]
            m>>=7
        assert m==0
        return out


class VerifySuccessors:
    def __init__(self,k,pairs,adj):
        self.k=k
        self.cuts=tuple((i,CutVerifier(k,j,pairs)) for j,i in enumerate(adj,1))

    def edges(self,u):
        opts=[]
        for i,s in self.cuts:
            known=u^(1<<i)
            a=s.allow(known&s.cross)
            opts.append((-s.depth(a),i,s,a,known))
        for j,(_,i,s,a,known) in enumerate(sorted(opts)):
            for new,added in s.destinations(a,0):
                assert added & known == 0
                c=added.bit_count()
                v=s.normalize(known|added,new)
                assert c>=1 and v.bit_count()==u.bit_count()-1+c
                yield v,j-(self.k-1)+c
