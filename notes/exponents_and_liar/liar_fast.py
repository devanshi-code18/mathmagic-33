#!/usr/bin/env python3
"""A second graph generator using two-chain shuffle sets for post-deletion phases."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
from liar_graph import PhaseGraph


class Shuffles:
    def __init__(self, k, cut, pairs, idx):
        self.pairs=pairs
        self.idx=idx
        perms=[]
        for places in combinations(range(k),cut):
            head,tail=iter(range(cut)),iter(range(cut,k))
            perms.append(tuple(next(head) if j in places else next(tail) for j in range(k)))
        self.p=tuple(sorted(perms))
        self.n=len(self.p)
        self.full=(1 << self.n)-1
        self.split=tuple(sum(1 << i for i,u in enumerate(self.p) if u.index(x)<u.index(y)) for x,y in pairs)
        self.cross=sum(1 << i for i,h in enumerate(self.split) if h!=self.full)
        self.query=[]
        self.lex=[]
        self.mapchunks=[]
        for p in self.p:
            inv=[p.index(x) for x in range(k)]
            self.lex.append(tuple(1 << i for i in sorted(range(self.n),key=lambda i:tuple(inv[x] for x in self.p[i]))))
            transformed=tuple((idx[tuple(sorted((p[u],p[v])))],p[u]<p[v]) for u,v in pairs)
            self.query.append(transformed)
            dest=[0]*len(pairs)
            for new_i,(old_i,_) in enumerate(transformed):
                dest[old_i]=new_i
            chunks=[]
            for start in range(0,len(pairs),7):
                chunk=[0]*128
                for z in range(1,128):
                    b=z&-z
                    pos=start+b.bit_length()-1
                    chunk[z]=chunk[z^b] | ((1 << dest[pos]) if pos<len(pairs) else 0)
                chunks.append(chunk)
            self.mapchunks.append(chunks)

    @lru_cache(None)
    def allowed_cross(self, mask):
        if not mask:
            return self.full
        bit=mask&-mask
        return self.allowed_cross(mask^bit) & self.split[bit.bit_length()-1]

    @lru_cache(None)
    def height(self, a):
        n=a.bit_count()
        if n<=1:
            return 0
        lower=(n-1).bit_length()
        value=n-1
        for h in self.split:
            b=a&h
            c=a^b
            if not b or not c:
                continue
            if 1+(max(b.bit_count(),c.bit_count())-1).bit_length()>=value:
                continue
            value=min(value,1+max(self.height(b),self.height(c)))
            if value==lower:
                break
        return value

    @lru_cache(None)
    def terminal(self, a, pi):
        assert (1 << pi)&a
        if a&(a-1)==0:
            return ((pi,0),)
        target=self.height(a)-1
        for e,forward in self.query[pi]:
            b=a&self.split[e]
            c=a^b
            if not b or not c or self.height(b)>target or self.height(c)>target:
                continue
            keep,rev=(b,c) if forward else (c,b)
            first=next(h for h in self.lex[pi] if rev&h)
            ans={(j,mask|(1 << e)) for j,mask in self.terminal(keep,pi)}
            ans.update((j,mask|(1 << e)) for j,mask in self.terminal(rev,first.bit_length()-1))
            return tuple(ans)
        raise AssertionError('no optimal zero query')

    def newmask(self, u, p):
        value=0
        for chunk in self.mapchunks[p]:
            value |= chunk[u&127]
            u >>= 7
        assert not u
        return value


class Fast(PhaseGraph):
    def __init__(self, k):
        super().__init__(k,'optimal-first')
        assert k<=9
        self.shuffles=[Shuffles(k,j,self.edges,self.edgeidx) for j in range(1,k)]

    def phases(self,mask):
        todo=[]
        for j,e in enumerate(self.adj):
            sh=self.shuffles[j]
            u=mask ^ (1 << e)
            a=sh.allowed_cross(u&sh.cross)
            todo.append((-sh.height(a),e,u,a,sh))
        result={}
        for j,(_,e,u,a,sh) in enumerate(sorted(todo)):
            for pi,new in sh.terminal(a,0):
                v=sh.newmask(u|new,pi)
                c=new.bit_count()
                assert v & self.required_mask == self.required_mask
                assert v.bit_count()==mask.bit_count()+c-1
                w=j-(self.k-1)+c
                result[v]=max(result.get(v,-self.k),w)
        return tuple(result.items())


def main():
    args=ArgumentParser()
    args.add_argument('K',type=int)
    args.add_argument('--certificate',type=Path)
    a=args.parse_args()
    model=Fast(a.K)
    values,bmax,path=model.proof(True)
    s=model.height(model.full)
    print(f'K={a.K}, S={s}, states={len(values)}, B={bmax}, witness={path}')
    if a.certificate:
        a.certificate.write_text(json.dumps({'K':a.K,'S':s,'B_max':bmax,'labels':sorted(values.items())},separators=(',',':'))+'\n')


if __name__=='__main__':
    main()
