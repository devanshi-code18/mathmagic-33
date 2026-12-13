#!/usr/bin/env python3
"""Exhaustive finite proof for all-e liar upper bounds under a fixed tie rule."""
from argparse import ArgumentParser
from heapq import heappop, heappush
from functools import lru_cache
from pathlib import Path
import json
from liar_zero import TieRanks


class PhaseGraph(TieRanks):
    def __init__(self,k,zero_rule):
        super().__init__(k)
        self.zero_rule=zero_rule
        self.required_mask=sum(1 << i for i in self.adj)

    @lru_cache(maxsize=25000)
    def finish_zero(self,mask):
        if mask & self.required_mask == self.required_mask:
            return ((mask,0),)
        i,rev=self.zero_move(mask,self.zero_rule)
        a=mask | (1 << i)
        b=0
        for j,(u,v) in enumerate(self.edges):
            old=self.edgeidx[tuple(sorted((rev[u],rev[v])))]
            if a & (1 << old):
                b |= 1 << j
        result={}
        for child in (a,b):
            for dest,cost in self.finish_zero(child):
                result[dest]=max(result.get(dest,0),cost+1)
        return tuple(result.items())

    def phases(self,mask):
        assert mask & self.required_mask == self.required_mask
        by_priority=sorted(self.adj,key=lambda i:(-self.height(self.positive_allowed(mask ^ (1 << i))),i))
        result={}
        for j,i in enumerate(by_priority):
            without=mask ^ (1 << i)
            for dest,cost in self.finish_zero(without):
                assert dest.bit_count() == mask.bit_count()+cost-1
                weight=j-(self.k-1)+cost
                result[dest]=max(result.get(dest,-self.k),weight)
        return tuple(result.items())

    def proof(self, report=False):
        bound=dict(self.finish_zero(0))
        parent={m:None for m in bound}
        initial=dict(bound)
        buckets=[[] for _ in range(self.nedge+1)]
        for m,b in bound.items():
            heappush(buckets[m.bit_count()],(-b,m))
        for size,q in enumerate(buckets):
            settled=set()
            while q:
                neg,u=heappop(q)
                if neg!=-bound[u] or u in settled:
                    continue
                settled.add(u)
                assert bound[u]<=size
                if u in initial:
                    assert bound[u]>=initial[u]
                for v,weight in self.phases(u):
                    n=v.bit_count()
                    assert n>=size
                    assert n>size or weight<=0
                    new=bound[u]+weight
                    if v not in bound or new>bound[v]:
                        assert v not in settled
                        bound[v]=new
                        parent[v]=u
                        heappush(buckets[n],(-new,v))
            if report and settled:
                print(f'graph layer {size}: {len(settled)} settled, {len(bound)} discovered, max B={max(bound.values())}',flush=True)
        worst=max(bound,key=bound.__getitem__)
        trail=[(worst,bound[worst])]
        while parent[trail[-1][0]] is not None:
            x=parent[trail[-1][0]]
            trail.append((x,bound[x]))
        return bound,max(bound.values()),trail[::-1]


def main():
    p=ArgumentParser()
    p.add_argument('K',type=int)
    p.add_argument('--zero',default='optimal-first',choices=('optimal-first','optimal-balanced'))
    p.add_argument('--certificate',type=Path)
    p.add_argument('--progress',action='store_true')
    a=p.parse_args()
    m=PhaseGraph(a.K,a.zero)
    labels,bound,path=m.proof(a.progress)
    s=m.height(m.full)
    print(f'K={a.K} zero={a.zero}: S={s}; graph states={len(labels)}; B upper={bound}; worst path={path}')
    if a.certificate:
        if a.zero!='optimal-first':
            raise ValueError('standalone verifier specifies optimal-first')
        a.certificate.write_text(json.dumps({'K':a.K,'S':s,'B_max':bound,'labels':sorted(labels.items())},separators=(',',':'))+'\n')


if __name__=='__main__':
    main()
