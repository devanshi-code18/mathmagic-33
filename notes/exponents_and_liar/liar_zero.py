#!/usr/bin/env python3
"""Exact finite liar checks for the ranking strategy with optimized zero phases."""
from argparse import ArgumentParser
from functools import lru_cache
from exact_checks import Model


class TieRanks(Model):
    def __init__(self,k):
        super().__init__(k)
        self.full = (1 << len(self.perms))-1
        self.halves = tuple(sum(1 << i for i,s in enumerate(self.perms) if s.index(a)<s.index(b)) for a,b in self.edges)
    @lru_cache(maxsize=25000)
    def positive_allowed(self, mask):
        if not mask:
            return self.full
        lo = mask & -mask
        return self.positive_allowed(mask ^ lo) & self.halves[lo.bit_length()-1]

    @lru_cache(maxsize=100000)
    def can_sort(self, allowed, remaining):
        count=allowed.bit_count()
        if count<=1:
            return True
        if count>(1 << remaining):
            return False
        viable=[]
        cap=1 << (remaining-1)
        for h in self.halves:
            a=allowed & h
            b=allowed ^ a
            if not a or not b:
                continue
            size=max(a.bit_count(),b.bit_count())
            if size<=cap:
                viable.append((size,a,b))
        return any(self.can_sort(a,remaining-1) and self.can_sort(b,remaining-1)
                   for _,a,b in sorted(viable))

    @lru_cache(maxsize=100000)
    def height(self, allowed):
        for steps in range((allowed.bit_count()-1).bit_length(),self.nedge+1):
            if self.can_sort(allowed,steps):
                return steps
        raise AssertionError('exact sorting-depth search failed')

    @lru_cache(maxsize=100000)
    def zero_move(self, mask, rule):
        allowed=self.positive_allowed(mask)
        depth=self.height(allowed)
        options=[]
        for i,h in enumerate(self.halves):
            a=allowed & h
            b=allowed^a
            if not a or not b:
                continue
            first=(b & -b).bit_length()-1
            if rule=='optimal-first':
                if self.can_sort(a,depth-1) and self.can_sort(b,depth-1):
                    return i,self.perms[first]
            else:
                if self.can_sort(a,depth-1) and self.can_sort(b,depth-1):
                    x,y=self.height(a),self.height(b)
                    options.append(((max(a.bit_count(),b.bit_count()),x+y,i),i,first))
        _,i,rev=min(options)
        return i,self.perms[rev]

    def advance(self, d, zero_rule, positive_rule):
        v=min(d[i] for i in self.adj)
        mask=sum(1 << j for j,x in enumerate(d) if x)
        if v:
            choices=[i for i in self.adj if d[i]==v]
            if positive_rule=='hard-first':
                choices.sort(key=lambda i:(-self.height(self.positive_allowed(mask ^ (1 << i))),i))
            elif positive_rule=='easy-first':
                choices.sort(key=lambda i:(self.height(self.positive_allowed(mask ^ (1 << i))),i))
            i=choices[0]
            return self.upd(d,i,1),self.upd(d,i,-1)
        i,rev=self.zero_move(mask,zero_rule)
        plus=self.upd(d,i,1)
        minus=tuple(1 if self.edgeidx[tuple(sorted((rev[a],rev[b])))]==i else d[self.edgeidx[tuple(sorted((rev[a],rev[b])))]] for a,b in self.edges)
        return plus,minus

    def run(self, upper, zero_rule, positive_rule):
        states={self.zero}
        sharp={}
        delta=[]
        for n in range(upper+1):
            worst=min((n-sum(d))//2+min(d[i] for i in self.adj) for d in states)
            delta.append(n-self.k*worst)
            if worst-1 not in sharp:
                sharp[worst-1]=n
            if n==upper:
                break
            nxt=set()
            for d in states:
                nxt.update(self.advance(d,zero_rule,positive_rule))
            states=nxt
        return sharp,delta,len(states)


def main():
    parser=ArgumentParser()
    parser.add_argument('K',type=int)
    parser.add_argument('e',type=int)
    a=parser.parse_args()
    m=TieRanks(a.K)
    zero_opt=m.height(m.full)
    print(f'K={m.k}; noiseless optimum {zero_opt}; max e={a.e}',flush=True)
    for z in ('optimal-first','optimal-balanced'):
        for p in ('left','hard-first','easy-first'):
            nmax=m.k*a.e+m.nedge
            sharp,delta,states=m.run(nmax,z,p)
            achieved=tuple(sharp[e]-m.k*e for e in range(a.e+1))
            assert all(x<=m.nedge for x in achieved)
            print(f'{z} {p}: additive constants {achieved}; max t-Ku2={max(delta)}; states={states}',flush=True)


if __name__=='__main__':
    main()
