#!/usr/bin/env python3
"""Exact policy, optimal-value, and liar checks for Math Magic #33 T3."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import csv


def dstr(x, places=9):
    scale = 10**places
    z = x.numerator * scale // x.denominator
    i, j = divmod(z, scale)
    return f'{i}.{j:0{places}d}'


def ceilstr(x, places=7):
    scale = 10**places
    return dstr(Q(-(-x.numerator * scale // x.denominator), scale), places)


def ln_piece(x):
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    y, t2, s = t, t*t, Q(0)
    for k in range(25):
        s += 2*y/(2*k+1)
        y *= t2
    return s, s + 2*y/(51*(1-t2))


LN2 = ln_piece(Q(2))


def ln_bounds(x):
    assert x >= 1
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < (1 << k):
        k -= 1
    lo, hi = ln_piece(x/(1 << k))
    return lo+k*LN2[0], hi+k*LN2[1]


def root_bounds(x, k):
    scale = 10**20
    lo, hi = 0, scale+1
    while lo+1 < hi:
        t = (lo+hi)//2
        if t**k*x.denominator <= x.numerator*scale**k:
            lo = t
        else:
            hi = t
    return Q(lo, scale), Q(hi, scale)


def exponent_bounds(k, p):
    q = 1-p
    a, b = root_bounds(p**(k-1)*q, k)
    c, d = root_bounds(q**(k-1)*p, k)
    return ln_bounds(1/(b+d))[0], ln_bounds(1/(a+c))[1]


def boundsstr(lo, hi, places=7):
    return f'[{dstr(lo, places)},{ceilstr(hi, places)}]'


class Model:
    def __init__(self, k):
        self.k = k
        self.perms = tuple(permutations(range(k)))
        self.edges = tuple(combinations(range(k), 2))
        self.nedge = len(self.edges)
        self.edgeidx = {e: n for n, e in enumerate(self.edges)}
        self.adj = tuple(self.edgeidx[i,i+1] for i in range(k-1))
        self.zero = (0,)*self.nedge
        self.power = {}
        self.nscore = tuple((s[0], tuple(i for i,(a,b) in enumerate(self.edges)
                                         if s.index(a) > s.index(b))) for s in self.perms)
        self.swaps = {i: self.swap_map(i) for i in self.adj}

    def swap_map(self, i):
        a, b = self.edges[i]
        perm = list(range(self.k))
        perm[a], perm[b] = b, a
        return tuple(self.edgeidx[tuple(sorted((perm[u], perm[v])))] for u,v in self.edges)

    @staticmethod
    def upd(d, i, delta):
        return d[:i] + (d[i]+delta,) + d[i+1:]

    def rank_step(self, d):
        i = min(self.adj, key=d.__getitem__)
        plus = self.upd(d, i, 1)
        if d[i]:
            return plus, self.upd(d, i, -1)
        minus = [d[j] for j in self.swaps[i]]
        minus[i] = 1
        return plus, tuple(minus)

    def canon(self, d):
        # Canonical under relabeling: profiles give a total order of classes;
        # enumerate only permutations inside equal-profile classes.
        mat = [[0]*self.k for _ in range(self.k)]
        for (a,b), ds in zip(self.edges, d):
            mat[a][b], mat[b][a] = ds, -ds
        by_profile = defaultdict(list)
        for i, r in enumerate(mat):
            by_profile[tuple(sorted(r))].append(i)
        orders = product(*(permutations(by_profile[x]) for x in sorted(by_profile)))
        best = None
        for blocks in orders:
            p = sum(blocks, ())
            candidate = tuple(mat[p[i]][p[j]] for i,j in self.edges)
            if best is None or candidate < best:
                best = candidate
        return best

    def forest_roots(self, d):
        children = {b if x > 0 else a for (a,b), x in zip(self.edges,d) if x}
        return [a for a in range(self.k) if a not in children]

    def forest_step(self, d):
        roots = self.forest_roots(d)
        if len(roots) > 1:
            i = self.edgeidx[roots[0],roots[1]]
            assert d[i] == 0
        else:
            i = min((j for j,x in enumerate(d) if x), key=lambda j: abs(d[j]))
        return self.canon(self.upd(d,i,1)), self.canon(self.upd(d,i,-1))

    def weights(self, n, p):
        key = n,p
        if key not in self.power:
            a, b = p.numerator, p.denominator-p.numerator
            self.power[key] = tuple(a**(n-j)*b**j for j in range(n+1))
        return self.power[key]

    def histogram(self, d, n):
        base = (n-sum(d))//2
        counts = [Counter() for _ in range(self.k)]
        for top, inv in self.nscore:
            counts[top][base + sum(d[j] for j in inv)] += 1
        return counts

    def exact_opt(self, n, ps):
        weights = [self.weights(n,p) for p in ps]

        @lru_cache(None)
        def value(d, remaining):
            if not remaining:
                counts = self.histogram(d,n)
                best_u = min(min(c) for c in counts)
                return tuple((w[best_u],max(sum(w[j]*cnt for j,cnt in c.items()) for c in counts))
                             for w in weights)
            best = [(0,0)]*len(ps)
            for i in range(self.nedge if any(d) else 1):
                left, right = (value(transition(d,i,s), remaining-1) for s in (1,-1))
                best = [(max(a,x+z),max(b,y+w)) for (a,b),(x,y),(z,w) in zip(best,left,right)]
            return tuple(best)

        @lru_cache(None)
        def transition(d,i,s):
            return self.canon(self.upd(d,i,s))

        result = {p: tuple(Q(z,factorial(self.k)*p.denominator**n) for z in pair)
                  for p, pair in zip(ps,value(self.zero,n))}
        value.cache_clear()
        transition.cache_clear()
        return result

    def exact_policy(self, name, last, sample, ps, liar_e=0):
        states = Counter({self.zero:1})
        result = {}
        liars = {}
        step = self.rank_step if name == 'rank' else self.forest_step
        for n in range(last+1):
            if n in sample:
                buckets = [Counter(),Counter(),Counter()]
                for d, leaves in states.items():
                    h = self.histogram(d,n)
                    top = 0 if name == 'rank' else self.forest_roots(d)[0]
                    if name == 'rank':
                        buckets[0][(n-sum(d))//2] += leaves
                    for j,cnt in h[top].items():
                        buckets[1][j] += leaves*cnt
                    # Preserve the group structure to score posterior-optimal W.
                    for p in ps:
                        w = self.weights(n,p)
                        buckets[2][p] += leaves*max(sum(w[j]*cnt for j,cnt in c.items()) for c in h)
                for p in ps:
                    w = self.weights(n,p)
                    den = factorial(self.k)*p.denominator**n
                    result[n,p] = tuple(Q(sum(w[j]*cnt for j,cnt in b.items()),den) for b in buckets[:2]) + (Q(buckets[2][p],den),)
            if name == 'rank' and n >= self.nedge-1 and (n-self.nedge+1) % self.k in (0,1):
                e = (n-self.nedge+1)//self.k
                if e <= liar_e:
                    # Relative to returned pi, every other order reverses an adjacent pair,
                    # and the cheapest alternative is the cheapest single adjacent swap.
                    second = min((n-sum(d))//2 + min(d[i] for i in self.adj) for d in states)
                    liars[e,n] = (len(states),second)
                    if n == self.k*e+self.nedge:
                        assert second > e, (self.k,e,n,second)
            if n == last:
                break
            after = Counter()
            for d, leaves in states.items():
                x,y = step(d)
                after[x] += leaves
                after[y] += leaves
            states = after
            assert sum(states.values()) == 1 << (n+1)
        return result, liars


def reads(root, name, k):
    if root is None:
        return {}
    path = Path(root)/'results'/(f'R_K{k}.tsv' if name == 'R' else f'values_W_K{k}.tsv')
    with path.open() as f:
        rows = csv.DictReader(f, delimiter='\t')
        if name == 'R':
            return {int(x['N']):Q(x['prob']) for x in rows}
        return {int(x['N']):Q(int(x['num']),int(x['den'])) for x in rows}


def certificate_checks(model, n):
    # Independent verifier on labelled ranking transcripts. At a leaf, recover
    # the witnesses from the full history, as in the proof, for EVERY true order.
    k, ed, adj = model.k, model.edges, model.adj
    histories = []
    checked = Counter()
    witness_max = 0
    for s in model.perms:
        sign = tuple(1 if s.index(a)<s.index(b) else -1 for a,b in ed)
        histories.append((s,sign))

    def recurse(t, d, order, nets, mins, queried, orders):
        nonlocal witness_max
        if t < n:
            current = tuple(model.edgeidx[tuple(sorted((order[j],order[j+1])))] for j in range(k-1))
            slot = min(range(k-1),key=lambda j: abs(d[current[j]]))
            i = current[slot]
            sign = 1 if order[slot] < order[slot+1] else -1
            assert sign*d[i] >= 0
            for win in (True,False):
                new = model.upd(d,i,sign if win else -sign)
                nxt = order
                if not win and d[i] == 0:
                    nxt = order[:slot]+order[slot:slot+2][::-1]+order[slot+2:]
                nxtmin = min(abs(new[model.edgeidx[tuple(sorted(e))]]) for e in zip(nxt,nxt[1:]))
                recurse(t+1,new,nxt,nets+[new],mins+[nxtmin],queried+[i],orders+[nxt])
            return
        for (a,b), x in zip(ed,d):
            assert x == 0 or ((x>0) == (order.index(a)<order.index(b)))
        for truth, signs in histories:
            if truth == order:
                continue
            groups = defaultdict(list)
            x = tuple(a*b for a,b in zip(d,signs))
            for i,h in enumerate(x):
                if h < 2:
                    continue
                z = max(j for j in range(n+1) if nets[j][i]==0)
                tmark = next(j for j in range(z+1,n+1) if nets[j][i]*signs[i]==h)-1
                assert queried[tmark]==i and mins[tmark]==h-1>0
                left = max(j for j in range(tmark) if mins[j]==0)+1
                right = next((j for j in range(tmark+1,n+1) if mins[j]==0),n+1)
                groups[left,right].append((tmark,h-1,i))
            intervals = []
            used = set()
            negative = 0
            for (left,right), marks in groups.items():
                assert len(marks) <= k-2
                tmark,h,i = max(marks,key=lambda j:j[1])
                pi = orders[tmark]
                assert all(orders[j]==pi for j in range(left,right))
                if right <= n:
                    w = queried[right-1]
                    assert nets[right][w]==0
                else:
                    a,b = next((a,b) for a,b in zip(pi,pi[1:]) if truth.index(a)>truth.index(b))
                    w = model.edgeidx[tuple(sorted((a,b)))]
                assert all(w!=r[2] for r in marks)
                zz = nets[tmark][w]*signs[w]
                assert abs(zz)>=h
                if zz>0:
                    start,end = tmark,right
                else:
                    start,end = max(j for j in range(tmark) if nets[j][w]==0),tmark
                assert 0<=start<end<=n
                interval_set = {(w,j) for j in range(start+1,end+1)}
                assert not interval_set & used
                used |= interval_set
                intervals.append((w,start,end))
                negative += (nets[end][w]-nets[start][w])*signs[w]
                checked['negative_witnesses' if zz<0 else 'positive_witnesses'] += 1
            witness_max = max(witness_max,len(intervals))
            assert sum(x)+(k-2)*negative <= model.nedge-1
            assert n-k*((n-sum(x))//2) <= model.nedge-1
            checked['error_paths'] += 1
        checked['result_paths'] += 1

    pi = tuple(range(k))
    recurse(0,model.zero,pi,[model.zero],[0],[],[pi])
    return dict(checked),witness_max


def forest_certificate_checks(model, n):
    k, ed = model.k, model.edges
    d = k-1
    signed_truths = [(s[0],tuple(1 if s.index(a)<s.index(b) else -1 for a,b in ed)) for s in model.perms]
    checked=Counter()

    def run(t, row, best_m, peak):
        roots=model.forest_roots(row)
        active=tuple(i for i,z in enumerate(row) if z)
        assert len(roots)==k-len(active)
        m=min(abs(row[i]) for i in active) if len(roots)==1 else 0
        if m>best_m:
            best_m,peak=m,row
        assert max(map(abs,row))<=best_m+1
        if t<n:
            e=model.edgeidx[roots[0],roots[1]] if len(roots)>1 else min(active,key=lambda i:abs(row[i]))
            for s in (1,-1):
                run(t+1,model.upd(row,e,s),best_m,peak)
            return
        checked['result_paths'] += 1
        for best,sgn in signed_truths:
            if best==roots[0]:
                continue
            y=tuple(z*s for z,s in zip(row,sgn))
            assert sum(z>0 for z in y) <= d-1
            if best_m:
                v=tuple(z*s for z,s in zip(peak,sgn))
                assert sum(z!=0 for z in v)==d
                assert all(not z or best_m<=abs(z)<=best_m+1 for z in v)
                assert any(z!=0 and u<=0 for z,u in zip(v,y))
                tf=lambda z:min(z,d*z)
                score=sum(tf(z)+tf(u-z) for z,u in zip(v,y))
                checked['positive_peak']+=1
            else:
                score=sum(y)
            assert score<=d-1
            assert n-k*((n-sum(y))//2)<=d-1
            checked['error_paths']+=1

    run(0,model.zero,0,model.zero)
    return dict(checked)


def main():
    args = ArgumentParser()
    args.add_argument('--m1'); args.add_argument('--m3')
    args.add_argument('--depth', type=int, default=11)
    args.add_argument('--liar-e', type=int, default=4)
    args.add_argument('--last3', type=int, default=100)
    args.add_argument('--last4', type=int, default=38)
    args.add_argument('--last5', type=int, default=30)
    args.add_argument('--output', default='RESULTS.tsv')
    pset = (Q(11,21),Q(2,3),Q(3,4),Q(9,10))
    a = args.parse_args()
    with open(a.output,'w') as out:
        print('K\tN\tp\tpolicy\tobjective\tsuccess\terror\tsuccess_decimal_truncated\toptimum\tcomparison\trate_enclosure\ttarget_enclosure',file=out)
        for k,last,dp_max in [(3,a.last3,9),(4,a.last4,9),(5,a.last5,7)]:
            m = Model(k)
            last = max(last,k*a.liar_e+m.nedge)
            sample = set(range(dp_max+1)) | {10,11,12,15,20,25,30,35,38,40,50,60,80,100,last}
            rank,liars = m.exact_policy('rank',last,sample,pset,a.liar_e)
            forest,_ = m.exact_policy('forest',last,sample,pset)
            print(f'K={k}: exhaustive liar rows (e,N,states,minimum wrong-order upsets)',flush=True)
            for key,(states,second) in liars.items():
                print(*key,states,second,flush=True)
            print(f'K={k}: labelled transcript witness checks: {certificate_checks(m,a.depth)}',flush=True)
            baseline = {name:reads(root,name,k) for name,root in [('R',a.m1),('W',a.m3)]}
            small_opt = {n:m.exact_opt(n,pset) for n in range(dp_max+1)}
            for n, per_p in small_opt.items():
                for j,name in enumerate(['R','W']):
                    if n in baseline[name]:
                        assert per_p[Q(2,3)][j] == baseline[name][n]
            for n,p in rank:
                for name,obj,idx in [('rank','R',0),('rank','W',1),('rank+MAP','W',2),('forest','W',1),('forest+MAP','W',2)]:
                    success = (rank if name.startswith('rank') else forest)[n,p][idx]
                    error = 1-success
                    rate = boundsstr(*(x/n for x in ln_bounds(1/error))) if n else '-'
                    target = boundsstr(*exponent_bounds(k,p))
                    opt = (small_opt[n][p][obj=='W'] if n in small_opt else
                           baseline[obj].get(n) if p==Q(2,3) else None)
                    if opt is not None:
                        assert success <= opt, (k,n,p,name,obj,success,opt)
                    print(k,n,p,name,obj,success,error,dstr(success),opt if opt is not None else '-',
                          '=' if success==opt else '<' if opt is not None else '-',rate,target,sep='\t',file=out)
            out.flush()
            print(f'K={k}: exact {len(rank)*5} policy rows to N={last}; all reference checks passed',flush=True)


if __name__ == '__main__':
    main()
