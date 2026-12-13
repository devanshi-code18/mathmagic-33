#!/usr/bin/env python3
"""Standalone exact checker for finite liar rank strategy certificates."""
from argparse import ArgumentParser
from collections import deque
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
import json


def verify(file, prune, shuffles):
    cert=json.loads(Path(file).read_text())
    k=int(cert['K'])
    orders=list(permutations(range(k)))
    pairs=list(combinations(range(k),2))
    L=len(pairs)
    ds={p:i for i,p in enumerate(pairs)}
    adj=[ds[j,j+1] for j in range(k-1)]
    adjmask=sum(1 << i for i in adj)
    full=(1 << len(orders))-1
    half=[]
    for a,b in pairs:
        packed=bytearray((len(orders)+7)//8)
        for j,o in enumerate(orders):
            if o.index(a)<o.index(b):
                packed[j//8] |= 1 << (j%8)
        half.append(int.from_bytes(packed,'little'))

    @lru_cache(maxsize=50000)
    def extensions(mask):
        z=full
        while mask:
            bit=mask & -mask
            z &= half[bit.bit_length()-1]
            mask ^= bit
        assert z
        return z

    @lru_cache(maxsize=50000)
    def can_sort(z,r):
        if z&(z-1)==0:
            return True
        if z.bit_count()>(1<<r):
            return False
        candidates=[]
        for a in half:
            x=z&a
            y=z^x
            if x and y:
                candidates.append((max(x.bit_count(),y.bit_count()),x,y))
        for _,x,y in sorted(candidates):
            if can_sort(x,r-1) and can_sort(y,r-1):
                return True
        return False

    @lru_cache(maxsize=50000)
    def depth(z):
        for r in range((z.bit_count()-1).bit_length(),L+1):
            if can_sort(z,r):
                return r
        raise AssertionError('failed to find noiseless decision tree')

    @lru_cache(maxsize=50000)
    def next_zero(mask):
        z=extensions(mask)
        r=depth(z)
        assert r>0
        for i, h in enumerate(half):
            x=z&h
            y=z^x
            if x and y and can_sort(x,r-1) and can_sort(y,r-1):
                assert not (mask >> i)&1
                schedule=i
                inverted=orders[(y&-y).bit_length()-1]
                break
        else:
            raise AssertionError('no optimal query')
        normal=mask | (1 << schedule)
        swapped=0
        for j,(u,v) in enumerate(pairs):
            a,b=inverted[u],inverted[v]
            i=ds[(a,b) if a<b else (b,a)]
            if normal&(1<<i):
                swapped |= 1<<j
        assert extensions(normal).bit_count() <= z.bit_count()-1
        assert extensions(swapped).bit_count() <= z.bit_count()-1
        return normal,swapped

    @lru_cache(maxsize=50000)
    def finishes(mask):
        if mask & adjmask == adjmask:
            return frozenset([mask])
        return frozenset().union(*(finishes(x) for x in next_zero(mask)))

    label = dict(cert['labels'])
    assert len(label)==len(cert['labels'])
    assert all(0<=m<(1<<L) and m&adjmask==adjmask for m in label)
    assert depth(full)==cert['S']
    bmax=max(label.values())
    assert bmax==cert['B_max']
    # This verifier accepts a negative target too; success at S requires bmax<=S.
    for f in finishes(0):
        assert label[f]>=f.bit_count()
    seen=set(finishes(0))
    todo=deque(seen)
    checks=0
    skipped=0
    if prune:
        assert bmax<=cert['S']
    if shuffles:
        from verify_shuffles import VerifySuccessors
        successors=VerifySuccessors(k,pairs,adj).edges
    else:
        def successors(u):
            priority=sorted(adj,key=lambda i:(-depth(extensions(u ^ (1<<i))),i))
            for j,i in enumerate(priority):
                for v in finishes(u ^ (1<<i)):
                    c=v.bit_count()-u.bit_count()+1
                    assert c>=1
                    yield v,j-(k-1)+c
    while todo:
        u=todo.popleft()
        if prune and label[u]+L-u.bit_count() <= cert['S']:
            # Along any future phase, B rises by at most the increase in size.
            skipped+=1
            continue
        for v,delta in successors(u):
            assert label[v]>=label[u]+delta
            checks += 1
            if v not in seen:
                seen.add(v)
                todo.append(v)
    if not prune:
        assert seen==set(label)
    print(f'{file}: K={k}, S={cert["S"]}, states={len(label)}, inequalities={checks}, certified additive upper={bmax}; visited={len(seen)}, pruned={skipped}')


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--prune-safe',action='store_true')
    p.add_argument('--two-chains',action='store_true')
    p.add_argument('certificates',nargs='+')
    a=p.parse_args()
    for filename in a.certificates:
        verify(filename,a.prune_safe,a.two_chains)
