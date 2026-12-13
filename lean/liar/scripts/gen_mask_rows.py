#!/usr/bin/env python3
"""Turn T3's sign-mask certificate into a local proof table.

This generator is not trusted. Lean checks legal queries, all range bounds,
and both successor inequalities on the complete emitted table.
"""
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from sys import argv
import heapq
import json


def rows(source):
    cert = json.loads(Path(source).read_text())
    k = cert['K']
    d = k - 1
    target = cert['S']
    pairs = list(combinations(range(k), 2))
    loc = {p:i for i,p in enumerate(pairs)}
    adj = [loc[i,i+1] for i in range(d)]
    adjmask = sum(1<<i for i in adj)
    orders = list(permutations(range(k)))
    all_orders = (1<<len(orders))-1
    halves = []
    for a,b in pairs:
        bits = bytearray((len(orders)+7)//8)
        for j,p in enumerate(orders):
            if p.index(a)<p.index(b):
                bits[j//8] |= 1 << (j%8)
        halves.append(int.from_bytes(bits, 'little'))
    label = dict(cert['labels'])
    action = {}
    todo = []

    @lru_cache(maxsize=50000)
    def extensions(m):
        if not m:
            return all_orders
        bit = m & -m
        return extensions(m ^ bit) & halves[bit.bit_length()-1]

    @lru_cache(maxsize=50000)
    def can_sort(z,r):
        if z.bit_count()<=1:
            return True
        if z.bit_count() > 1<<r:
            return False
        for h in halves:
            x,y = z&h,z&~h
            if x and y and can_sort(x,r-1) and can_sort(y,r-1):
                return True
        return False

    @lru_cache(maxsize=50000)
    def depth(z):
        for r in range((z.bit_count()-1).bit_length(),len(pairs)+1):
            if can_sort(z,r):
                return r
        raise ValueError('no finite tree')

    def reorient(mask,rho):
        return sum(1<<i for i,(a,b) in enumerate(pairs)
                   if mask >> loc[tuple(sorted((rho[a],rho[b])))] & 1)

    def credit(mask, val):
        if mask & adjmask == adjmask:
            assert mask in label and label[mask] >= val, (mask,val,label.get(mask))
        elif mask not in label:
            label[mask] = val
            heapq.heappush(todo,(mask.bit_count(),mask))
        else:
            label[mask] = max(val,label[mask])

    credit(0,0)
    positives = list(cert['labels'])
    for m,g in positives:
        assert m & adjmask == adjmask
        priority = sorted(adj, key=lambda i: (-depth(extensions(m ^ (1<<i))), i))
        action[m] = ('positive',[priority.index(a) for a in adj])
        for rank,i in enumerate(priority):
            credit(m ^ (1<<i),g+rank-d)

    while todo:
        _, m = heapq.heappop(todo)
        z = extensions(m)
        r = depth(z)
        assert r > 0
        for i,h in enumerate(halves):
            y,n = z&h,z&~h
            if y and n and can_sort(y,r-1) and can_sort(n,r-1):
                rho = orders[(n&-n).bit_length()-1]
                break
        else:
            raise ValueError('no splitting comparison')
        assert not (m>>i&1)
        action[m] = ('zero',pairs[i],rho)
        yes = m | (1<<i)
        no = reorient(yes,rho)
        assert yes.bit_count() == no.bit_count() == m.bit_count()+1
        credit(yes,label[m]+1)
        credit(no,label[m]+1)

    assert set(label) == set(action)
    out = []
    for m,g in sorted(label.items()):
        mode = action[m]
        assert g <= target if mode[0]=='positive' else g < target
        wide = sum(1<<(a*k+b) for i,(a,b) in enumerate(pairs) if m>>i&1)
        out.append((wide,g,mode))
    return k,target,out


def lean(k,target,rs):
    def perm(p):
        v = lambda a: '!['+','.join(str(n) for n in a)+']'
        inv = [p.index(i) for i in range(len(p))]
        return f'permOf {v(p)} {v(inv)} (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)'
    x = ['import MM33LC.MaskCert','',f'namespace MM33LC.MaskCert.Data{k}',
         '', '-- Generated from T3; all rows are checked by Lean.',
         f'def rows : Rows {k-1} := [']
    for wide,g,mode in rs:
        if mode[0]=='positive':
            a = f'.positive ({perm(mode[1])})'
        else:
            i,j = mode[1]
            a = f'.zero ⟨({i},{j}), by decide⟩ ({perm(mode[2])})'
        x.append(f'  (maskOf {k-1} {wide}, ⟨({g}), {a}⟩),')
    x[-1] = x[-1].removesuffix(',')
    x += [']','','end MM33LC.MaskCert.Data'+str(k),'']
    return '\n'.join(x)


def packed(rs, k, target):
    def field(n, width):
        assert 0 <= n < 64**width
        return bytes(48 + (n >> (6*i) & 63) for i in range(width))
    def perm(p):
        pack = lambda a: sum(n << (3*i) for i,n in enumerate(a))
        return field(pack(p),4) + field(pack([p.index(i) for i in range(len(p))]),4)
    for key,g,mode in rs:
        # The counting reserve S-choose(k,2)+popcount(mask) by itself obeys every
        # local edge inequality. Taking the maximum preserves the inequalities.
        g = max(g, target-k*(k-1)//2+key.bit_count())
        yield field(key,11) + field(g+32,1) + (
            field(0,1) + perm(mode[1]) if mode[0]=='positive' else
            field(1 + mode[1][0]*len(mode[2]) + mode[1][1],1) + perm(mode[2]))


if __name__ == '__main__':
    k,target,rs=rows(argv[1])
    dst=Path(argv[2])
    if dst.suffix=='.packed':
        with dst.open('wb') as f:
            for row in packed(rs,k,target):
                f.write(row)
    else:
        dst.write_text(lean(k,target,rs))
    print(f'K={k}, target={target}, {len(rs)} total rows')
