#!/usr/bin/env python3
"""Prepend the tournament (binomial-heap) opening to a heap-rooted positive certificate.
usage: mkopen.py n heap.pos heap.rootperm out.pos
Opening: repeatedly join two trees of equal rank (root a below root b); each join is a
symmetric comparison (the tree swap is an automorphism), so both children equal the next poset."""
import sys, collections
n = int(sys.argv[1]); src = sys.argv[2]; rp = open(sys.argv[3]).read().split()[0]; out = sys.argv[4]
DIG = "0123456789abcdefghijklmnopqrstuv"
rootperm = [DIG.index(c) for c in rp]
# rebuild the same join sequence as fam.py heap(n)
forest = [(i, 0) for i in range(n)]
lists = {i: [i] for i in range(n)}
joins = []
while True:
    byrank = collections.defaultdict(list)
    for r, k in forest: byrank[k].append(r)
    new = []; merged = False
    for k, rs in sorted(byrank.items()):
        while len(rs) >= 2:
            a = rs.pop(); b = rs.pop()
            joins.append((a, b, list(lists[a]), list(lists[b])))
            lists[b] = lists[b] + lists[a]; del lists[a]
            new.append((b, k + 1)); merged = True
        for r in rs: new.append((r, k))
    forest = new
    if not merged: break
m = len(joins)
up = [0] * n
def addrel(up, a, b):
    up = list(up)
    D = [i for i in range(n) if (up[i] >> a) & 1] + [a]
    U = up[b] | (1 << b)
    for i in D: up[i] |= U
    return up
def posstr(up): return ",".join("%x" % x for x in up)
def permstr(p): return "".join(DIG[x] for x in p)
lines = []
with open(src) as f:
    hdr = f.readline().split()
    T = int(hdr[5]); assert int(hdr[1]) == n
    body = f.readlines()
ident = list(range(n))
cur = up
for i, (a, b, La, Lb) in enumerate(joins):
    assert len(La) == len(Lb)
    sigma = list(range(n))
    for x, y in zip(La, Lb): sigma[x] = y; sigma[y] = x
    child = addrel(cur, a, b)
    if i < m - 1:
        p1, p2 = ident, sigma
    else:
        p1 = rootperm; p2 = [rootperm[sigma[x]] for x in range(n)]
    lines.append("P %d %d %s %d %d %d %s %d %s\n" % (i, T + m - i, posstr(cur), a, b, i + 1, permstr(p1), i + 1, permstr(p2)))
    cur = child
with open(out, "w") as g:
    g.write("K %d ROOT 0 T %d\n" % (n, T + m))
    g.writelines(lines)
    for l in body:
        w = l.split()
        w[1] = str(int(w[1]) + m)
        if w[6] != "-1": w[6] = str(int(w[6]) + m)
        if w[8] != "-1": w[8] = str(int(w[8]) + m)
        g.write(" ".join(w) + "\n")
print("opening steps", m, "root claim", T + m, "entries", m + len(body))
