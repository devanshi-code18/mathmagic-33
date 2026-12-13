#!/usr/bin/env python3
"""Referee's own verifier for T3's hard-first liar certificates (abstract sign-mask graph).
Implements the policy from LIAR_PROOF.md text only (not T3 code):
  zero phase: query the lexicographically first position pair that splits the extension set and attains H;
              confirming answer keeps pi; contrary answer -> lexicographically first linear extension (old names), reindex.
  positive block: tie priority by larger H(P minus e), then earliest consecutive pair; rank j (0 = highest).
Transition weight j - d + c; initial entry B = |P|. Computes least labels G by longest-path relaxation,
compares reachable masks and labels with T3's certificate and checks T3's labels satisfy all inequalities."""
import sys, json, itertools
from math import comb
from functools import lru_cache

K = int(sys.argv[1]); cert = sys.argv[2] if len(sys.argv) > 2 else None
d = K - 1
PAIRS = [(i, j) for i in range(K) for j in range(i + 1, K)]
PIDX = {pr: t for t, pr in enumerate(PAIRS)}
PERMS = list(itertools.permutations(range(K)))  # lexicographic order
POS = [{v: k for k, v in enumerate(pm)} for pm in PERMS]
ALL = (1 << len(PERMS)) - 1
# A[(u,v)] = bitmask of perms with u before v
A = {}
for u in range(K):
    for v in range(K):
        if u != v:
            m = 0
            for t, ps in enumerate(POS):
                if ps[u] < ps[v]:
                    m |= 1 << t
            A[(u, v)] = m

def ext(signs):
    """signs: iterable of (top, bottom)"""
    m = ALL
    for s in signs:
        m &= A[s]
    return m

sys.setrecursionlimit(10000)
HM = {}
def H(X):
    if X & (X - 1) == 0:
        return 0
    r = HM.get(X)
    if r is not None:
        return r
    best = 10 ** 9
    for (u, v) in PAIRS:
        a = X & A[(u, v)]
        if a == 0 or a == X:
            continue
        b = X & ~a
        # quick lower bound: 1 + ceil(log2(max part)) not needed; plain recursion with memo
        val = 1 + max(H(a), H(b))
        if val < best:
            best = val
    HM[X] = best
    return best

def first_ext(X):
    t = (X & -X).bit_length() - 1
    return PERMS[t]

def zero_phase(signs):
    """signs: frozenset of (top,bottom) in current coords where pi = identity is an extension.
    returns dict: terminal mask (bitmask over PAIRS in new coords) -> set of c values."""
    out = {}
    def rec(signs, c):
        X = ext(signs)
        if X & (X - 1) == 0:
            # total; pi must be identity in current coords
            assert first_ext(X) == tuple(range(K))
            m = 0
            for (a, b) in signs:
                assert a < b
                m |= 1 << PIDX[(a, b)]
            out.setdefault(m, set()).add(c)
            return
        h = H(X)
        choice = None
        for (u, v) in PAIRS:
            a = X & A[(u, v)]
            if a == 0 or a == X:
                continue
            if 1 + max(H(a), H(X & ~a)) == h:
                choice = (u, v); break
        u, v = choice
        assert (u, v) not in signs and (v, u) not in signs
        # confirming (u above v, consistent with identity pi): keep pi
        rec(signs | {(u, v)}, c + 1)
        # contrary: v above u; move to lexicographically first extension in old names, reindex
        ns = signs | {(v, u)}
        newpi = first_ext(ext(ns))
        rank = {name: k for k, name in enumerate(newpi)}
        rec(frozenset((rank[a], rank[b]) for (a, b) in ns), c + 1)
    rec(frozenset(signs), 0)
    return out

def mask_signs(m):
    return frozenset(PAIRS[t] for t in range(len(PAIRS)) if m >> t & 1)

# initial masks
init = zero_phase(frozenset())
for m, cs in init.items():
    assert cs == {bin(m).count('1')}
nodes = set(init)
trans = {}  # m -> list of (m2, weight)
todo = list(init)
while todo:
    m = todo.pop()
    if m in trans:
        continue
    P = mask_signs(m)
    cons = [(i, i + 1) for i in range(d)]
    assert all(cp in P for cp in cons)
    pri = sorted(range(d), key=lambda i: (-H(ext(P - {cons[i]})), i))
    rank = {i: r for r, i in enumerate(pri)}
    lst = []
    for i in range(d):
        Q = P - {cons[i]}
        res = zero_phase(Q)
        for m2, cs in res.items():
            assert len(cs) == 1
            c = cs.pop()
            assert c == bin(m2).count('1') - len(P) + 1
            lst.append((m2, rank[i] - d + c))
            if m2 not in nodes:
                nodes.add(m2); todo.append(m2)
    trans[m] = lst
ninq = sum(len(v) for v in trans.values()) + len(init)
# longest-path least labels
G = {m: -10 ** 9 for m in nodes}
for m in init:
    G[m] = max(G[m], bin(m).count('1'))
changed = True; it = 0
while changed:
    changed = False; it += 1
    assert it < len(nodes) + 5, 'positive cycle?'
    for m in nodes:
        if G[m] == -10 ** 9:
            continue
        for m2, w in trans[m]:
            if G[m] + w > G[m2]:
                G[m2] = G[m] + w; changed = True
print(f'K={K}: reachable positive-entry masks={len(nodes)}, inequalities={ninq}, least max G={max(G.values())}, '
      f'initial masks={len(init)} (max |P|={max(bin(m).count("1") for m in init)}), H(empty)={H(ALL)}')
if cert:
    C = json.load(open(cert))
    lab = {m: g for m, g in C['labels']}
    print('  T3 cert: K=%s S=%s B_max=%s labels=%d' % (C['K'], C['S'], C['B_max'], len(lab)))
    print('  same reachable set:', set(lab) == nodes, ' |mine-T3|=', len(nodes - set(lab)), ' |T3-mine|=', len(set(lab) - nodes))
    ok = all(lab[m] >= bin(m).count('1') for m in init if m in lab)
    bad = 0
    for m in nodes:
        for m2, w in trans[m]:
            if m in lab and m2 in lab and lab[m2] < lab[m] + w:
                bad += 1
    print('  T3 labels satisfy my inequalities:', ok and bad == 0 and set(lab) >= nodes, ' violations=', bad,
          ' my least labels <= T3 labels:', all(G[m] <= lab.get(m, -1) for m in nodes), ' max T3 label=', max(lab.values()))
