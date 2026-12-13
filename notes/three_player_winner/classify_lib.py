from w3 import PAIRS, ORDERS, S
def mm_games(d):
    # R min-margin games
    Ss = {s: S(d,s) for s in ORDERS}
    Sstar = max(Ss.values())
    Dd = {s:(Sstar-Ss[s])//2 for s in ORDERS}
    Zs = [s for s in ORDERS if Dd[s]==0]
    marg = []
    for (i,j) in PAIRS:
        above = lambda s: s.index(i) < s.index(j)
        if any(above(z) for z in Zs) and any(not above(z) for z in Zs): marg.append(0); continue
        side = above(Zs[0])
        marg.append(min(Dd[s] for s in ORDERS if above(s) != side))
    m = min(marg)
    return frozenset(e for e in range(3) if marg[e]==m)
