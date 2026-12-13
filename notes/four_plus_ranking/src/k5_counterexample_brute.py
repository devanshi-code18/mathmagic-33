# Reduction-free check (history of results, leaf weight = max over orders of 2^#consistent): K=5 state after
# B>A, C>B, D>B, E>B, E>C with 5 games left. Prints the value of every first game at p = 2/3.
# brute check of the K=5 counterexample: state after 5 games (B>A, C>B, D>B, E>B, E>C), 5 games left, p=2/3.
# value of a strategy = sum over leaves of max over the 120 orders of 2^(#games consistent with the order) (common factor 1/(120*3^10)).
import itertools
from functools import lru_cache
K=5; perms=list(itertools.permutations(range(K))); pairs=list(itertools.combinations(range(K),2))
pos=[{x:i for i,x in enumerate(p)} for p in perms]
hist0=((1,0),(2,1),(3,1),(4,1),(4,2))  # (winner, loser)
@lru_cache(maxsize=None)
def V(hist, r):
    if r==0:
        return max(2**sum(1 for (w,l) in hist if ps[w]<ps[l]) for ps in pos)
    best=0
    for (i,j) in pairs:
        v=V(tuple(sorted(hist+((i,j),))),r-1)+V(tuple(sorted(hist+((j,i),))),r-1)
        best=max(best,v)
    return best
h=tuple(sorted(hist0))
for (i,j) in pairs:
    v=V(tuple(sorted(h+((i,j),))),4)+V(tuple(sorted(h+((j,i),))),4)
    print('ABCDE'[i]+'ABCDE'[j], v)
