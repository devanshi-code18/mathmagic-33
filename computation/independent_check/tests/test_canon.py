"""Canonical form is a relabelling invariant (and transpose invariant for R); random tests."""
import random, sys
sys.path.insert(0, '.')
from core import Game
random.seed(1)
for K in (3, 4, 5, 6, 7):
    for obj in ('R', 'W'):
        g = Game(K, obj)
        for trial in range(300):
            n = random.randint(0, 14)
            c = [0] * (K * K)
            for _ in range(n):
                i, j = random.sample(range(K), 2)
                c[i * K + j] += 1
            p = list(range(K)); random.shuffle(p)
            c2 = [0] * (K * K)
            for i in range(K):
                for j in range(K):
                    c2[p[i] * K + p[j]] = c[i * K + j]
            if obj == 'R' and random.random() < 0.5:
                c2 = [c2[j * K + i] for i in range(K) for j in range(K)]
            k1, k2 = g.canon(c), g.canon(c2)
            assert k1 == k2, (K, obj, c, c2)
            # key decodes to a relabelling of c (same multiset of entries)
            assert sorted(k1) == sorted(c), (K, c)
print("canon invariance OK")
