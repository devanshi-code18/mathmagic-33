# T4: g(K) (non-redundant max-min sorting depth)

g(K) = max over strategies that only compare incomparable pairs of the minimum number of comparisons
until the order is total. f(P) for a poset P: f(P) >= t iff t = 0 or some incomparable a,b has
f(P+a<b) >= t-1 and f(P+b<a) >= t-1. g(K) = f(antichain_K). f(P) <= floor(log2 e(P)), e = #linear extensions.

## Results
| K | floor(log2 K!) | g(K) | K!/2^floor(log2 K!) | status |
|---|---|---|---|---|
| 2..11 | | 1,2,4,6,9,11,14,18,21,24 | | CHECKED (reproduces known values; certificates verified) |
| 12 | 28 | 28 | 1.784 (achieved) | CHECKED: strategy certificate (13689 entries) verified by verify.py and vcheck; upper bound = counting |
| 13 | 32 | 31 | 1.450 (not achieved) | CHECKED: f >= 31 certificate (46689 entries), f < 32 refutation (5166132 entries), both verified by vcheck |
| 14 | 36 | 35 | 1.269 (not achieved) | CHECKED: f >= 35 (101069 entries), f < 36 (2184374 entries), vcheck |
| 15 | 40 | 39 | 1.189 (not achieved) | CHECKED: f >= 39 (1212996 entries), f < 40 (726759 entries), vcheck |
| 16 | 44 | 43 | 1.189 (not achieved) | f >= 43 PROVED from g(15) >= 39 by L4; f < 44: certificates/g16.neg (10934351 entries, sha256 1369ac77c43dc196...), vcheck OK (3058 s) |
| 17 | 48 | 47 | 1.264 (not achieved) | f >= 47 by L4; f < 48 by gpar3 (128-160 threads, 1.36e9 entries, 64-bit fingerprints), repeated with a second seed; no certificate |

Hypothesis g(K) = floor(log2(3K!/4)) is FALSE at K = 13 (predicts 32). More generally no constant c gives
g(K) = floor(log2(K!/c)) for all K >= 3: K = 9 needs c <= 9!/2^18 = 1.384, K = 13 needs c > 13!/2^32 = 1.450.

## Programs
- gsearch.cpp: exact AND-OR search over posets. Memo keyed by canonical form (comparability components,
  equitable refinement, individualization with twin and automorphism pruning; labels form a linear extension,
  key = upper-triangular relation bits). Pruning: e(P) >= 2^t, and one-step bound
  f(P) <= 1 + floor(log2 max_pairs min(e(P+a<b), e(P+b<a))). Pair counts via forward/backward downset DP.
  Candidate pairs reduced by twin classes (elements with equal up- and down-sets).
  `./gsearch K tbits [t|-1] [certprefix]` writes certprefix.pos (f >= g) and certprefix.neg (f < g+1).
- verify.py: certificate checker, no search, no canonical forms: transitive closure (Warshall), explicit
  relabel equality, linear extensions by memoized removal of minimal elements. vcheck.c: line-by-line port
  for large certificates. Both reject mutated certificates (tests in commit log).
- Certificate semantics are in the verify.py docstring. A positive certificate is a strategy DAG over posets;
  a negative one gives, for every incomparable pair at every node, either a count refutation
  (min(e1,e2) < 2^(t-1)) or a child entry with a weaker claim.

## Reproduce
zig c++ -O2 -std=c++17 -o gsearch gsearch.cpp; zig cc -O2 -o vcheck vcheck.c
./gsearch 13 26 -1 certs/g13   # 3 min, 3 GB; certs/g13.pos sha256 5ac1fb58..., certs/g13.neg sha256 2841fff7...
./vcheck certs/g13.pos; ./vcheck certs/g13.neg   # 5 min
K=16: certs/g16.neg sha256 1369ac77c43dc1964d6db74cf0ce1abb99095a73fbf21217a32851518190b4b1 (regenerate: ./gsearch 16 25 44 certs/g16, 15 min, 3.7 GB).
K=14: certs/g14.pos 695fa430..., certs/g14.neg 8daeada2...; K=15: certs/g15.pos 83c1dfda..., certs/g15.neg e9ad26e3...
gbig (gsearch_big.cpp): same search for n <= 22 (32-bit masks, 128-bit counts, memo keyed by a 128-bit hash of the
256-bit canonical key; soundness of its claims rests on certificates). `gbig -P n tbits merge a b | ins m j | rel ...`
