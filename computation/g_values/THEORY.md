# T4 theory notes: g(K)

Notation. P poset on [n], a||b incomparable, P+a<b = transitive closure of P with a<b added, e(P) = #linear
extensions, A_K antichain, C_m chain, P ⊕ Q ordinal sum (all of P below all of Q), P + Q disjoint union.
f(P) = 0 if P is total, else f(P) = 1 + max_{a||b} min(f(P+a<b), f(P+b<a)). g(K) = f(A_K).
Loss λ(P) = log2 e(P) - f(P); δ(K) = λ(A_K) = log2 K! - g(K).

## Lemmas (PROVED)
L1 (counting). f(P) <= floor(log2 e(P)), and f(P) <= 1 + max_{a||b} floor(log2 min(e(P+a<b), e(P+b<a))).
  Proof: e(P) = e(P+a<b) + e(P+b<a); induction (f(total) = 0 = log2 1).
L2 (monotone). If Q is P with relations added (same ground set), f(Q) <= f(P).
  Proof: run an optimal strategy for Q on P. Every pair it asks is incomparable in Q, hence in P; every
  answer sequence consistent with Q is consistent with P; P + answers ⊆ Q + answers, so P is total no earlier
  than Q. Continue arbitrarily (non-redundantly) once Q's game ends. Every path is at least as long.
L3 (symmetric comparison). If an automorphism of P swaps a||b, then f(P) >= 1 + f(P+a<b).
  Proof: the two children are isomorphic.
L4 (insertion). For x incomparable to all of P (|P| = n): f(P + {x}) >= f(P) + floor(log2(n+1)).
  Proof: sort P with an optimal strategy (x untouched, so non-redundancy is inherited), then binary-insert x
  into the chain; bisection only compares x with chain elements inside its current interval (incomparable to
  x) and takes >= floor(log2(n+1)) steps on every path.
  Hence g(K+1) >= g(K) + floor(log2(K+1)).
L5 (merge). f(P + Q) >= f(P) + f(Q) + M(|P|,|Q|), M(a,b) = f(C_a + C_b). Hence g(a+b) >= g(a)+g(b)+M(a,b).
Theorem A (ordinal sums are additive). f(P ⊕ Q) = f(P) + f(Q). Since e(P ⊕ Q) = e(P) e(Q), also
  λ(P ⊕ Q) = λ(P) + λ(Q).
  Proof. Every incomparable pair of P ⊕ Q lies inside P or inside Q, and answers inside one part imply nothing
  inside the other (a chain x < q < y with x, y in P, q in Q is impossible). (>=) Sort P optimally, then Q.
  (<=) The length game on P is finite with perfect information, so the minimizer has a strategy σ_P, depending
  only on the current state of P, under which every play ends within f(P) moves. Same for Q. Against any
  sorter, answer moves in P by σ_P and moves in Q by σ_Q. The moves inside P form a play consistent with σ_P,
  so there are at most f(P) of them; likewise at most f(Q) inside Q. QED
  Consequence: f is computed on series-indecomposable posets; gsearch3.cpp uses this and reproduces
  g(2..13) with a different state space (agreement check).
P7 (loss is unbounded for general posets). Λ = {a<b, c}: e = 3, f = 1, λ = log2 3 - 1. By Theorem A,
  f(Λ^{⊕r}) = r and λ(Λ^{⊕r}) = r(log2 3 - 1) -> ∞. Any small piece with λ > 0 (e = 3, 5, 6, 7, ...) left as
  an ordinal summand near the end of a sort adds its loss; the sorter must avoid such decompositions.

## Consequences
- 2^g(K) <= K! (L1), strict for K >= 3. Binary insertion (L4 iterated): g(K) >= Σ_{i<=K} floor(log2 i), so
  0 <= δ(K) <= Σ_{i<=K} frac(log2 i) = (2 - 1/ln 2) K + O(log K) = 0.557 K + O(log K).
- With exact values (below) and L4: g(18) >= 51, g(19) >= 55, g(20) >= 59, and
  g(K) >= 47 + Σ_{i=18}^{K} floor(log2 i) for K >= 17.

## Exact values (CHECKED: search + certificate checkers)
K      2  3  4  5  6  7  8  9 10 11 12 13 14 15 16 17
g(K)   1  2  4  6  9 11 14 18 21 24 28 31 35 39 43 47
floor  1  2  4  6  9 12 15 18 21 25 28 32 36 40 44 48
δ(K) = log2 K! - g(K): 0, .585, .585, .907, .492, 1.299, 1.299, .469, .791, 1.251, .836, 1.536, 1.344, 1.253, 1.251, 1.340 (K = 17: computed, not certified).
g(K) = floor(log2 K!) - [K in {7,8,11,13,14,15,16,17}] for 2 <= K <= 17.

Refutations. g(13) = 31 < 32 = floor(log2(3·13!/4)): the 3K!/4 hypothesis fails. No constant c gives
g(K) = floor(log2(K!/c)) for all K >= 3: K = 9 needs c <= 9!/2^18 = 1.3843, K = 13 needs c > 13!/2^32 = 1.4498.
Writing g(K) = floor(log2(K!/c_K)), the admissible c_K form the interval (K!/2^{g+1}, K!/2^g]:
c_9 <= 1.384 < 1.450 < c_13, so c_K is not constant.

## Related families (CHECKED by the same solver, HYPOTHESIS where stated)
- Insertion I(m,j) = C_m + A_j: for all m+j <= 17, j <= 6 computed, f ∈ {floor(log2 e), floor(log2 e) - 1},
  loss <= 1.56.
- Merging M(m,m) = f(C_m + C_m), m = 1..11: 1, 2, 4, 5, 7, 9, 10, 12, 14, 16, 17.
  2m - f = 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5: equals k+1 for T_k < m <= T_{k+1} (T_k = k(k+1)/2) on this range.
  HYPOTHESIS: M(m,m) = 2m - Θ(sqrt m) while log2 C(2m,m) = 2m - Θ(log m), so merging loses Θ(sqrt m):
  merge-based strategies cannot have bounded loss; losses > 2 already at M(9,11), M(10,11), M(11,11), M(8,14).
