# Q2 notes: structure of optimal strategies for g(K) and the loss δ(K) = log2 K! − g(K)

Notation as in computation/g_values/THEORY.md: f(P) (max-min non-redundant depth), e(P) (linear
extensions), λ(P) = log2 e(P) − f(P), δ(K) = λ(A_K), A_K antichain, C_m chain, ⊕ ordinal sum,
+ disjoint union. Labels: LEAN, PROVED (hand proof, sent to referee), CHECKED (two computations),
COMPUTED (one exact computation), HYPOTHESIS.

## 1. Two free openings

**Tournament (PROVED; certificates LEAN).** Joining two trees of equal rank (root of one below the
root of the other) is a game between a pair swapped by an automorphism (swap the trees), so by L3
it is free and halves e exactly. Running the knockout tournament to the end costs n − s2(n) free
games (s2 = binary digit sum) and leaves the binomial heap H_n (one binomial tree per binary digit
of n), e(H_n) = n!/2^{n−s2(n)}. Hence g(n) ≥ n − s2(n) + f(H_n) and δ(n) ≤ λ(H_n). Stopping after r
rounds gives the forest T_r(n) and g(n) ≥ (#joins) + f(T_r(n)).

**Pairing first (LEAN: Q2.gNR_pairs_ge).** k + g(k) + f(Y_k + A_m) ≤ g(2k + m), Y_k = winners
y_1 < … < y_k, loser x_i below y_i only. e(Y_k) = (2k−1)!! (PROVED: y_k is the unique maximum;
removing it leaves Y_{k−1} plus a free element, which has 2k−1 places), and
Y_{k+1} = (Y_k + A_1) ⊕ {y_{k+1}}, so (Theorem A)
  δ(2k) ≤ δ(k) + λ(Y_k),   δ(2k+1) ≤ δ(k) + λ(Y_{k+1}).
Corollary: if λ(Y_k) ≤ C for all k, then δ(K) ≤ C·log2 K + O(1).
Plain insertion of the losers in increasing order gives only λ(Y_k) ≤ Σ_{i≤k} frac(log2(2i−1))
≈ 0.557k, which reproduces the known linear bound.

## 2. Data (exact solver gbig, COMPUTED)

Opening optimality, value of (#free games) + f(remaining poset) vs g(n):

| n | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|
| g(n) | 18 | 21 | 24 | 28 | 31 | 35 | 39 | 43 |
| pairs first (r=1) | 18 | 21 | 24 | 28 | 31 | 35 | | |
| 2 rounds (r=2) | 18 | 21 | 24 | 28 | 31 | 35 | | |
| full tournament: n−s2(n)+f(H_n) | 18 | 21 | 24 | **27** | 31 | 35 | 39 | 43 |

λ(H_n) = δ(n) for all 3 ≤ n ≤ 16 except n = 12 (λ(H_12) = 1.836 = δ(12) + 1).

λ(Y_k), k = 2..9: 0.585, 0.907, 0.714, 0.884, 1.344, 1.044, 0.951, 1.038 (f(Y_k) = 1, 3, 6, 9, 12,
16, 20, 24). k = 10: f(Y_10) = 28, λ(Y_10) = log2(19!!) − 28 = 1.286 (f ≥ 28 by two independent
searches: parallel lazy-SMP 6.9e9 nodes, and single-threaded with series decomposition 4.1e7 nodes;
f < 29 by one exact search, 8.5e4 nodes).
Pattern so far: f(Y_k) = floor(log2 e(Y_k)) when frac(log2 e(Y_k)) ≥ 0.585 and floor − 1 when
frac ≤ 0.344 (k ≤ 10), i.e. f(Y_k) = floor(log2 e(Y_k) − c) with one constant c ∈ (0.344, 0.585]
fits every k ≤ 10 (HYPOTHESIS for all k; it would give sup λ(Y_k) < 1.585). Sorting the winners completely before inserting is not optimal (14: 7 + 11 + 16 = 34
< 35), but the loss of the insertion stage shows no growth.

Inserting j free elements into a chain, λ(C_L + A_j): j = 2, L ≤ 17: max 1.285 (L = 11);
f = floor(log2 e) except L = 10, 11. j = 3, L ≤ 16: max 1.415 (L = 12).

## 3. A family with linear loss (PROVED)

Band poset B(n,2) on 0 < 1 < … < n−1 where only consecutive elements are incomparable:
e = F_{n+1} (Fibonacci) and f(B(n,2)) = floor(n/2), so λ(B(n,2)) = log2 F_{n+1} − floor(n/2)
≈ 0.19424 n. Count: the last position of a linear extension holds n−1 (and the rest is any extension of
B(n−1)) or n−2 (then n−1 is second to last, since every element other than n−2 is below n−1, and
the rest is any extension of B(n−2)), so e(B(n)) = e(B(n−1)) + e(B(n−2)), e(B(0)) = e(B(1)) = 1. Value: every game is i vs i+1; the answer
i < i+1 leaves B(i+1) ⊕ B(n−i−1), the answer i+1 < i leaves B(i) ⊕ C_2 ⊕ B(n−i−2) (i−1 < i+1 and
i < i+2 are already known); by Theorem A
f(B(n)) = 1 + max_i min(f(B(i+1)) + f(B(n−i−1)), f(B(i)) + f(B(n−i−2))). Every i gives at most
floor(n/2) (the second branch has floor(a/2) + floor(b/2) ≤ floor((n−2)/2) with a + b = n − 2),
and even i attains floor(n/2); induction from f(B(0)) = f(B(1)) = 0. Computed values agree for
n ≤ 18 (referee: n ≤ 14 with its own solver, SOUND, notes/referee_reports/Q2-band-posets.md).
B(n,3) also grows linearly (λ = 0.83, 1.07, …, 2.34 for n = 6, 8, …, 18).
Moral: an "almost sorted" state whose uncertainty is spread along the order as many weakly
interacting local swaps loses linearly; by Theorem A every ordinal summand pays its own loss, so a
strategy with bounded loss must keep its uncertainty from splitting into many lossy series pieces.

Pendant posets (a chain plus pairwise incomparable elements, each below one chain element or free;
Y_k and C_L + A_j are special cases), all of them with n ≤ 13 (7.7K posets, gbig, COMPUTED):
max λ by n = 6..13: 0.907, 1.299, 1.299, 1.299, 1.469, 1.666, 1.688, 1.755. The worst cases have
several elements under the same bound, i.e. contain an antichain to be sorted.

## 4. Status of (a), (b)

(a) Boundedness of δ: open. Proven: 0 ≤ δ(K) ≤ Σ frac(log2 i) ≈ 0.557K (P3, LEAN), the
reduction δ(2k+m) ≤ δ(k) + λ(Y_k + A_m) (LEAN: Q2.delta_pairs_le) and its consequence
"λ(Y_k), λ(Y_k + A_1) ≤ C for all k ⇒ δ(K) ≤ C·floor(log2 K)" (LEAN: Q2.delta_le_log_of_loss_le). HYPOTHESIS: δ(K) < 2 for all K,
i.e. g(K) ∈ {floor(log2 K!) − 1, floor(log2 K!)}; true for K ≤ 17 (g(17) computed twice).
(b) Asymptotics: g(K) = log2 K! − O(K) only, i.e. g(K) = K log2 K − Θ(K) with the linear
coefficient in [log2 e, 2] (from Σ floor(log2 i)); any improvement of the 0.557 constant needs a
better insertion stage, and log-size loss would follow from bounded λ(Y_k).
