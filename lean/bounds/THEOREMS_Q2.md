# Agent Q2: g(K) structure, new values, asymptotics (Math Magic #33, phase 3)

Builds on LB (`MM33LB`, `LBCore`) and P3 (`MM33P3`, `P3Core`) in this project; same toolchain
(Lean v4.36.0, Mathlib v4.36.0 fc4f59e). No `sorry`, no new axioms. "kernel" = axioms
`[propext, Classical.choice, Quot.sound]`; "native_decide" = compiled evaluation of a verified
checker (`<thm>._native.native_decide.ax_1_1`), soundness proved in the kernel.

## Q2.1 Pairing first (kernel)

| Lean name | file | check |
|---|---|---|
| `NoisyTournament.Q2.canReach_lift` | Q2/Pendant.lean | kernel |
| `NoisyTournament.Q2.gNR_pairs_ge` | Q2/Pendant.lean | kernel |

* `canReach_lift` (strategy lifting): let `π : Fin k → Fin K` pick `k` of the `K` players and
  `E0` be a set of orders of all `K` players. For a set `S` of orders of the `k` picked players let
  `liftSet E0 π S` be the orders in `E0` whose restriction to the picked players (compared by
  position) is one of the orders in `S`. If a depth-`k₁` non-redundant strategy exists from `S`
  (`canReach S k₁`) and from every lifted single order `liftSet E0 π {τ}`, `τ ∈ S`, a depth-`k₂`
  strategy exists, then a depth-`k₁ + k₂` strategy exists from `liftSet E0 π S`.
* `gNR_pairs_ge`: for all `k, m`, `k + g(k) + f(Y_k + A_m) ≤ g(2k + m)`, where `Y_k + A_m`
  (`Ypend k m` on `Fin (k + k + m)`) is: winners `y 0 < y 1 < … < y (k−1)` (a chain), each loser
  `x i` below its own winner `y i` and related to nothing else, and `m` extra free players.
  Strategy: play the `k` disjoint pairs (each game is swapped by an automorphism, L3: free), sort the
  `k` winners optimally (`g(k)` games on every branch; losers never create a relation between
  winners, so every game is non-redundant), finish optimally on `Y_k + A_m` (every leaf of the
  winner sort is a relabelling of it).

Loss form (hand proof, PROVED): `e(Y_k) = (2k−1)!!` (remove the top winner, then insert the free
loser into `2k−1` places), `log2 (2k)! = k + log2 k! + log2 (2k−1)!!`, and
`Y_{k+1} = (Y_k + A_1) ⊕ {top}`, so with `δ(K) = log2 K! − g(K)` and `λ(P) = log2 e(P) − f(P)`:
`δ(2k) ≤ δ(k) + λ(Y_k)` and `δ(2k+1) ≤ δ(k) + λ(Y_{k+1})`.
Consequence: if `λ(Y_k) ≤ C` for all `k` then `δ(K) ≤ C log2 K + O(1)`.

## Q2.1b Counting and the loss recursion (kernel)

| Lean name | file | check |
|---|---|---|
| `NoisyTournament.Q2.card_Ext_Ypend` | Q2/PendantCount.lean | kernel |
| `NoisyTournament.Q2.card_Ext_Ypend_zero` | Q2/PendantCount.lean | kernel |
| `NoisyTournament.Q2.delta_pairs_le` | Q2/PendantCount.lean | kernel |
| `NoisyTournament.Q2.delta_le_log_of_loss_le` | Q2/PendantCount.lean | kernel |

* `card_Ext_Ypend`: for all `k, m`, `2^k · k! · e(Y_k + A_m) = (2k + m)!` (`e` = number of linear
  extensions, `(Ext (Ypend k m)).card`). Proof: the `k` free pairs halve `e` each
  (`card_Ext_pend_univ`), and the winners' relative order splits the remaining extensions into `k!`
  relabelled copies of `Y_k + A_m` (`card_Ext_pend_univ_eq`, via `Tuple.sort`).
* `card_Ext_Ypend_zero`: `e(Y_k) = (2k − 1)!!` (`Nat.doubleFactorial (2 * k - 1)`).
* `delta_pairs_le`: for all `k, m`,
  `log₂ (2k+m)! − g(2k+m) ≤ (log₂ k! − g(k)) + λ(Y_k + A_m)` with `λ = loss` (P3:
  `loss r = log₂ e(r) − f(r)`, `Real.logb 2`). For `m = 0` this is `δ(2k) ≤ δ(k) + λ(Y_k)`; for
  `m = 1`, `Y_k + A_1` has the same `e` and `f` as `Y_{k+1}` (`Y_{k+1} = (Y_k + A_1) ⊕ {top}`, hand
  proof, refereed), so `δ(2k+1) ≤ δ(k) + λ(Y_{k+1})`.
* `delta_le_log_of_loss_le`: if `λ(Y_k) ≤ C` and `λ(Y_k + A_1) ≤ C` for all `k`, then
  `log₂ K! − g(K) ≤ C · ⌊log₂ K⌋` for all `K ≥ 1` (so bounded insertion loss gives logarithmic `δ`).

## Q2.1c Band posets: a near-sorted family with linear loss (kernel)

| Lean name | file | check |
|---|---|---|
| `NoisyTournament.Q2.card_Ext_band` | Q2/Band.lean | kernel |
| `NoisyTournament.Q2.fR_band` | Q2/Band.lean | kernel |
| `NoisyTournament.Q2.loss_band`, `loss_band_ge`, `loss_band_unbounded` | Q2/Band.lean | kernel |
| `NoisyTournament.Q2.fR_split`, `card_Ext_split_at`, `Ext_eq_of_implied` | Q2/Band.lean | kernel |

* `band n` on `Fin n`: `i ≺ j` iff `i + 2 ≤ j` (only consecutive elements incomparable, `B(n,2)`).
* `card_Ext_band`: `e(B(n,2)) = F_{n+1}` (`Nat.fib (n + 1)`).
* `fR_band`: `f(B(n,2)) = n / 2` (natural division, `⌊n/2⌋`).
* `loss_band`: `λ(B(n,2)) = log₂ F_{n+1} − ⌊n/2⌋`; `loss_band_ge`:
  `λ(B(n+1,2)) ≥ n (log₂ 3 − 1) − (n+1)/2` (from `3^n ≤ 2^n F_{n+2}`), and `log₂ 3 > 3/2`;
  `loss_band_unbounded`: for every real `C` some `n` has `λ(B(n,2)) > C`.
* Tools: `fR_split` (Theorem A at a value threshold `s` of `Fin n`: if everything below `s` is below
  everything from `s` on, `f(r) = f(lower part) + f(upper part)`), `card_Ext_split_at` (same for `e`),
  `Ext_eq_of_implied` (relations implied by two-step chains do not change the extensions).

## Q2.2 Split positive certificates (kernel soundness)

| Lean name | file | check |
|---|---|---|
| `NoisyTournament.LB.GCert.le_gNR_of_psplit` | Q2/PSplit.lean (core Q2Core/PSplit.lean) | kernel |

`le_gNR_of_psplit`: for any lookup `look : ℕ → ℕ × Array ℕ` (claim and poset of entry `i`), if
`pHeadOK K T look N` (entry 0 claims `T` on the empty poset, `N > 0`), the `(offset, length)` pairs
tile `0 … N − 1` (`pChainOK ps 0 N`), and every pair is accepted by `pPartOK K look N s off len` for
some part text `s` (each of its lines parses to an entry with claim and poset `look (off + k)`
passing LB's per-entry positive check with `look` in place of the array), then `T ≤ g(K)`. Proof:
build LB's certificate array from the parts and apply LB's `checkPos_sound`. Rows are stored in three
bytes (K ≤ 24). Speed: ~0.12 ms per entry at K = 16 (24 parts of 57K entries, 7 s each).

Regression: `g16h_ge : 43 ≤ g(16)` (Q2/Data/g16h/Main.lean, native_decide, 24 parts, 1,373,610
entries) from a tournament-opening certificate (below).

## Q2.3 Tournament opening certificates

Certificates start with the knockout tournament: repeatedly join two trees of equal rank (root of
one below root of the other); the tree swap is an automorphism, so each join is a free game and
both children are the same poset up to relabelling. After `n − s₂(n)` free games the poset is the
binomial heap `H_n` (`s₂` = binary digit sum) and `e(H_n) = n!/2^{n−s₂(n)}`, so
`g(n) ≥ n − s₂(n) + f(H_n)` and `δ(n) ≤ λ(H_n)`. `tools`: `ppos.cpp` (parallel positive search from
any poset, dumps the strategy DAG), `mkopen.py` (prepends the opening path, so the certificate is
rooted at the antichain in LB's format), `mkpsplit.py` (info table + parts + Lean files).
