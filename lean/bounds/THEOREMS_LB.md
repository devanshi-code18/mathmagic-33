# Agent LB: paper-facing theorems (Math Magic #33)

Model: LA's shared `NoisyTournaments/Defs.lean` (namespace `NoisyTournament`, artifact 1193356093368443),
copied verbatim. All statements are over an arbitrary ordered field `F` (`[Field F] [LinearOrder F]
[IsStrictOrderedRing F]`, e.g. `ℚ`, `ℝ`), general `p`, strategies of depth exactly `N`
(`Strategy K α N`). Toolchain: Lean v4.36.0, Mathlib v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
No `sorry`, no new axioms. Axiom lines: `lake env lean MM33LB/Axioms.lean`.

| id | Lean name | file | axioms | check |
|---|---|---|---|---|
| k2 | `NoisyTournament.LB.k2_exact` | MM33LB/K2.lean | propext, Classical.choice, Quot.sound | kernel |
| k2 | `NoisyTournament.LB.k2_even_eq_odd` | MM33LB/K2.lean | propext, Classical.choice, Quot.sound | kernel |
| k2 | `NoisyTournament.LB.F2_closed` | MM33LB/K2.lean | propext, Classical.choice, Quot.sound | kernel |
| bound | `NoisyTournament.LB.successR_le` | MM33LB/Bound.lean | propext, Classical.choice, Quot.sound | kernel |
| bound | `NoisyTournament.LB.exists_successR_eq_iff` | MM33LB/Bound.lean | propext, Classical.choice, Quot.sound | kernel |
| bound | `NoisyTournament.LB.isOptimalR_bound_iff` | MM33LB/Bound.lean | propext, Classical.choice, Quot.sound | kernel |
| bound | `NoisyTournament.LB.two_pow_gNR_le` | MM33LB/Bound.lean | propext, Classical.choice, Quot.sound | kernel |
| last | `NoisyTournament.LB.lastGame` | MM33LB/LastGame.lean | propext, Classical.choice, Quot.sound | kernel |
| knockout | `NoisyTournament.LB.knockout_isOptimal` | MM33LB/Knockout.lean | propext, Classical.choice, Quot.sound | kernel |
| knockout | `NoisyTournament.LB.knockout` | MM33LB/Knockout.lean | propext, Classical.choice, Quot.sound | kernel |
| bound (def. of g) | `NoisyTournament.LB.gNR_eq_notes`, `nonredundant_iff` | MM33LB/Closure.lean | propext, Classical.choice, Quot.sound | kernel |
| gvalues | `NoisyTournament.LB.GCert.gValues_2_13` | MM33LB/GCert/GValues.lean | propext, Classical.choice, Quot.sound + 20 native_decide axioms: `gK_pos_check._native.native_decide.ax_1_1` (K=3..13), `gK_neg_check._native.native_decide.ax_1_1` (K=7,8,11), `g13_neg_chunk_r._native.native_decide.ax_1_1` (r=0..5) | native_decide (certificate runs); checker soundness kernel |
| gvalues | `NoisyTournament.LB.GCert.gValues` (K ≤ 12), `g13_eq` | MM33LB/GCert/GValues.lean | as above (subsets) | native_decide |
| gvalues | `NoisyTournament.LB.GCert.checkPos_sound`, `checkNeg_sound`, `checkNegS_sound`, `negChunksMod_sound`, `countA_eq_card` | MM33LB/GCert/Check.lean, Count.lean | propext, Classical.choice, Quot.sound | kernel |

## English statements (exactly as formalized)

**k2.** For every `p` with `1/2 ≤ p ≤ 1` and every `N ≥ 0`, the optimal success probability over all
strategies of depth exactly `N` for `K = 2` players is
`P_2(N) = Σ_{k : N < 2k ≤ 2N} C(N,k) p^k (1-p)^(N-k) + [N even] C(N, N/2) (p(1-p))^(N/2) / 2`,
both for ranking (`IsOptimalR p 2 N (P2 p N)`) and for winner (`IsOptimalW p 2 N (P2 p N)`).
`k2_even_eq_odd`: `P_2(2m) = P_2(2m-1)` for every `m ≥ 1`. `F2_closed`: equivalently
`P_2(N) = (1/2) Σ_{k=0}^{N} C(N,k) max(p^k q^(N-k), q^k p^(N-k))`.

**bound.** Definitions: for a set `E` of orders (those consistent with the results so far),
`canReach E 0 :↔ E ≠ ∅`, `canReach E (n+1) :↔ ∃ i j, canReach {σ ∈ E | σ i < σ j} n ∧ canReach {σ ∈ E | σ j < σ i} n`
(a game is played only if both results stay consistent with some order, i.e. it is non-redundant).
`gNR K := max {n | canReach (all K! orders) n}` (= g(K), the maximum over non-redundant comparison
strategies of the depth at which the order first becomes total; `canReach_one_iff`: a non-redundant game
exists iff at least 2 orders remain consistent).
`successR_le`: for `1/2 ≤ p ≤ 1`, every `K`, `N` and every strategy, `P_R ≤ (2p)^N / K!`.
`exists_successR_eq_iff`: for `1/2 < p ≤ 1`, some strategy of depth `N` attains `(2p)^N / K!` iff `N ≤ gNR K`.
`isOptimalR_bound_iff`: for `1/2 < p ≤ 1`, `IsOptimalR p K N ((2p)^N/K!) ↔ N ≤ gNR K`.
`two_pow_gNR_le`: `2^g(K) ≤ K!`.

**last.** For `1/2 ≤ p ≤ 1`, nonnegative weights `w` on the `K!` orders (an unnormalised posterior),
`π x := Σ_{σ : x best in σ} w σ`, `a ≠ b` with `π a` maximal and `π b` maximal among `x ≠ a`: every
strategy with exactly one game left has weighted winner success `Σ_σ w σ · succ ≤ p π_a + max(q π_a, p π_b)`,
and the game `a` vs `b` (guess `a` if `a` wins; if `b` wins guess `a` when `p π_b ≤ q π_a`, else `b`)
attains it. With `w` the posterior, `π` are the posterior probabilities P(best).

**g as in the notes.** `nonredundant_iff`: for results `R` consistent with some order, a game `{i,j}`
compares two players not ordered by the transitive closure of `R` iff both of its results are consistent
with some order (finite Szpilrajn: `exists_linext`, an acyclic relation on `Fin K` has a linear extension).
`gNR_eq_notes`: a strategy whose first `n` levels never compare two players already ordered by the
transitive closure of the earlier results exists iff `n ≤ gNR K`; so `gNR K` is exactly the notes' g(K)
(max over non-redundant strategies of the shortest root-to-leaf path to a total order).

**knockout.** `knockout`: for any field `F` of characteristic 0, any `p`, `m`, `n` and any winner
strategy `s'` for `m` players of depth exactly `n`, the knockout strategy `koStrat s'` (first round:
player `k` vs player `m+k` for every `k < m`, then `s'` on the `m` winners) for `2m` players of depth
exactly `n + m` has `successW = p · successW s'`. `knockout_isOptimal` (paper form): for any ordered
field, any `p`, `m ≤ N`: if `IsOptimalW p m (N-m) v` and `IsOptimalW p (2m) N v'` then `p·v ≤ v'`,
i.e. `P_W(2m, N) ≥ p · P_W(m, N-m)`.

**gvalues.** `gValues`: `gNR 2 = 1, gNR 3 = 2, gNR 4 = 4, gNR 5 = 6, gNR 6 = 9, gNR 7 = 11, gNR 8 = 14,
gNR 9 = 18, gNR 10 = 21, gNR 11 = 24, gNR 12 = 28` (gNR as defined under **bound**).
Method: T4's certificates (bundle 2366050194239462, files in `certs/`, sha256 in `certs/SOURCE.txt`)
are parsed (untrusted) and checked by `checkPos` / `checkNeg` (computable, in `LBCore/Checker.lean`,
no Mathlib, compiled to native code). Soundness is proved in the kernel:
`checkPos_sound : checkPos K T cert = true → canReach univ T` (so `T ≤ g(K)`) and
`checkNeg_sound : checkNeg K T cert = true → ¬ canReach univ T` (so `g(K) < T`), for every array
`cert`. Ingredients: Warshall closure preserves the consistent-order set (`closureAdd_spec`), explicit
relabellings transport it (`extA_target_eq`), the subset DP counts linear extensions exactly
(`count_eq_card`, via a bijection between orders and valid lists), witness linear orders
(`validOrder_sound`), and `2^n ≤ |E|` for `canReach E n`. Each certificate run is one `native_decide`
(labelled "verified with compiled evaluation"). Upper bounds for K = 2, 3, 4, 5, 6, 9, 10, 12 are
`2^g ≤ K!` (kernel); for K = 7, 8, 11 negative certificates. g(2) ≥ 1 is kernel-checked.
Mutation tests: the checker rejects certificates with a swapped relabelling, a raised claim, a deleted
pair item, or a lowered claim (`tools/CheckMain.lean`, `lake exe checkcert`).

**gvalues, K = 13.** `g13_eq : gNR 13 = 31`. Lower bound: T4's positive certificate (46689 entries,
regenerated with T4's `gsearch 13 26 -1`, sha256 5ac1fb58… as in T4's notes), one native_decide. Upper
bound: T4's refutation certificate of `g(13) ≥ 32` (5,018,032 entries, 1.6 GB, regenerated with the same
command; sha256 e307c0fa…; also accepted by T4's `vcheck`), checked by the streaming form of the verified
negative checker in 6 interleaved chunks (lines with index ≡ r mod 6), one native_decide each (~15 min);
`negChunksMod_sound` (kernel) combines them. The 1.6 GB file is not in the bundle; `reproduce.sh`
regenerates it (any certificate the checker accepts proves the bound).
`gValues_2_13`: g(2..13) = 1, 2, 4, 6, 9, 11, 14, 18, 21, 24, 28, 31.

All `#print axioms` output: `AXIOMS.txt`.
