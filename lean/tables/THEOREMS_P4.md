# THEOREMS (agent P4: exact tables beyond phase 1)

Builds on LA's tables bundle (artifact 1490939085704539, commit 73c3e42); LA's THEOREMS.md, model and
trust base are unchanged. Pin: Lean v4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
New native kernels (core Lean + Std only, compiled via `precompileModules`): `P4Kernel.lean`
(strategy helpers), `P4CKernel.lean` (compact checker). Exact ranges: `ext_ranges.txt` (LA's lines,
then `# --- agent P4 additions ---`). `#print axioms`: `axioms_p4.txt` (from `scripts/AxiomsP4.lean`).
Axiom labels as in LA: **std** = `[propext, Classical.choice, Quot.sound]` (kernel proof); **native** =
std + `<thm>._native.native_decide.ax_1_1` (compiled evaluation).

## New general theorems (kernel, std axioms)

| Lean name | file | English statement (as formalized) |
|---|---|---|
| `Impl.verifyRootsC_sound` | P4/CChecker.lean | Compact checker soundness: for ANY key levels (untrusted forward pass), if `verifyRootsC K b base baseVal canon par levels vals = true` (canon a checked relabelling, base evaluator correct at `base`, `par > 0`), then `hDP N 0 = v` for every `(N, v)` in `vals`. Values are computed level by level from the DP recursion with run-time-checked lookups (`unpackSt (packSt c) = c`, found key re-checked), so they are correct by construction (`stepC_good`); a failed entry is `0` (true values are positive). |
| `Impl.canonSig_spec` | P4/CChecker.lean | `canonSig K b cap a` is a relabelling of `a` (via LA's checked `canonSafe`). |
| `Impl.successR_decodeR` | P4/VBStrat.lean | For the strategy `decodeR K _ data par N 0 0` decoded from any byte string, if its integer value (native evaluator `hStratValAPar`, proved equal to LA's `hStratValA`) is `v`, then `successR (2/3) t = v / (K! 3^N)`. |
| `Impl.isOptimalR_of_vb` | P4/VBStrat.lean | If some horizon-`N` ranking strategy has success `v` and LA's volume bound `(1/K!) topSum(2/3, K!, N, 2^N)` equals `v`, then `IsOptimalR (2/3) K N v` (upper bound = LA's `vb_R`). |
| `exists_vbset`, `sum_le_vbGreedy`, `hDP_R_le_vbGreedy` | P4/StateVB.lean | Volume bound from any state (ranking, integer form): for antisymmetric `d` with `r` games left, some set of at most `2^r` index pairs `(σ, ω)`, `ω : Fin r → Bool`, carries total weight `Σ 2^(agree σ d + #true ω) ≥ hDP r d`, and no set of at most `m` pairs carries more than the greedy top-`m` sum `vbGreedy d r m E` (any `E ≥ agree σ d + r` for all σ); hence `hDP r d ≤ vbGreedy d r (2^r) E`. |
| `Impl.vbNat_ge` | P4/BBChecker.lean | The native state volume bound is an upper bound: for `a.size = K²` and antisymmetric `toNet a`, `hDP R r (toNet a) ≤ vbNat (aboveTable K) (binomTable R') r a` (`vbNat` = `vbGreedy` with exponents read off the above-index table and binomials from a table proved equal to `Nat.choose`). |
| `Impl.verifyBB_sound` | P4/BBChecker.lean | Branch-and-bound certificate checker soundness (ranking): for ANY certificate key levels (states for `r = 2..N`), if `verifyBB K b canon base1 vb par levels vals = true` (canon a checked relabelling, `base1` exact with one game left, `vb r a ≥ hDP r a` for antisymmetric states, `par > 0`), then `hDP N 0 = v` for every listed `(N, v)`. Each entry's value is its best exact game (both children exact: table entry, or the last-game evaluator); every other game is bounded above with the state volume bound; the entry is accepted only if no bounded game exceeds it. |
| `Impl.verifyU_sound` | P4/UBChecker.lean | Upper-bound certificate checker (ranking): for ANY certificate state set (states for `r = 2..N`), if `verifyU K b canon base1 vb par levels vals = true` then `hDP N 0 ≤ v` for every listed `(N, v)`. Each certificate entry's value is the max over all games of `gain·u(child) + gain·u(child')`, `u` = the child's entry value if it is in the set, the exact last-game value with one game left, the state volume bound otherwise. |
| `Impl.isOptimalR_of_ub` | P4/UBChecker.lean | If `hDP N 0 ≤ v` and some horizon-`N` ranking strategy has success `v/(K!·3^N)`, then `IsOptimalR (2/3) K N (v/(K!·3^N))`. |
| `Impl.topSum_two_thirds`, `Impl.vbR_value` | P4/VBStrat.lean | `topSum(2/3, c, N, m) = topSumNat(c, N, m) / 3^N` with the integer greedy sum `topSumNat`; hence the ranking VB is `n/(K! 3^N)` when `topSumNat K! N 2^N = n` (evaluated by `decide`, kernel). |

## Volume-bound attainment (ranking), M5 brief cells

`NoisyTournament.P4.VB.optR_K_N : IsOptimalR (2/3 : ℚ) K N v` and
`NoisyTournament.P4.VB.vbAttainedR_K_N : IsOptimalR (2/3 : ℚ) K N ((1/K!) · topSum(2/3, K!, N, 2^N))`:
the exact optimum over all adaptive horizon-N strategies equals the volume bound. Upper bound `vb_R`
(kernel); VB value by `decide` (kernel); lower bound = an explicit full depth-N strategy (M5's tree, in
`data/vb/R_K_N.dat`, one byte per game) whose exact success is computed natively (`valRK_N`, native).
Cells R(6,10..12), R(7,13) are LA's verified table optima; there only the VB value is new (kernel).

## Branch-and-bound certificates (ranking)

`NoisyTournament.P4.BB.optR_K_N : IsOptimalR (2/3 : ℚ) K N v` (exact optimum, native): `hDP_RK_N` from
`verifyBB_sound` applied to `checkRK_N` (native evaluation). Certificate = the state set of M5's
branch-and-bound memo (`mm.c` mode `bb`, dumped with `DUMPMEMO`; `data/bb/R_K_N.cert`); values are
recomputed and verified in Lean, M5's values are not used.

## Upper-bound certificates (ranking)

`NoisyTournament.P4.UB.optR_K_N : IsOptimalR (2/3 : ℚ) K N v` (exact optimum, native): `hubRK_N`
(`verifyU_sound` + native `checkRK_N`) gives `hDP N 0 ≤ v`; an explicit strategy (M5 `mm` bb optimal
tree, `data/vb/R_K_N.dat`) has exact value `v` (native `valRK_N`); `isOptimalR_of_ub`. Certificate =
the minimal set of `mm` bb memo states needed to bound every game (`tools/bb/mm.c`, `UBCERT=`).
`NoisyTournament.P4.UB.belowVB_R_K_N` (BelowVB.lean): `IsOptimalR (2/3) K N v ∧ v < (1/K!)·topSum(2/3,K!,N,2^N)`
(VB value kernel).
`NoisyTournament.P4.UBD.belowVB_R_K_N : ∀ t, successR (2/3) t < (1/K!)·topSum(2/3, K!, N, 2^N)`
(native `checkRK_N`: root bound ≤ VB − 1 from a state set, e.g. the states expanded by M5's `mm vbt`
tightness search, supplied by Q4).

## Histogram volume bound and IR canonical form (K ≥ 10)

| Lean name | file | statement |
|---|---|---|
| `Impl.sum_agree_eq_hsum` | P4/HistVB.lean | For `a.size = K*K` and any `f : ℕ → ℕ`: `Σ_σ f (agree σ (toNet K a)) = Σ_e (histOf K a)[e] · f e`. `histOf` (P4HKernel) is a subset DP over player bit masks: the orders of a set `S` are "best player `x ∈ S` first, then an order of `S \ x`", and `x` first adds `Σ_{y ∈ S \ x} max(d x y, 0)`. |
| `Impl.vbHist_eq`, `Impl.vbHist_ge` | P4/HistVB.lean | `vbHist K bt r a = vbNat (aboveTable K) bt r a`; hence `hDP r (toNet a) ≤ vbHist K (binomTable R) r a` (state volume bound in `2^K·K` histogram shifts instead of `K!` orders). |
| `Impl.phiRHist_eq`, `Impl.phiRHist_spec` | P4/HistPhi.lean | `phiRHist K a = phiRFast K (aboveTable K) a` (exact one-game-left value from the histogram; `top2` is permutation invariant). |
| `Impl.canonIR_spec` | P4/CanonIR.lean | `canonIR K b bud a` is a relabelling of `a` (`canonSafe`); `heurIR` (P4C2Kernel, untrusted) is individualisation-refinement with twin classes, canonical on the R(10,26) set where the signature canon (cap 720) is not. |

`gen_ubd.py`: `VBH=1` uses `vbHist`, `VBH=2` also `phiRHist`, `CANON=IR` uses `canonIR`.

## Extension tables

Per entry `IsOptimal{R|W} (2/3 : ℚ) K N v` (exact optimum over all adaptive horizon-N strategies):
`NoisyTournament.Tables.Ext.opt{R|W}_K_N` (LA checker, LA's generator) or
`NoisyTournament.P4.CTab.opt{R|W}_K_N` (compact checker). Ranges: `ext_ranges.txt`.

## Coverage after P4 (LA + P4; exact optimum at p = 2/3 unless noted)

| objective | K | verified N |
|---|---|---|
| R | 3 | 0..160 |
| R | 4, 5 | LA: 0..40, 0..18 |
| R | 6 | 0..18 (15..18: upper-bound certificate + strategy) |
| R | 7 | 0..17 (14, 15: VB attained; 16, 17: certificate + strategy) |
| R | 8 | 15 (certificate + strategy), 16..18 (VB attained) |
| R | 9 | 19..21 (VB attained) |
| R | 10 | 22..24 (VB attained) |
| W | 4 | 0..40, and odd 41..61 |
| W | 5 | 0..25 |
| W | 6 | 0..16 |
| W | 7, 8 | LA: 0..13, 0..12 |

Strictly below the volume bound (Lean): R(6,13..18), R(7,12), R(7,16), R(7,17), R(8,15) (exact values);
R(7,20), R(8,19), R(9,23), R(10,26) (`belowVB_R_K_N`, upper-bound certificates from Q4's tightness-search
and refutation sets; R(10,26) and R(9,23)h with the histogram bound and IR canon).

Not reached (brief targets): W K=4 even N=42..60; W K=6 N=17..22; W K=7 N=14..19; W K=8 N=13..17;
W K=9 N≤16, K=10 N≤14; R K=4 N=41..77; R K=5 N=19..33; R K=6 N=19..22; R K=7 N=18. Reasons: the
full DP grows like N^(K(K-1)/2+1) (W(4,61) one parity took 4.4 h and 43 GB here; W(5,25) 2.4 h,
56 GB; W(6,16) 1.2 h, 51 GB), the winner base evaluator costs O(K!) per state (K ≥ 7), and the
ranking certificates grow about 3.5x per N at K = 6 (R(6,18): 3.5M states, 68 min).
Certificate files: `data/ub/*.cert` (text) or `*.fcert` (fixed-width, `P4PKernel.parseCertFixed`).
