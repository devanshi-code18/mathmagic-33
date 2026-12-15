# Agent P3: g(K) values and the poset theory (Math Magic #33)

Model: LA's shared `NoisyTournaments/Defs.lean` (namespace `NoisyTournament`) and
LB's `canReach` / `gNR` (`MM33LB/Bound.lean`; `gNR_eq_notes`: `gNR K` is the notes' g(K)). This repo extends
LB's final bundle (LB's own theorems: `THEOREMS_LB.md`, `AXIOMS_LB.txt`, `reproduce_LB.sh`).
Toolchain: Lean v4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
`bash reproduce.sh` prepares missing inputs and builds in bounded batches (default `JOBS=4`).
`axioms.txt` records the poset proofs, split-checker regression, and the bounds and values stated in the paper. The full script also prints additional diagnostics and compares the LB results with `AXIOMS_LB.txt`.
No `sorry`, no new axioms. "kernel" = axioms
`[propext, Classical.choice, Quot.sound]` only; "native_decide" = compiled evaluation of a verified checker
(`<thm>._native.native_decide.ax_1_1`), checker soundness proved in the kernel.

## Definitions (as formalized)

* `Ext r` (`MM33P3/Poset/Basic.lean`): for a relation `r` on `Fin n` (a poset `P`, `r i j` = "i below j"),
  the orders `σ : Equiv.Perm (Fin n)` (`σ i` = position of `i`) with `σ i < σ j` whenever `r i j`:
  the linear extensions; `e(P) = |Ext r|`.
* `fE E`: the largest `k` with LB's `canReach E k` (a non-redundant comparison strategy of `k` further games
  exists from the consistent set `E`; every game must leave both results consistent with some order);
  `0` if `E = ∅`. `fR r := fE (Ext r)` is T4's `f(P)`.
* `addEdge r i j`: `r` with the relation `i < j` added (`P + i<j`).
* `osum r₁ r₂` (ordinal sum `P ⊕ Q`, `MM33P3/Poset/Sum.lean`): on `Fin (a + b)`, `r₁` on the left block
  `Fin.castAdd b i`, `r₂` on the right block `Fin.natAdd a j`, every left element below every right element.
  `dsum r₁ r₂` (disjoint union `P + Q`): same blocks, no relations between them.
  `chain m` (`i < j` on `Fin m`); `M a b := fR (dsum (chain a) (chain b))` (merging two chains).
* `loss r := log₂ |Ext r| − fR r` (`λ(P)`, `MM33P3/Poset/OsumCard.lean`). `Nat.log 2 m = ⌊log₂ m⌋`.

## P3(a): values of g

| id | Lean name | file | axioms (besides propext, Classical.choice, Quot.sound) | check |
|---|---|---|---|---|
| g(14) | `NoisyTournament.P3.g14_eq` (`g14_ge`, `g14_lt`) | MM33P3/G1415.lean, MM33P3/Data/G14*.lean | `g14_pos_check`, `g14_neg_chunk_r` (r = 0..7) `._native.native_decide.ax_1_1` | native_decide |
| g(15) | `g15_eq` (`g15_ge`, `g15_lt`) | MM33P3/G1415.lean, MM33P3/Data/G15*.lean | `g15_pos_check`, `g15_neg_chunk_r` (r = 0..3) | native_decide |
| g(16) ≥ 43 | `g16_ge` | MM33P3/G1415.lean | `g15_pos_check` | L4 (kernel) + g(15) ≥ 39 |
| g(17) bounds | `g17_bounds` | MM33P3/G1415.lean | `g15_pos_check` | L4 + counting |
| g(16) < 44 | `NoisyTournament.LB.GCert.g16_lt_split` | MM33P3/Data/G16SNeg.lean, MM33P3/Data/G16S/*.lean | `g16_split_head`, `g16_part_j` (j = 0..39) | native_decide (split checker, soundness kernel) |
| g(16) | `g16_eq` | MM33P3/GValues.lean | `g15_pos_check`, `g16_split_head`, `g16_part_j` | native_decide |
| g(17) | `NoisyTournament.LB.G17.g17_eq` (`g17sh_lt`, `g17_eq_of`) | G17M/Data/G17sh/Final.lean; generated `Main`, `M<g>`, `X<h>`, `T` (tools/shard/genshardm.py); G17M/Data/G17Lower.lean | 107,431 runs: `g17shS<k>_head`, `g17shS<k>_part` (k = 0..53,713), `g17sh_head`, `g17sh_top`, `g15_pos_checkM` (certs/g17sh/axioms_final.txt.xz) | native_decide (sharded all-pairs checker, soundness kernel) |
| g(2..16) | `gValues_2_16` | MM33P3/GValues.lean | 75 certificate runs: LB's 20 (K ≤ 13) + P3's 55 (see axioms.txt) | native_decide |
| no constant c | `no_constant_c` | MM33P3/GValues.lean | `g9_pos_check`, `g13_pos_check`, `g13_neg_chunk_r` (r = 0..5) | native_decide |
| formulas | `g_eq_floor_log_sub`, `g_succ_formula`, `log2_factorial_values`, `log2_values` | MM33P3/GValues.lean | as gValues_2_16 (log values: kernel) | native_decide |

* `g14_eq : gNR 14 = 35`. Lower bound: T4's positive certificate (101,069 entries, regenerated with
  `gsearch 14 25 -1`, sha256 695fa430…, equal to T4's NOTES.md) accepted by LB's verified `checkPos`
  (one native_decide). Upper bound: T4's refutation certificate of `g(14) ≥ 36` (2,184,374 entries,
  830 MB, sha256 8daeada2…) accepted by LB's streaming checker in 8 interleaved chunks
  (`negChunkModOK`, one native_decide each, ~12.5 min, 2.9 GB peak), combined by LB's `negChunksMod_sound`.
* `g15_eq : gNR 15 = 39`. Same method: positive certificate 1,212,996 entries (`gsearch 15 25 -1`,
  sha256 83c1dfda…; 98 s, 8 GB peak); refutation of `g(15) ≥ 40`, 726,759 entries (350 MB,
  sha256 e9ad26e3…), 4 chunks (~20 min each).
* `g16_ge : 43 ≤ gNR 16`: L4 (`gNR_succ_ge 15`) and `g(15) ≥ 39`, `⌊log₂ 16⌋ = 4`.
* `g16_lt_split : gNR 16 < 44`: T4's refutation certificate of `g(16) ≥ 44` (10,934,351 entries, 5.5 GB,
  regenerated with `gsearch 16 25 44`, sha256 1369ac77…, equal to T4's NOTES.md) split by `tools/mksplit.py`
  into an info table (`certs/split/g16.info`, claim and poset of every entry) and 40 consecutive parts with
  cost-balanced lengths (`tools/g16_parts.txt`, from a 1/500 sample of per-line costs, `tools/balance.py`);
  `g16_split_head` (root entry claims 44 on the empty poset) and `g16_part_j` (part `j` accepted by
  `partOK`) are one native_decide each (parts: 33-49 min, 2.0-2.4 GB peak each); `gNR_lt_of_split`
  (kernel) combines them, the offsets checked by `decide` (`chainOK`).
* `g16_eq : gNR 16 = 43` (`g16_ge` and `g16_lt_split`).
* `gValues_2_16`: `g(2..16) = 1, 2, 4, 6, 9, 11, 14, 18, 21, 24, 28, 31, 35, 39, 43` (LB's `gValues_2_13`,
  its K = 13 refutation rebuilt here in 6 chunks of 17 min, and P3's values).
* `no_constant_c`: no real `c` with `g(K) = ⌊log₂ (K!/c)⌋` for all `K ≥ 3` (`no_constant_c_of` with
  `g(9) = 18` from LB's `g9_ge` and `9! < 2^19`, and LB's `g13_eq`).
* `log2_factorial_values`: `⌊log₂ K!⌋ = 1, 2, 4, 6, 9, 12, 15, 18, 21, 25, 28, 32, 36, 40, 44` for
  `K = 2..16` (kernel). `g_eq_floor_log_sub`: for `2 ≤ K ≤ 16`,
  `g(K) = ⌊log₂ K!⌋ − [K ∈ {7, 8, 11, 13, 14, 15, 16}]`. `g_succ_formula`: for `3 ≤ K ≤ 16`,
  `g(K) = g(K − 1) + ⌊log₂ K⌋ + [K ∈ {6, 9, 12, 14, 15}]`.
* `g17_bounds : 47 ≤ gNR 17 ∧ gNR 17 ≤ 48`: L4 from `g(16) ≥ 43` (`⌊log₂ 17⌋ = 4`), and `17! < 2^49`
  (`gNR_lt_of_factorial`). `g(17) = 47` (T4's computation, two hash seeds) has no certificate: T4's
  search needs ~1.36e9 table entries; at Lean's ~8 ms per entry (K = 16, `tools/NegBench.lean`) a
  certificate check would take ~2000 CPU hours, and T4's series-decomposition search (`gsearch3`)
  gives no real reduction (K = 13, t = 32: 5.76M vs 6.2M nodes). Out of reach as one certificate; closed by
  the sharded run below.
* `g17_eq : gNR 17 = 47`. `g17_eq_of`: `g(15) ≥ 39` (module copy of the g15 positive check) and L4 twice give
  `g(17) ≥ 47`; `g17sh_lt : gNR 17 < 48` refutes `g(17) ≥ 48` with a sharded certificate: a top table of 60,477
  entries whose leaves are 53,714 independent shard refutations (2,655,892,736 entries in total), checked in
  3,045 Lean modules (≤ 1M entries, ≤ 400 shards each) by the all-pairs counter (`gNR_lt_of_topA`,
  `shard_soundA`, `pairTab_le`: kernel). Modules keep their certificate data private, so `Main` imports only
  their public `.olean`s. Run 12/15: 68 worker boxes (32 GiB), 3,045/3,045 modules ok, 1,488 core-h, assembly 118 s,
  3.9 GB (G17_RUN.md).

## P3(b): poset theory (all kernel)

| id | Lean name | file | check |
|---|---|---|---|
| f of antichain = g | `NoisyTournament.P3.fE_univ`, `fR_antichain` | MM33P3/Poset/Basic.lean | kernel |
| T4 recursion | `succ_le_fE_iff`, `fE_eq_zero_of_card_le_one`, `succ_le_fR_iff` | MM33P3/Poset/Basic.lean | kernel |
| L1 counting | `two_pow_fE_le` | MM33P3/Poset/Basic.lean | kernel |
| L2 monotone | `fE_mono`, `fR_antitone` | MM33P3/Poset/Basic.lean | kernel |
| L3 symmetric pair | `fR_swap` | MM33P3/Poset/Basic.lean | kernel |
| Theorem A | `canReach_osum`, `fR_osum`, `fR_osum_of_strictOrder` | MM33P3/Poset/Sum.lean | kernel |
| Theorem A (counts, loss) | `card_Ext_osum`, `loss_osum` | MM33P3/Poset/OsumCard.lean | kernel |
| P7 loss unbounded | `fR_lam3`, `fR_lamPow`, `card_Ext_lamPow`, `loss_lamPow`, `loss_unbounded` | MM33P3/Poset/Unbounded.lean | kernel |
| L5 merge | `fR_dsum_ge`, `gNR_add_ge` | MM33P3/Poset/Sum.lean | kernel |
| binary insertion | `log_le_M` | MM33P3/Poset/Sum.lean | kernel |
| L4 insertion | `fR_insert_ge`, `gNR_succ_ge` | MM33P3/Poset/Sum.lean | kernel |
| bounds | `sum_log_le_gNR`, `loss_bounds` | MM33P3/Poset/Bounds.lean | kernel |
| no constant c | `c_bounds`, `no_constant_c_of` (kernel); `no_constant_c` (uses g(9), g(13)) | MM33P3/Poset/Bounds.lean, MM33P3/GValues.lean | kernel / native_decide |

English statements, exactly as formalized:

* `fE_univ`: `fE univ = gNR n`; `fR_antichain`: `f` of the empty relation (antichain `A_n`) is `g(n)`.
* `succ_le_fE_iff` (T4's recursion): for every set `E` of orders and `k`, `k + 1 ≤ f(E)` iff there are
  players `i, j` such that both `{σ ∈ E | σ i < σ j}` and `{σ ∈ E | σ j < σ i}` are nonempty and both
  have `f ≥ k`. `fE_eq_zero_of_card_le_one`: `|E| ≤ 1 → f(E) = 0` (a total order has `f = 0`).
  `succ_le_fR_iff`: the same for posets, with children `P + i<j`, `P + j<i`.
* **L1** `two_pow_fE_le`: `E` nonempty `→ 2^f(E) ≤ |E|` (so `f(P) ≤ ⌊log₂ e(P)⌋`).
* **L2** `fE_mono`: `E ⊆ E' → f(E) ≤ f(E')`; `fR_antitone`: if every relation of `r` is a relation of `r'`
  (`r'` is `P` with relations added) then `f(r') ≤ f(r)`.
* **L3** `fR_swap`: if `π` is a permutation with `r (π i) (π j) ↔ r i j` for all `i, j` (an automorphism),
  `π a = b`, `π b = a`, and `P + a<b` has a linear extension, then `f(P + a<b) = f(P + b<a)` and
  `f(P + a<b) + 1 ≤ f(P)` (comparing a swapped pair costs nothing).
* **Theorem A** `canReach_osum`: for all `k`, `r₁`, `r₂`: a non-redundant strategy of depth `k` exists on
  `P ⊕ Q` iff `k = k₁ + k₂` with depth `k₁` reachable on `P` and `k₂` on `Q`.
  `fR_osum`: if `P` and `Q` have linear extensions, `f(P ⊕ Q) = f(P) + f(Q)`; `fR_osum_of_strictOrder`:
  the same for strict partial orders (irreflexive, transitive). `card_Ext_osum`: `e(P ⊕ Q) = e(P)·e(Q)`.
  `loss_osum`: `λ(P ⊕ Q) = λ(P) + λ(Q)` when both have linear extensions.
* **P7** (T4's THEORY.md; loss unbounded for general posets): `Λ = lam3` on `Fin 3` (`0 < 1`, `2` free):
  `card_Ext_lam3`: `e(Λ) = 3`, `fR_lam3`: `f(Λ) = 1`. `lamPow r` = `Λ^{⊕r}` on `Fin (3r)`: `fR_lamPow`:
  `f = r`, `card_Ext_lamPow`: `e = 3^r`, `loss_lamPow`: `λ = r (log₂ 3 − 1)`; `loss_unbounded`: for every real
  `B` some `r` has `λ(Λ^{⊕r}) > B`.
* **L5** `fR_dsum_ge`: if `P` (on `Fin a`) and `Q` (on `Fin b`) have linear extensions,
  `f(P) + f(Q) + M(a, b) ≤ f(P + Q)`. `gNR_add_ge`: `g(a) + g(b) + M(a, b) ≤ g(a + b)` for all `a, b`.
* **Binary insertion** `log_le_M`: `⌊log₂ (n + 1)⌋ ≤ M(n, 1)` for all `n`.
* **L4** `fR_insert_ge`: if `P` on `Fin n` has a linear extension, then for `P + {x}` (`dsum r` with the
  one-element poset) `f(P) + ⌊log₂ (n + 1)⌋ ≤ f(P + {x})`. `gNR_succ_ge`: `g(K) + ⌊log₂ (K + 1)⌋ ≤ g(K + 1)`.
* `sum_log_le_gNR`: `Σ_{i=1}^{K} ⌊log₂ i⌋ ≤ g(K)` (Lean: `Σ_{i ∈ range K} Nat.log 2 (i + 1)`).
* `loss_bounds`: for every `K`, `0 ≤ log₂ K! − g(K) ≤ Σ_{i=1}^{K} frac(log₂ i)` (`Real.logb 2`,
  `Int.fract`, sum over `i ∈ range K` of `frac(log₂ (i + 1))`).
* `c_bounds`: if `d > 0` and `g = ⌊log₂ (K!/d)⌋` then `d·2^g ≤ K! < d·2^(g+1)`.
  `no_constant_c_of`: if `g(9) = 18` and `g(13) = 31` then there is no real `c` with
  `g(K) = ⌊log₂ (K!/c)⌋` for all `K ≥ 3` (`K = 9` forces `|c| ≤ 9!/2^18 ≈ 1.384`, `K = 13` forces
  `|c| > 13!/2^32 ≈ 1.450`; `c = 0` gives `⌊log₂ 0⌋ = 0 ≠ 18`).

## Split refutation certificates (new verified checker)

| id | Lean name | file | check |
|---|---|---|---|
| split soundness | `NoisyTournament.LB.GCert.gNR_lt_of_split` | MM33P3/GCert/Split.lean | kernel |
| regression | `g11_lt_split` (`g(11) < 25`, 3 parts) | MM33P3/Data/G11SNeg.lean | native_decide |

`gNR_lt_of_split`: for any lookup function `look : ℕ → ℕ × Array ℕ` (claim and poset of entry `i`),
if `splitHeadOK K T look N` (entry 0 claims `T` on the empty poset, `N > 0`), the list `ps` of
`(offset, length)` pairs tiles `0 … N − 1` in order (`chainOK ps 0 N`), and every pair is accepted by
`partOK K look N s off len` for some text `s` (each of its `len` lines parses to an entry whose claim and
poset equal `look (off + k)` and which passes LB's per-entry refutation check), then `g(K) < T`.
The proof builds LB's certificate array from the parts and applies LB's `checkNeg_sound`. Memory per part is
the compact info table (3 bytes/row) plus the part's text, so a 5.5 GB certificate is checked in 40 parts of
about 2 GB each. Mutation tests (`tools/SplitMain.lean`, `lake exe splitcheck`): a wrong offset or length,
a changed poset bit in the info table, a raised claim in a part line, a consistently lowered claim, and a
lowered root claim are all rejected.
