# Lean theorem index (LC)

Pin: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
`bash reproduce.sh` builds the entire project and prints all public theorem axiom dependencies.

## liarlower

- **Lean (paper-facing):** `MM33LC.Bridge.liar_lower`, `MM33LC/Bridge.lean`.
- **Statement:** For every integer `K ≥ 2` and every natural number `e`, the least exact horizon in the shared model that guarantees exact sorting against `e` adversarial comparison lies is at least `K·e + sortingNumber K`. The result is independent of any probability parameter. `MM33LC.Bridge.shared_sortable_iff` proves equivalence to the at-most budget, including padding and pair orientation; `MM33LC.Bridge.shared_sortingNumber_eq` identifies `sortingNumber K` with the least worst-case height of a noiseless comparison tree.
- **Backend:** Kernel; no `native_decide`.
- **Audit:** `'MM33LC.Bridge.liar_lower' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- The shared `NoisyTournaments/Defs.lean` is the byte-identical artifact 1193356093368443 (SHA-256 `a48f5d05c6494d72a60ca5fdf1e48adfe3cbaf322d8d0817358b8322d5bba89e`).

The stronger strategy-level `MM33LC.liar_tree_lower` (`MM33LC/LowerBound.lean`) has the same audit. The witness lemma `exists_guaranteed_tree` supplies an actual finite tree for every `K,e`, so the minimum is attained.

The proof cuts off the last `e` comparisons (or all comparisons when the tree is shorter). Any adjacent swap in the truthful prefix must already have cost at least `e+1` disagreements, since the remaining at most `e` rounds can answer for that swap. The same mixed oracle with no prefix disagreement shows the prefix identifies the order. Compress its forced answers, and at least `e` repeated queries per adjacent pair are absent from the compressed path budget. This version also handles early leaves without padding.

## liarS

- **Lean:** `MM33LC.shared_sorting_depths`, `MM33LC/SharedSmallSort.lean`.
- **Statement:** In the shared exact-horizon model, the least noiseless comparison sorting depths for `K=2,3,4,5,6,7,8` are `1,3,5,7,10,13,16`, respectively.
- **Lower:** `MM33LC.sorting_information_bound`, `MM33LC/SortCert.lean`, proves `K! ≤ 2^S(K)` for every K. This lower bound reaches the exact value in all seven cases.
- **Upper:** The explicit comparison trees are in `MM33LC/trees/S*.tree`; `MM33LC.SortCert.sound` proves the checker sound on all inputs. Kernel evaluation for K=2–5; compiled evaluation (`native_decide`) for K=6–8. An unrestricted kernel check reached multi-GiB memory use on the largest trees.
- **Audit:** `[propext, Classical.choice, Quot.sound, MM33LC.v6._native.native_decide.ax_1_1✝, MM33LC.v7._native.native_decide.ax_1_1✝, MM33LC.v8._native.native_decide.ax_1_1✝]`. Lean 4.36.0 prints the three generated compiled-evaluation axiom names shown here. The individual `S2` through `S5` and `shared_S3` do not depend on them; see `AXIOMS.txt`.

## liarK3

- **Lean:** `MM33LC.liar_three`, `MM33LC/Three.lean`.
- **Statement:** In the shared exact-horizon model, for every natural `e`, `liarNumber 3 e = 3*e+3`. There is no probability parameter.
- **Backend:** Kernel. A min-adjacent-margin policy maintains the M4 potential and exact symbolic lie counts for every order; the universal lower bound supplies the reverse inequality.
- **Audit:** `'MM33LC.liar_three' depends on axioms: [propext, Classical.choice, Quot.sound]`.

## liarK4

- **Lean:** `MM33LC.liar_four`, `MM33LC/Four.lean`.
- **Statement:** In the shared exact-horizon model, for every natural `e`, `liarNumber 4 e = 4*e+5`. There is no probability parameter.
- **Backend:** Kernel. `MM33LC.MaskStrategy.upper` proves the sign-mask abstraction sound for arbitrary positive block entry margins. `MM33LC.MaskCert.sound` verifies the finite rule table. T3's seven positive masks were expanded into a 32-row certificate by `scripts/gen_mask_rows.py`; the certificate is checked with `decide`.
- **Audit:** `'MM33LC.liar_four' depends on axioms: [propext, Classical.choice, Quot.sound]`. The abstraction and checker soundness have the same audit.

## liarK5, liarK6, liarK7

- **Lean:** `MM33LC.liar_five_upper`, `MM33LC.liar_six_upper`, `MM33LC.liar_seven_upper`, all in `MM33LC/More.lean`.
- **Statement:** For every natural `e`, the shared exact-horizon liar numbers are at most `5*e+7`, `6*e+10`, and `7*e+13`, respectively, independent of p. These match the separately proved universal lower bound and the exact noiseless depths.
- **Backend:** Compiled evaluation (`native_decide`) on the 243-, 5,480-, and 208,341-row expanded tables (46, 890, and 29,062 positive masks from T3). The K=5 `decide` attempt alone reached approximately 7.6 GiB resident memory; the verified streaming checker finished all three with compiled evaluation.
- **Audit:** Each theorem depends on `[propext, Classical.choice, Quot.sound]` plus the generated `MM33LC.v5._native.native_decide.ax_1_1✝`, `MM33LC.v6._native.native_decide.ax_1_1✝`, or `MM33LC.v7._native.native_decide.ax_1_1✝`, respectively (`AXIOMS.txt`). `MM33LC.PackedMask.sound` is kernel-only.

## liarK8

- **Lean:** `MM33LC.liar_eight_upper`, `MM33LC/EightFast.lean`.
- **Statement:** In the shared exact-horizon model, for every natural `e`, `liarNumber 8 e ≤ 8*e+16`. There is no probability parameter.
- **Backend:** Compiled evaluation (`native_decide`). `MM33LC.FastPacked.sound` is a kernel proof for all inputs. The checker validated every edge of the table expanded from all 1,937,327 T3 positive masks: 14,006,790 additional zero rows, 15,944,117 rows total. No pruning.
- **Audit:** `'MM33LC.liar_eight_upper' depends on axioms: [propext, Classical.choice, Quot.sound, MM33LC.cert_eight._native.native_decide.ax_1_1✝]`.

## liarExact5to8

- **Lean:** `MM33LC.liar_exact_five_through_eight`, `MM33LC.lean`.
- **Statement:** In the shared exact-horizon model, for every natural `e`, `liarNumber 5 e = 5*e+7`, `liarNumber 6 e = 6*e+10`, `liarNumber 7 e = 7*e+13`, and `liarNumber 8 e = 8*e+16` (conjunction).
- **Backend:** The combination proof is kernel; it inherits the compiled evaluations for the four upper bounds and the three depth certificates for `S(6)`, `S(7)`, `S(8)`.
- **Audit:** Full `#print axioms` output in `AXIOMS.txt`. The repeated short displays for `v6` and `v7` are different private compiled axioms from `SmallSort.lean` and `More.lean`.
