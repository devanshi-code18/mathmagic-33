# Math Magic #33: noisy comparison sorting in Lean

Pin: Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The repository vendors LA's shared model byte for byte. `THEOREMS.md` lists the paper-facing statements; `AXIOMS.txt` is the reproducible `#print axioms` output.

## Verify

```sh
./reproduce.sh
```

The script fetches Mathlib's build cache, expands and verifies the bundled eight-player certificate, builds the project, and compares the theorem audit with `AXIOMS.txt`. To build without the audit, run `lake exe cache get && bash prepare.sh && lake build` from this directory. The large certificate check needs more memory than the small checks; use a 32 GiB worker. Compiled-evaluation checks use Lean's built-in `native_decide`; no external generator output is accepted as a proof. Lake precompiles the bitwise checker from Lean source for K=8; the full 15,944,117-row check took about 13 minutes on the x86-64 verification worker.

## Recreate the inputs

- `python3 scripts/gen_sort_trees.py` generates the explicit noiseless comparison trees. Lean checks that all permutations reach distinct leaves and that the height is within budget.
- `python3 scripts/gen_mask_rows.py input/K4.json MM33LC/MaskData4.lean` expands T3's small sign-mask table. Use `input/K5.json` through `input/K7.json` and an output path ending in `.packed` for the larger tables.
- `scripts/regenerate_k8.sh ../../notes/exponents_and_liar/certificates/K8_fast.json` expands the upstream K=8 certificate shipped in this repository. It reconstructs all positive tie orders and all zero moves using transitive closure and exact small-poset sorting. That implementation is untrusted: only the Lean checker proves legality and every budget inequality. Its K=7 output matches the independent Python expansion byte for byte after sorting rows.

The four through eight player arguments use the same kernel-proved block inequalities and lie accounting. The witnesses for the zero moves and tie order need not themselves be proved optimal; their validity and the certified drift bounds suffice.
