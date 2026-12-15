# g(17) = 47: run recipe for the sharded certificate (P3, 2026-12-14)

Everything below is on branch `p3-allpairs` (base: public main 2e27dc3). The full run proves, in Lean,
`NoisyTournament.LB.G17.g17_eq : gNR 17 = 47` for LB's `gNR` (`MM33LB/GDef.lean`).

## Pieces (all kernel soundness; native_decide only for certificate runs)

- All-pairs counter (`P3Core/AllPairs.lean`, `MM33P3/GCert/AllPairs.lean`): `decomp_le`, `pairTab_le`,
  `nEntOKA_imp`, `shard_soundA`, `gNR_lt_of_topA`.
- Lean `module` copies (namespace `NoisyTournament.LB.G17`) of the checker chain: `G17MCore/*` (computable,
  precompiled), `G17M/{Lists,Poset,Count,Check,Split,Shard,CountU,AllPairs,Closure,PosetBasic,PosetSum}.lean`.
  They state results about LB's `canReach` / `gNR`, which moved unchanged into the module `MM33LB/GDef.lean`
  (`MM33LB/Bound.lean` imports it; same names). Shard data in a module is private: it lives only in
  `.olean.private` / `.ir`, so the assembly imports only each shard module's public `.olean` + `.olean.server`.
- Generated modules (`tools/shard/genshardm.py`, deterministic from `certs/g17sh/plan.json.xz`):
  `G17M/Data/G17sh/T.lean` (top table, public), `X<h>.lean` (top indices of the shard roots, 100 modules each),
  `M<g>.lean` (3,045 modules, ≤ 1,000,000 entries / ≤ 400 shards each; private data, public theorem
  `g17shM<g>_ok : ∀ i ∈ g17shI<g>, ¬ canReach (extA 17 (Ttab.look i).2) (Ttab.look i).1`), `Main.lean` (top
  certificate, 60,477 entries, and `g17sh_lt : gNR 17 < 48`). `Final.lean`: `g17_eq` from `g17sh_lt` and
  `g17_eq_of` (`G17M/Data/G17Lower.lean`: `g(15) ≥ 39`, module copy of the g15 positive check, and L4 twice).
- Validation: the same pipeline at K = 11 (`G17M/Data/G11m`, 126 shards in 4 modules) assembled with
  `tools/shard/assemble.py` after deleting every shard module's `.olean.private`, `.ir` and certificate data:
  `g11m_final` elaborates, its axioms list all 254 certificate runs.

## Measured (pilot box: 32 GiB container, 176 cores)

- Shard 1 (400,211 entries): 766 s, 1.92 ms/entry.
- Worker pilot (`worker.sh 1 3 2`, new format): M1 602,252 entries, `lake build` 1,204 s (2.00 ms/entry);
  M2 879,774 entries, 1,744 s (1.98 ms/entry); shard dump ~1 min per module; peak anon ~1.4 GB per Lean process
  (max RSS 4.6–5.0 GB including memory-mapped Mathlib); public artifacts 13–40 KB per file (~15 KB per module
  compressed); transient disk per module ~2.2 GB (data 0.5 GB, `.olean.private` 0.57 GB, `.ir` 0.57 GB, `.c` 0.57 GB).
- Top check (`TopTest`: the two `native_decide` runs of `Main` without the shard imports): 75 s, 3.4 GB.
- Totals: 3,045 modules, mean 872,214 entries → ~30 min per module → ~1,520 core-hours, plus ~15 min setup per box.

## Sizing

| boxes (32 GiB, J = 12) | modules per box | wall (incl. setup) |
|---|---|---|
| 30 | 102 | ~4.6 h |
| 40 | 77 | ~3.5 h |
| 64 | 48 | ~2.3 h |

Box b of n takes modules `[⌈3045/n⌉·b, min(⌈3045/n⌉·(b+1), 3045))`. Disk per box ≈ 10 GB (toolchain, Mathlib cache,
repo) + J × 2.2 GB transient ≈ 40 GB. One core per module; 12 of the box's cores are busy (memory-bound).

## Hooks (defined by the reader)

The scripts never contact a storage service themselves. They call two commands that whoever runs them defines
(shell functions exported with `export -f`, or executables on `PATH`):

- `publish_archive <file>`: store `<file>` durably. Called by `worker.sh` once per box (`UPLOAD=1`, the default;
  `UPLOAD=0` skips it).
- `fetch_archive <file>`: put `<file>` (a base name) into the current directory. Called by
  `tools/shard/reproduce_g17.sh assemble`.

Example with a local directory:
`publish_archive() { cp "$1" /srv/g17/; }; fetch_archive() { cp "/srv/g17/$1" .; }; export -f publish_archive fetch_archive`.

## Reproduction

Every box first runs `bash tools/shard/bootstrap.sh [REF] [BUNDLE]`: elan + Lean 4.36.0, a clone of this repository
at `REF` (default `main`; `BUNDLE` = optional git bundle file to fetch `REF` from), `lake exe cache get`. It uses
plain `curl` and `git`. Then `cd ~/mm33/lean/bounds`.

### (a) Full regeneration: genshardm + worker over all 3,045 modules (~1,500 core-hours, all scripts public)

Nothing from the 12/15 run is needed: the shard certificates are regenerated from `certs/g17sh/plan.json.xz`
(`tools/shard/gshard.cpp`, deterministic) and every module is checked from scratch.

- 64 worker boxes, one range each from `tools/shard/ranges64.txt` (`box A B`, entry-balanced, 45–51 modules);
  per box 32 GiB RAM, ≥ 12 cores, ~40 GB disk:
  `OUT=/tmp/g17shpub_A_B tools/shard/worker.sh A B 12` (same as `tools/shard/reproduce_g17.sh worker A B`).
  - The worker regenerates the sources (`genshardm.py`) and builds `T`, `X<h>`, `D<h>` with lake (~2 min). Then,
    largest module first, a dumper writes shard data (C, 24 threads, at most 12 modules ahead) and 12 builders run
    `lean --setup` directly (template: `D<h>`'s lake setup file). After each module it keeps
    `M<g>.{olean,olean.server,ilean}` and deletes the module's data, `.olean.private` and `.ir`.
  - At the end: `/tmp/g17shpub_A_B.tgz`, the line `ARCHIVE g17shpub_A_B.tgz <sha256>`, and `publish_archive` on the
    tgz. Failed modules are printed as `FAILED g ...`; rerun each with `worker.sh g g+1 1`.
  - Measured: 12 parallel modules, peak anon ~19.5 GB per box (~1.0–1.45 GB per Lean process), ≤ ~15 GB of shard
    data on disk at any time; 1.7–2.7 h per box on 12/15.
- Write the `ARCHIVE` lines as `<sha256>  <file>` into `certs/g17sh/pub_archives.sha256`, then run (b).

### (b) Assembly only, from the 66 public-olean archives (one box, ~15 min)

`certs/g17sh/pub_archives.sha256` lists the 66 archives `g17shpub_A_B.tgz` of the 12/15 run with their sha256.
Each holds `M<g>.{olean,olean.server,ilean}` for `A ≤ g < B` and the worker logs; no certificate data and no
`.olean.private`.

```
tools/shard/reproduce_g17.sh assemble
```

The script regenerates the sources (no shard data), rebuilds `certs/g15.pos` (`gsearch 15 25 -1`, 3 min), builds
`G17Lower`, `T`, `X0..X30` with lake, fetches each archive with `fetch_archive`, checks its sha256, unpacks the
public module files into `.lake/build/lib/lean/G17M/Data/G17sh/`, checks that all 3,045 are present, and runs
`tools/shard/assemble.py g17sh 3045 final NoisyTournament.LB.G17.g17_eq`. Never run `lake build` on `Main`/`Final`
there: lake would try to rebuild the shard modules without their data. The output of `#print axioms g17_eq`
(`.lake/build/ir/G17M/Data/G17sh/AxFinal.assemble.log`) is compared with `certs/g17sh/axioms_final.txt.xz`.

## Run (2026-12-15, 06:00–08:58 UTC): `g17_eq : gNR 17 = 47`

- 64 worker boxes (32 GiB containers, J = 12) launched 06:00–06:10 on `tools/shard/ranges64.txt`.
  3,045 / 3,045 modules ok, 0 FAILED; 1,488 core-h of module checks (mean 1,759 s, max 2,512 s per module,
  max RSS 6.2 GB per Lean process). Each box was released at the first check after its archive was stored
  (≤ 20 min later).
- Worker totals 1.7–2.7 h per box (the `modules A..B` lines), varying with host load. Two boxes landed on
  hosts with load ~115 (modules 1,922–1,969 and 2,488–2,534: no module done after 90 min). Both were released and
  their ranges rerun with the same `worker.sh` on 4 fresh boxes (1922–1945, 1946–1969, 2488–2511, 2512–2534),
  ~1 h each. One box's bootstrap hit a transient curl SSL error (relaunched); one box's `publish_archive` failed
  (the same tgz was stored again by hand).
- 66 public-olean archives (62 ranges + 4 helper ranges): names and sha256 in `certs/g17sh/pub_archives.sha256`;
  per-module times and RSS in `certs/g17sh/run_summary.txt`.
- Assembly (one box, public `.olean`/`.olean.server` only, no `.olean.private` of any shard module present):
  `assemble.py g17sh 3045 final NoisyTournament.LB.G17.g17_eq` rc 0, 118 s, max RSS 3.9 GB.
  `#print axioms g17_eq`: propext, Classical.choice, Quot.sound + 107,431 native_decide axioms (2 per shard for
  all 53,714 shards, `g17sh_head`, `g17sh_top`, `g15_pos_checkM`), no sorryAx: `axioms_g17.txt`,
  full log `certs/g17sh/axioms_final.txt.xz`.
- Wall: 2 h 56 min from launch to the last worker archive, 2 h 59 min to `g17_eq`.
- Lesson for a rerun: check `/proc/loadavg` on each fresh box before launching and replace boxes on hosts with load
  above ~60 (they ran ≥ 3× slower).
