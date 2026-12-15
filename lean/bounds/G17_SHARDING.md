# g(17) ≤ 47: sharded refutation of g(17) ≥ 48 (agent P3, 2026-12-14)

Status: design implemented and validated end to end at K = 11; shard 1 of K = 17 Lean-checked; full K = 17
totals measured in C. The full Lean run does not fit 3,000 CPU-h with the current checkers (numbers below).

## Design (A): independent subtree shards (implemented)

- Top certificate: from the antichain A_17 (claim f < 48), each incomparable pair is either count-refuted or
  refuted through its child with fewer linear extensions. All nodes to depth 12 (5,722 classes at depth 12) are
  top entries. Every depth-12 node is a shard candidate; a shard whose search exceeds 700,000 nodes is expanded
  one more level (8 rounds). Result: 6,763 internal top entries, 53,714 shards, all refuted by T4's search
  (`tools/shard/measure.py`, plan `certs/g17sh/plan.json.xz`).
- Shard k: an independent refutation certificate (T4's `dump_neg` with root = the shard's canonical poset) and
  its own Lean theorem `¬ canReach (extA 17 Q_k) t_k` (`shard_sound`, or `shard_soundU` with the UInt64
  counter). One info table + one part per shard (`P3Core/Shard.lean`: base-32 permutations, 3-byte rows).
- Assembly (kernel): `gNR_lt_of_top` (MM33P3/GCert/Shard.lean). The top certificate's `X` lines are the shard
  roots, `xs` lists them, and the shard theorems discharge `∀ x ∈ xs, ¬ canReach (extA K x.2.2) x.2.1`.
  Core lemma `split_sound_ext`: an entry table where every index has either an external fact or an entry passing
  LB's per-entry check proves every entry's claim (LB's `nEnt_sound`, strong induction on claims).
- Validation: `g11sh_lt : gNR 11 < 25` from 126 shards + a 162-entry top (MM33P3/Data/G11sh, 254 native_decide
  runs, assembly kernel).
- Faster verified counter: `cntU` (UInt64 masks) is proved equal to LB's `cntA` (`cntU_eq`, `countU_eq_card`,
  kernel); `shard_soundU`, `gNR_lt_of_topU` use it.

## Shard 1 (K = 17, measured)

Root: claim f < 36 on `0,0,0,0,0,14000,8400,14800,1b200,8000,8000,14000,12000,10000,10000,0,0` (hex rows),
400,211 entries (237.5 MB of lines, 36.6 MB info table), generated in 54 s by `genshard.py`.

| theorem | counter | module build | CPU | ms/entry | peak RSS |
|---|---|---|---|---|---|
| `g17shS1` | LB `countA` | 6,745 s | 6,652 s | 16.6 | 7.48 GB |
| `g17shU1` | `countU` (UInt64) | 3,650 s | 3,622 s | 9.05 | 7.42 GB |

Peak RSS includes ~5 GB of memory-mapped Mathlib; both ran while ~140 C search workers loaded the box.
Unloaded sample (1,000 entries spread over the shard, `tools/ShardBench.lean`): 11.8 ms (countA), 6.6 ms (countU).
Axioms: `propext, Classical.choice, Quot.sound` + the shard's two `native_decide` runs.

## Measured totals (K = 17)

| design | Lean entries | CPU-h at 9.05 ms (countU) | CPU-h at 16.6 ms (countA) |
|---|---|---|---|
| A: independent shards (this plan) | 2,655,892,736 | 6,680 | 12,260 |
| B: deduplicated (each (class, claim) once) | 1,162,753,270 | 2,920 | 5,370 |

- C cost of the plan: 75 CPU-h for search and certificate generation (~100 µs per entry); certificate text
  ~594 bytes per entry (1.6 TB for A, so shards must be generated, checked and deleted on the checking box).
- Duplication (A / B) = 2.284 at K = 17 (distinct 64-bit hashes of (canonical poset, claim) over all shard
  entries, `rehash.py`, `dedup.c`). At K = 13 (depth 6, 200K-node cap) it was 7.1 (35.7M vs 5.0M).
- Max shard 625,372 entries (≈ 1.6 h with countU), median 2,579; 22,761 shards have < 1,000 entries (they must be
  grouped, ~100 per module, to amortize the ~10 s module start-up).

## What B needs (not built)

Global dedup of the 2.66e9 shard entries by (canonical poset, claim) and references by content: the checker of a
part at claim level t looks children up in the full level t-1 table (binary search, verified). Memory per process
= the previous level's table: about 15% of entries in the largest level (K = 14 histogram), ~1.75e8 entries ×
52 bytes ≈ 9 GB, plus the part. Soundness = `split_sound_ext` per level with the previous level's facts as
external facts. Generation: 1.6 TB of shard output, deduplicated and sorted per level.

## The lever that would make A fit

All-pairs counting: one forward/backward DP over the downsets of an entry's poset gives e(P + a<b) for all pairs
(T4's `count_pairs`), instead of one count per `C` item (~60 per entry). Projected ~5x fewer counting steps, so
A ≈ 1,500–2,000 CPU-h. Needs a kernel proof of the decomposition by the position of a (not done).

## Reproduce

```
cd tools/shard && g++ -O2 -std=c++17 -o gshard gshard.cpp
python3 measure.py 17 48 12 700000 20 140 /tmp/m17.json      # the plan (45 min on 140 cores); or: xz -dk ../../certs/g17sh/plan.json.xz
python3 rehash.py /tmp/m17.json && ./dedup                    # duplication count (20 GB scratch)
GROUP=100000 python3 genshard.py 17 48 /tmp/m17.json ../.. g17sh '0,0,0,0,0,14000,8400,14800,1b200,8000,8000,14000,12000,10000,10000,0,0|36'
cd ../.. && lake build MM33P3.Data.G17sh.Shards0 MM33P3.Data.G17sh.Shard1U     # shard 1, both counters
python3 tools/shard/measure.py 11 25 2 300 16 16 /tmp/m11.json  # K = 11 end-to-end (data already in certs/g11sh)
lake build MM33P3.Data.G11sh.Main
```
