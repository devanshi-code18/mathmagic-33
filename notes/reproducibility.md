# Reproducibility check

A fresh clone of this repository was rebuilt project by project with each project's `reproduce*.sh`, and every `#print axioms` record was compared with the committed axiom files. All builds and all comparisons passed.

| Project | Result | Wall time | Peak RSS (one process) | Axiom records matched |
|---|---|---|---|---|
| `lean/tables` | rc 0 | 3 h 46 min | 28.7 GiB | 783 |
| `lean/bounds` | rc 0 | 6 h 07 min, plus 20 min certificate generation | 7.9 GiB | 52 |
| `lean/liar` | rc 0 | 13 min | 8.0 GiB | 99 |
| `lean/three_players` | rc 0 | 5 min | 11.8 GiB | 65 |
| `lean/three_player_winner` | rc 0 | 10 min | 11.8 GiB | 67 |
| `lean/exponents` | rc 0 | 1.5 min | 6.7 GiB | 74 |

Later additions were checked incrementally on the same base:

| Addition | Result | Wall time | Peak RSS | Records matched |
|---|---|---|---|---|
| `lean/tables` P4 cells | rc 0 | 11 min | 7.2 GiB | 193 |
| `lean/bounds` Q2 core | rc 0 | 14 s | 6.5 GiB | 15 |
| `lean/liar` one lie, K = 9, 10, 11 | rc 0 | 1 h 13 min | 6.6 GiB | 6 |
| `lean/three_players` MM33Q3 | rc 0 | 2 min | 7.2 GiB | 16 |

Notes:

- `lean/bounds` needs its certificates generated first (`prepare.sh`); the large refutation certificates for g(13) and g(16) are not committed.
- The heaviest modules (the largest table batches, the g(16) split refutation, the one-lie chunks for K = 12 and the two-lie chunks for K = 10) need tens of CPU-hours; their scripts take a parallelism setting. Budget about 0.7 GB of memory per parallel Lean evaluation.
- Times are for a 32 GiB, many-core Linux machine.
