<p align="center">
  <img src="docs/img/hero.gif" alt="A 3-player tournament played with the optimal rule: the probability of each of the six possible rankings after each game" width="100%">
</p>

# Optimal noisy tournaments: Math Magic problem #33

Paper: [paper/optimal_noisy_tournaments.pdf](paper/optimal_noisy_tournaments.pdf). Every result below is a theorem checked in the Lean 4 proof assistant.

## The problem

Erich Friedman's Math Magic problem for February 2020 ([original page](https://erich-friedman.github.io/mathmagic/0220.html), #33 on his list of unsolved problems):

> K players have a strict order of skill. In every game the better player wins with probability 2/3. You may schedule N games one at a time, choosing each pairing after seeing the earlier results. At the end you must name the full ranking (or just the best player). **Which tournament gives the best chance of being right?**

Friedman's page listed the best values people had found by search for small cases (ranking up to 6 players and 7 games; best player up to 7 players and 12 games). None was proved optimal, and there was no general answer.

## What we proved

1. **Friedman's tables are optimal.** All 118 entries are the exact optimum over every possible adaptive tournament, each with an explicit optimal schedule. Verified values go far beyond his tables (for example, 3-player ranking up to 100 games).
2. **Three players: solved completely.** The rule: always play the game that separates your current most likely ranking from its closest rival, and at the end guess the most likely ranking. This is optimal for every number of games and every win probability p > 1/2. With 9 games at p = 2/3 it is right 29792/59049 ≈ 50.5% of the time, and no tournament does better.
3. **Any number of players: the exact optimum and its ceiling.** For any K, N and p, the optimal tournament is computed exactly by a dynamic program that is proved correct. A ranking can never be right more often than (2p)^N / K!, and that ceiling is reached exactly while N ≤ g(K), the largest number of games that never pair two players already ordered by earlier results (g = 1, 2, 4, 6, 9, 11, 14, 18, 21, 24, 28, 31, 35, 39, 43, 47 for K = 2 to 17).
4. **How fast the error disappears.** For every K and p, the best possible error shrinks like e^(−N·C) with C = −ln(p^(1/K) q^(1−1/K) + p^(1−1/K) q^(1/K)), q = 1 − p, both for the full ranking and for the best player. Simple rules that ignore N and p reach this rate.
5. **When results can be faked.** If an adversary may flip up to e results, ranking K players needs exactly K·e + S(K) games for K = 3 to 8, where S(K) is the fewest comparisons needed to sort K items, and at least that many for every K (and at most K·e + K(K−1)/2).
6. **Two players.** Best of N, with ties split, is optimal for every N and p.

<p align="center"><img src="docs/img/rule.png" alt="The six rankings of three players form a hexagon; each game cuts it in two; the optimal rule plays the game that separates the two most likely rankings" width="90%"></p>

## Why this counts as solved

Friedman asked which tournament maximizes the chance of being correct.
- For every case he tabulated, the answer is now proved, not just found.
- For three players there is one simple rule that is optimal for every N and p.
- For any number of players, the optimal tournament is given by an algorithm proved correct, and its rate of improvement is known exactly.

## What is still open

- A simple optimal rule for four or more players. For four and five players we proved that no single schedule is optimal for every p: no 4-player schedule of 20 games, and no 5-player schedule of 16 games, is optimal at both p = 2/3 and p = 9/10 (Lean, compiled evaluation).
- Whether log₂ K! − g(K) stays bounded as K grows.

## How the results are checked

Lean 4 v4.36.0 with Mathlib (commit fc4f59e). Kernel-checked proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Large finite checks (the tables, the values of g, the sorting certificates for 5 to 8 players) are evaluated by compiled code (`native_decide`) and marked † in the paper; the checkers they run are themselves proved correct by the kernel.

## Repository

| Directory | Contents |
|---|---|
| `paper/` | the paper (PDF and LaTeX source), figures, Friedman-style HTML table, explainer video |
| `lean/tables` | model, dynamic-programming and volume-bound theorems, Friedman's tables, optimal strategies, extended tables, four- and five-player p-dependence and uniformity, min-margin counterexamples, locality lemma |
| `lean/bounds` | two players, the ceiling and g(K), knockout, last game, poset theory for g (ordinal sums, insertion bounds, 0 ≤ log₂K! − g(K) ≤ Σ frac(log₂ i)), g(14) = 35, g(15) = 39, g(16) = 43, g(17) = 47 (sharded certificate, 53,714 shards), pairing-first lemma k + g(k) + f(Y_k + A_m) ≤ g(2k+m) |
| `lean/liar` | sorting when results can be flipped (exact for K = 3..8; one lie: N_9(1) = 28, N_10(1) = 32, N_11(1) = 37, N_12(1) = 42; two lies: N_9(2) = 37, N_10(2) = 42; K·e + S(K) ≤ N_K(e) ≤ K·e + K(K−1)/2 for every K) |
| `lean/three_players` | three-player ranking and best-player theorems, ranking error Θ(N·F^N) |
| `lean/three_player_winner` | three-player best player: independent-duel reduction, switch points accumulating at p = 2/3, high-p results, best of 3 against e lies in 3e+2 games, p = 2/3 a breakpoint for N = 9..62, no finite threshold description below 2/3 |
| `lean/exponents` | error-rate bounds and limits for every K |
| `computation/` | exact solvers, an independent verifier, bounds beyond exact search, the g(K) search |
| `notes/` | theory notes and referee reports (not part of the paper) |

From the repository root, run `bash lean/<project>/reproduce.sh` with the pinned Lean toolchain available (for example, via [elan](https://github.com/leanprover/elan)). Each `THEOREMS.md` identifies the corresponding Lean declarations and axiom audit.

For a build without the audit, enter `lean/<project>` and run `lake exe cache get && lake build`. There are three exceptions:

- **`liar`:** Run `bash prepare.sh` before `lake build`. It uses `zstd` to unpack and verify the bundled eight-player certificate. The full check takes about 13 minutes on the verification worker.
- **`bounds`:** Use `bash reproduce.sh` for the full build. It needs a C++17 compiler, Python 3, and at least 16 GB of free disk. It generates the untracked certificates and checks the large modules in batches; lower `JOBS` if memory is limited. Use `bash prepare.sh` if you only want to generate the certificates before a manual build, or `bash reproduce.sh --core-only` for the poset proofs, the bundled 11-player regression, and their axiom snapshot without generating the large inputs.
- **`tables`:** Plain `lake build` builds the core library only. Use `bash reproduce.sh` for all table modules, strategies, and both axiom reports. The largest checks are documented at about 16 GB peak resident memory; run them sequentially as the script does.

A full rebuild of all six projects from a fresh clone, with every axiom record compared, is recorded in [notes/reproducibility.md](notes/reproducibility.md).
