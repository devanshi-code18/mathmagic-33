# Referee report: Q1 milestone 1 (e = 1 reduction)

Source: bundle 1175521415409681, notes/Q1_NOTES.md section 3. Own code only (Python): fjcheck.py (Ford–Johnson tree, deletion depths via two-chain interleavings, F per leaf) and e1sim.py (end-to-end simulation of the e = 1 strategy against every single-lie adversary).

## Verdict: SOUND

Statement: run a noiseless sorting tree T that never queries an implied pair, reaching leaf λ (ℓ games, order π, direct pairs P). Re-query the d = K−1 adjacent pairs of π in decreasing order of h_c = H(P minus cut c). At the first disagreement (rank j, 0-indexed) sort ext(P minus cut c) noiselessly. Bound: N_K(1) ≤ max_λ [ℓ(λ) + K + F(λ)], F = max_j (h_(j) + j − d) ≥ 0.

Proof check:
- Consistency: T never asks an implied pair, so every answer sequence, including one with a lie, reaches a leaf whose order π is consistent with all answers. Adjacent pairs of π are directly compared, since nothing lies between them.
- No disagreement: every order other than π reverses some adjacent pair of π, which has two agreeing answers, so it would need 2 lies. Output π is correct. Cost ℓ + d ≤ ℓ + K + F.
- Disagreement at rank j on cut c: one of the two answers on c is the lie, so every other answer is truthful. Hence the truth is in ext(P minus c), and the earlier agreeing re-queries add no information. The remaining h_(j) games are noiseless. Cost ℓ + (j+1) + h_(j) = ℓ + K + (h_(j) + j − d) ≤ ℓ + K + F.
- Sorting h in decreasing order minimises max_j (h_(j) + j) (rearrangement), so F is the right quantity.
- Corollary: if some T of depth S(K) has F(λ) ≤ S(K) − ℓ(λ) at every leaf, then N_K(1) ≤ K + S(K). The universal lower bound N_K(e) ≥ Ke + S(K) (refereed SOUND earlier; Lean liar_lower) gives equality.
- Caveat (stated in the notes, worth keeping in the paper): "any noiseless sorting tree" must mean one that never queries an implied pair. Otherwise a lie can produce an inconsistent branch. Optimal trees can always be pruned to this form, and Ford–Johnson has it.

## Independent check: Ford–Johnson has robust leaves for K = 3..10

Merge insertion with pairing (1,2), (3,4), …, recursive sort of the winners, Jacobsthal insertion order (3,2), (5,4), (11..6), …, odd element inserted into the whole chain. Two binary-search probe conventions were tested: floor and ceil midpoint. Every leaf (= every input permutation) was enumerated; h_c was computed exactly as an optimal merge depth over interleavings. Sanity check: merge numbers M(1,9)=4, M(2,2)=3, M(2,3)=4, M(3,3)=5, M(4,4)=7, M(5,5)=9, M(2,8)=6.

| K | leaves | depths ℓ (count) | F distribution, floor / ceil | max(ℓ + F) | violations of F ≤ S − ℓ |
|---|---|---|---|---|---|
| 4 | 24 | 4:8, 5:16 | 0:24 / 0:16, 1:8 | 5 = S | 0 / 0 |
| 5 | 120 | 6:8, 7:112 | 0:112, 1:8 / 0:120 | 7 = S | 0 / 0 |
| 6 | 720 | 8:16, 9:256, 10:448 | all 0 / all 0 | 10 = S | 0 / 0 |
| 7 | 5,040 | 10:16, 11:352, 12:1984, 13:2688 | 0:4992, 1:48 / 0:5008, 1:32 | 13 = S | 0 / 0 |
| 8 | 40,320 | 13:128, 14:2816, 15:15872, 16:21504 | all 0 / 0:40064, 1:256 | 16 = S | 0 / 0 |
| 9 | 362,880 | 16:128, 17:9984, 18:130560, 19:222208 | 0:362496, 1:384 / all 0 | 19 = S | 0 / 0 |
| 10 | 3,628,800 | 19:256, 20:23040, 21:494592, 22:3110912 | all 0 / all 0 | 22 = S | 0 / 0 |

(K = 3 also holds: F = 1 only at the two depth-2 leaves.) At K = 10 every one of the 3,628,800 leaves has F = 0 under both conventions, and the depth histogram equals Q1's fj10.log exactly. The leaves with F = 1 (K = 5, 7, 8, 9, depending on convention) all have ℓ + F ≤ S. So robustness holds for both midpoint conventions.

End-to-end simulation of the full e = 1 strategy (Ford–Johnson, then re-queries, then optimal noiseless resort), over every truth and every lie position (or no lie): K = 3..7 floor and K = 6 ceil. 0 wrong outputs, max games = K + S(K) (6, 9, 12, 16, 20), and no run exceeds ℓ + K + F.

## Consequence

N_K(1) = K + S(K) for K = 3..10. In particular N_9(1) = 28 and N_10(1) = 32 (S(9) = 19, S(10) = 22), confirmed by two independent computations (Q1's robust.py and this check).
