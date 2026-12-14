# Q1 (liar sorting for every K): milestone 1

Notation as in notes/exponents_and_liar/LIAR_PROOF.md: K players, d = K-1, L = K(K-1)/2,
N_K(e) = liar number, S(K) = noiseless sorting number. Positive mask P = set of direct
nonzero signs (closure total), cut c = adjacent pair (c-1,c) of the current order,
h_c(P) = H(P minus that pair) = optimal noiseless depth of the remaining extension set.

## 1. LEAN: a uniform upper bound for every K

`MM33LC.General.liar_upper_quadratic : ∀ K e, 2 ≤ K → liarNumber K e ≤ K*e + K*(K-1)/2`
(lean_liar/MM33LC/General.lean; kernel only;
`#print axioms`: [propext, Classical.choice, Quot.sound]).

Proof: a `MaskStrategy.Rules d L` instance for every d with label(m) = |m|. Positive exit:
|m|-1 >= |m| + rank - d since rank <= d-1. Zero state: some adjacent pair i is missing;
query it, and on a reversal use the order `swap i i+1`, which keeps every other pair's
orientation; both children have |m|+1 signs (orient preserves cardinality, `card_orient`).
Limit = number of pairs = L (`card_pair` via `Fintype.card_product_filter_lt`).
First all-K upper bound in Lean (the refereed L - ceil((K-3)/2) is not formalized).

## 2. PROVED: exact criterion for the mask abstraction

For a positive mask P with hard-first priority (cuts sorted by h decreasing, rank j = 0 for
the largest h), put F(P) = max_j (h_(j) + j - d) >= 0. In the certificate graph of
LIAR_PROOF.md (exit drift j-d, zero phase of c games), with G(P) = longest-path label:

- necessary: G(P) + F(P) <= T for every reachable P, if the policy proves the constant T
  (exit through the maximizing cut, then the deepest zero path, c = h).
- sufficient local form: if every zero-phase leaf P' reached after c games from cut w of P
  satisfies F(P') <= F(P) + d - j_w - c (in particular if F(P') <= h_w - c), then
  B <= T - F(P) is an inductive invariant (no longest path needed).

CHECKED (scripts/analyze.py on the shipped K4..K7 certificates): the necessary condition holds
(with equality on many masks); the local form holds at every transition for K = 4, 5; it fails
on 18/15015 (K=6) and 77/636931 (K=7) transitions with the shipped optimal-first zero rule,
2/332090 at K=7 with a corner-first tie rule (scripts/localcheck.py). So the invariant is not
literally inductive with those zero rules; the longest-path certificate is still needed.

The worst certificate path is trivial: max G = S(K) is attained only at initial-sort leaves
(K=6: 81 masks, K=7: 138 masks); every later transition stays at or below.

## 3. PROVED: e = 1 reduces to a property of one noiseless sorting tree

Strategy: run a noiseless sorting tree T (it only queries incomparable pairs, so answers are
always consistent) to a leaf λ (ℓ games, order π, direct pairs P). Re-query the d adjacent
pairs of π in decreasing order of h_c(P). At the first disagreement (rank j, cut c) every
other game is truthful, the truth lies in ext(P minus cut c), and an optimal noiseless sort of
that set takes h_c more games. With no disagreement every other order has 2 lies.

  N_K(1) <= max over leaves λ of T of [ ℓ(λ) + K + F(λ) ],   F(λ) = max_j (h_(j) + j - d).

So N_K(1) = K + S(K) as soon as some optimal T has F(λ) <= S(K) - ℓ(λ) at every leaf
("robust leaves").

CHECKED (one computation so far, scripts/robust.py, exact h via two-chain interleavings): the
Ford-Johnson tree has robust leaves for K = 4..10; at K = 10 every one of the 3,628,800 leaves
has F = 0 (notes/fj10.log). Hence, pending a second independent computation,
  N_9(1) = 28,  N_10(1) = 32   (lower bound: Lean liar_lower with S(9)=19, S(10)=22).
K = 11 is running. Binary insertion leaves are robust too (K <= 10), even with the cruder
linear bound h_c <= q*(c) - p*(c) - 2 (p* = nearest element above c-1 compared with c,
q* = nearest below c compared with c-1): scripts/robust_hat.py, notes/bin_hat10.log.

## 4. Structure of deletion depths (PROVED, elementary)

After deleting cut c from a positive mask, the elements above c-1 and below c stay chains,
so ext(P minus c) is a set of interleavings: the unresolved cross pairs form a Ferrers board
anchored at the corner (c-1,c); h_c is the merge depth of that board, h_c <= K-1 = d always,
and h_c <= q*(c) - p*(c) - 2 (linear merge of the free parts).

Consequence: a label of the form min(|m|, T - H(m)) is valid iff F(m) <= max(0, T - |m|)
for every positive mask m. Masks missing only about K/2 alternate length-2 shortcuts
(i,i+2), i even, have every h_c >= 2, so F >= 1 with |m| = L - O(K): this label shape cannot
beat L - O(K) (the refereed L - ceil((K-3)/2) is essentially its limit). Going below needs
reachability (penalties paid on the way to dense masks), which the finite certificates encode.

## 5. Zero-rule experiments (scripts/game.py, CHECKED for K <= 7)

| initial sort | zero phase | K=5 | K=6 | K=7 |
|---|---|---|---|---|
| Ford-Johnson | optimal, corner tie-break | 7 = S | 10 = S | 13 = S |
| binary insertion | optimal, corner tie-break | 8 | 11 | 14 (= its depth) |
| binary insertion | bubble (adjacent repair) | 8 | 11 | 15 > 14 |

Optimal zero phases matter; the cheap "bubble" repair (the Lean quadratic policy) fails at K = 7.

## Status of the target

N_K(e) = K e + S(K) for every K: not proved. Open pieces: a general robust-leaf lemma for
some optimal sorting family (initial tree and zero phases), or an inductive certificate.

# Milestone 3 (one lie for K = 11, 12; board policy for all e)

## 6. One lie: robust Ford–Johnson leaves up to K = 13 (CHECKED, lean/liar/scripts/q1/shapes2.cpp)

Best-first Ford–Johnson (the convention in MM33LCEval/LiarOneExec.lean): every leaf satisfies
F(λ) <= S(K) - ℓ(λ) for K = 4..13 (K = 13: all 6,227,020,800 leaves, 640 board shapes; K = 12:
479,001,600 leaves, 270 shapes; K = 11: 39,916,800 leaves, 235 shapes). So N_13(1) <= 47 = 13 + S(13)
as well (S(13) = 34 from the literature). The ascending-midpoint convention (scripts/q1/robust.py) is robust
for K <= 11 as well. With the e = 1 reduction this gives N_11(1) = 37, N_12(1) <= 42 (= 12 + S(12)
given Wells' S(12) = 30). Deletion depths are computed as board depths D(λ) (optimal decision
depth for identifying a Ferrers sub-diagram of the board λ by cell queries); they agree with the
interleaving computation of section 3 on every K <= 10 leaf.

## 7. A K-uniform all-e policy: board trees (CHECKED for K <= 8)

The zero phase after an exit at cut c only has to identify a Ferrers sub-diagram of the board
λ_c (section 4), so one table of optimal board trees (indexed by the shape λ, independent of the
rest of the mask) defines the zero phases for every mask; positive phases are min-margin with
hard-first priority by D(λ_c). This is a single policy for every K. Its certificate graph
(scripts/q1/maskgraph3.cpp: initial Ford–Johnson leaves, exit drift j - d, board-tree zero
phases) has maximum label S(K) for K = 5, 6, 7, 8 (K = 8: 1,124,917 masks, 26,127,325 edges,
107 shapes), i.e. it reproves N_K(e) <= K e + S(K) for K <= 8 with fewer masks than the shipped
optimal-first certificates (1,937,327 at K = 8). K = 9: maximum label 19 = S(9) (peak 114,595,320 live masks, 4,371,585,092 edges, 234 board
shapes, 37 CPU-min, scripts/q1/maskgraph3.cpp). So N_9(e) = 9e + 19 for every e is CHECKED by one
computation (Lean has the lower bound and S(9) = 19); a second independent implementation is pending. The local invariant
B <= S - F(P) of section 2 fails on 1/9158 (K=6), 2/391641 (K=7), 16/26127325 (K=8) transitions of this
policy (scripts/q1/maskgraph4.cpp): typically the cheap swap of the bottom pair moves a heavily
compared element down, so other boards grow (F: 0 -> 1) while B stays far below S.

## 8. S(12) = 30 in Lean (section of milestone 4)

Refuting depth 29 for 12 players is small because 12!/2^29 = 0.89: almost every comparison must
split the extension set evenly. Searching with the larger child first and isomorphism reduction
(colour refinement + backtracking) gives 4,106 posets and 7,977 witnesses; the Lean check
(`MM33LC/SortTwelve.lean`) takes about 10 minutes. The same search for 13 players and depth 33
(13!/2^33 = 0.72) is much larger (over 36,000 posets and still running at the time of writing).

## 9. Two lies for nine players in Lean

The board policy of section 7, run end to end against every true order and every set of at most
two lie positions (Lean `liar_nine_two`, 72 chunks), proves N_9(2) = 37. Together with N_9(1) = 28
and the all-e certificate graph (max label 19, section 7) this supports N_9(e) = 9e + 19 for every
e; only e <= 2 are Lean theorems.

## 10. Milestone 6: K = 12 one lie, ten players two lies, second K = 9 all-e computation

- LEAN `liar_twelve_one_eq`: N_12(1) = 42 and S(12) = 30 (upper bound by 132 streaming one-lie
  chunks, lower bound from `liar_lower` and the S(12) >= 30 certificate of section 8).
- LEAN `liar_ten_two`: N_10(2) = 42, by the board policy (section 7) checked against every set of
  at most two lie positions (90 chunks).
- CHECKED: N_9(e) = 9e + 19 for every e. Two independent implementations of the board-policy
  certificate graph agree: scripts/q1/maskgraph3.cpp (first) and scripts/q1/mgverify.cpp (second:
  128-bit masks, free cells from the transitive closure, extension sets enumerated as explicit
  interleavings, zero trees by minimax over pair queries on extension sets, independent
  Ford–Johnson). Both report maximum label 19 = S(9) and the same 4,371,585,092 edges; the second
  settles 154,550,737 masks over all layers (log: notes/liar_all_K/mgverify_K9.log). They also agree
  exactly (masks and edges) for K = 5..8. Lean has N_9(e) for e = 0, 1, 2 only.
