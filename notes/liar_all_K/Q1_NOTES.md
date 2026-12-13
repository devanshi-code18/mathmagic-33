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
