# Referee verdict: band poset B(n,2) (Q2_NOTES.md §3, commit f0e980d)

Independent hostile referee, 2026-12-13. **Verdict: SOUND.**

## Recursion for f: SOUND

The setup: B(n,2) is the poset on 0 < … < n−1 with i < j whenever j − i ≥ 2.

**The only non-redundant games are i vs i+1.** Every other pair is already comparable.

**Answer i < i+1.**
- Every a ≤ i lies below every b ≥ i+1: the pair (i, i+1) is the new relation, and every other pair has b − a ≥ 2.
- So the result is the ordinal sum B(i+1) ⊕ B(n−i−1).

**Answer i+1 < i.**
- Chains: i−1 < i+1 < i < i+2.
- Every a ≤ i−1 lies below i+1 (directly, or since i−1 < i+1), and then below i.
- i lies below every b ≥ i+2.
- Inside {0..i−1} and inside {i+2..n−1}, the band structure is unchanged.
- So the result is B(i) ⊕ C₂ ⊕ B(n−i−2), as the note says.

**The recursion is exact.**
- T4 (succ_le_fR_iff) gives f(P) = 1 + max over games of min(f(child₁), f(child₂)).
- Theorem A (fR_osum) is additive over ordinal sums whose pieces have linear extensions, and f(C₂) = 0.
- Base cases: f(B(0)) = f(B(1)) = 0.

**⌊n/2⌋ solves the recursion.** Write a = i+1. The two branches give
- first = ⌊a/2⌋ + ⌊(n−a)/2⌋,
- second = ⌊(a−1)/2⌋ + ⌊(n−a−1)/2⌋.

Two facts settle it:
- **Upper bound, for every i:** second ≤ ⌊(n−2)/2⌋ = ⌊n/2⌋ − 1. So f ≤ ⌊n/2⌋.
- **Attained, for i even (a odd):** second = (a−1)/2 + ⌊(n−a−1)/2⌋ = ⌊(n−2)/2⌋ exactly, and first ≥ second.

Wording nit:
- The note says "odd i gives at most ⌊n/2⌋ − 1 on one side". In fact every i gives at most ⌊n/2⌋ − 1 on the second side, which is what the upper bound needs.
- For odd n, odd i also attains ⌊n/2⌋ (first = (n−1)/2, second = (n−3)/2).
- The proof is not affected.

## e = F_{n+1}: SOUND (the note states it without proof; it is one line)
- The minimal elements are 0 and 1.
- If 0 comes first, the rest is B(n−1).
- If 1 comes first, 0 is then the only minimal element, so it comes next, and the rest is B(n−2).
- So e(n) = e(n−1) + e(n−2), with e(0) = e(1) = 1.

## Asymptotics: SOUND
- λ = log₂ F_{n+1} − ⌊n/2⌋ = (log₂ φ − 1/2)·n + O(1) = 0.19424·n + O(1).
- At n = 14, λ/n is still 0.161, because of the −log₂√5 constant.

## Independent computation: CHECKED
My own C++ solver (exact T4 recursion with memoization; linear extensions counted by a DP over down-sets) gives, for n = 1..14:
- e = 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, which is F_{n+1};
- f = 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, which is ⌊n/2⌋.

**Side check on B(n,3).** For n = 6, 8, …, 16:
- λ = 0.833, 1.066, 1.328, 1.579, 1.832, 2.085;
- f = n − 1 in each case.

The note's values 0.83 at n = 6 and 1.07 at n = 8 match. I did not reach n = 18 (2.34).

Note: this is a pure poset-theoretic statement. It does not bear on δ(K) directly; the note's "moral" is heuristic, not a claim.
