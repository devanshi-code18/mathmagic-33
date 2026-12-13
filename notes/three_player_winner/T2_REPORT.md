# Math Magic #33, target T2: K = 3 winner objective for every N and every p

Notation: q = 1-p, x = rho = p/q > 1, sigma(k) = x^k/(1+x^k). State d = (dAB, dAC, dBC) (net wins), M = |dAB|+|dAC|+|dBC|,
r = games left. R_y = P(y best | data). Leader a, runner-up b, third c: R_a >= R_b >= R_c.
Labels: PROVED (proof here), CHECKED (exact computation, two implementations agree, command given), HEURISTIC (floating point).

## 0. Answer
- The optimal K = 3 winner policy has no finite threshold description: the optimal game changes at infinitely many values of p
  (PROVED), accumulating at p = 2/3, Friedman's p (PROVED); thresholds also approach p = 1 along a family with closed-form
  thresholds (CHECKED k <= 8) and p = 1/2 (CHECKED). M4's listed thresholds are p/q = 5, 4, 3, 2, 3/2, not their square roots (section 6).
- So the complete solution is: (i) reduction to three independent duels (PROVED); (ii) an exact finite algorithm giving, for every N,
  P_W(3,N) as a piecewise polynomial in p with exact algebraic breakpoints and the exact optimal-game set at every state on every
  p-interval (PROVED correct; run for all states with M + r <= 36, verified against an independent exact DP); (iii) exact values at any
  rational p by an O(N^4) recursion (p = 2/3: N <= 300, two implementations); (iv) structure theorems.
- PROVED: one game left (with its tie set), decided states, interchange/inheritance identity, liar-optimality of the high-p piece,
  every extra game strictly helps for every N and p (Theorem 7), final guess and last game are the same for all p >= 2/3 (Theorem 8),
  no threshold above p/q = 2^(r+1) with r games left (Theorem 9; the true maximum grows like 2^r / sqrt(r), CHECKED).
- CHECKED: leader vs runner-up optimal with <= 2 games left; the r = 3 exceptions are exactly the near-cycles; no threshold above
  p = 2/3 with <= 3 games left; the opening; p = 2/3 is a breakpoint of P_W(3,N) for N = 9..36; closed-form threshold families.

## 1. Reduction to independent duels (PROVED)
Lemma 1. For every state, R_y = sigma(d_yz) sigma(d_yw) / (1 - P(cycle)), {z, w} the other two players, where P(cycle) does not depend on y.
Proof. P(s | data) is proportional to x^(S_s/2), S_s = sum over pairs i above j in s of d_ij. Write x^(+-d/2) = sigma(+-d) (x^(d/2)
+ x^(-d/2)); the second factor is the same for both orientations of a pair, so P(s | data) is proportional to the product over
pairs of sigma(d oriented as in s). The two orders with y on top orient yz and yw towards y and the third pair both ways, and
sigma(k) + sigma(-k) = 1. The six transitive orientations exhaust the eight orientations except the two cycles. QED
Corollary 1. P_W(3,N) = (4/3) max E[max_y pi_yz pi_yw]: three independent duels, uniform prior on each orientation, a game
samples one duel (correct with prob. p), pi_e = posterior of duel e (= sigma(d_e)), a cyclic configuration loses.
Corollary 2. In the duel model a game i-j leaves R_z (z the third) unchanged and multiplies R_i, R_j by p/P, q/P if i wins,
q/(1-P), p/(1-P) if j wins, P = p pi_ij + q (1 - pi_ij). (Outcome of i-j is independent of duels zi, zj.)
Consequence used throughout: the controlled dynamics are invariant under every permutation of the three duels and every sign
change of a single duel; only the terminal reward max_y R_y breaks the symmetry.

## 2. Exact algorithms
Recursion (PROVED, standard; M3's form): with x = U/V, F(d,0) = max_y sum_{s: top y} U^((M+S_s)/2) V^((M-S_s)/2),
F(d,r) = max_e [c_+ F(d+e_e, r-1) + c_- F(d-e_e, r-1)], c = 1 if |d_e| grows, UV if it shrinks; P_W(3,N) = F(0,N)/(6(U+V)^N).
F(d,r) does not depend on N, so one run gives every N <= Nmax.
2a. Fixed p: w3fast.cpp (C++, multi-limb integers, overflow checked; build `python3 -m ziglang c++ -O2 -DLIMBS=8 -o w3fast8
  w3fast.cpp`, run `./w3fast8 2 1 300`). O(N^4) time, O(N^3) memory. p = 2/3: fast_2_1_300.txt, N <= 300 (5 min).
  CHECKED: equal to M3's table for all N <= 62; w3.py (Python, canonical-state memo) equal for N <= 40; w3hex.cpp (independent: hexagon
  coordinates, global-N leaf weights, one run per N) equal at N = 7, 12, 30, 62, 100, 150, 200, 250, 300 (hexcheck.sh, hex250.txt, hex300.txt).
2b. All p at once: w3pw.py + pw.py. The same recursion over functions of x on (1, inf) that are piecewise polynomial; a breakpoint
  is an exact algebraic number (irreducible integer polynomial + index of its real root, located by certified arb balls and refined
  until comparisons are decided; no floating point decides anything). max and argmax split each interval at the real roots of the
  pairwise differences and decide signs at a rational point of each sub-interval. Output: F(d,r) and the set of optimal games on every
  open x-interval for every canonical state with M + r <= R. `python3 w3pw.py 36` (62 min, 4.8 GB).
  Correctness: sums, products by x and maxima of continuous piecewise polynomials are computed exactly; the argmax on an open
  interval free of roots of all pairwise differences is constant, so one exact sample decides it.
  CHECKED against 2a/w3.py at random rationals: R = 28: 18000 value checks, 6000 optimal-set checks; R = 32: 14000 value checks,
  4500 optimal-set checks; R = 36: 8000 value checks, 2250 optimal-set checks; 0 mismatches (`verify_pw.py R n`, `verify_arg.py R n 150`); every threshold of section 6 re-checked just below/above (and tie at the point
  when rational) by the rational DP (`verify_thr.py`).
  Files: mainline_pieces_R36.txt (P_W(3,N) for N <= 36 as exact pieces), atlas_R36.txt (optimal games at every canonical state
  with M + r <= 36, every x-interval). At a breakpoint the optimal set contains the union of the neighbouring sets.

## 3. Theorems on the policy (PROVED)
Theorem 2 (one game left; M3's lemma with its tie set). If p R_b <= q R_a, every game is optimal (value R_a). Otherwise the
optimal value is p(R_a + R_b), attained by a-b, and if R_b > R_c by a-b only.
Proof. Any game is worth >= R_a (guess a). M3: a game worth more than R_a is worth <= p(R_y + R_y') for its two guessed players, and
a-b attains max(R_a, p(R_a+R_b)). For a-c: value <= pR_a + max(qR_a, R_b(q pi + p(1-pi)), pR_c) < p(R_a+R_b) since pi = pi_ac in (0,1),
R_c < R_b and qR_a < pR_b. For b-c: if a is guessed on both sides the value is R_a; if on one side, that side gives < pR_a (a's mass is
split by pi_bc in (0,1)) and the other <= pR_b. QED
Theorem 3 (decided states). Let a be a leader at d. With r games left V(d,r) = R_a(d) iff R_a(d') >= R_y(d') for all y and all
d' = d + delta with sum|delta_e| <= r, sum|delta_e| = r mod 2; then every game is optimal. It suffices to check
d' = (dab - i, dac - j, dbc + k) against b and (dab - i, dac - j, dbc - k) against c for i + j + k = r (i, j, k >= 0).
Proof. E[max_y R_y(final)] >= E[R_a(final)] = R_a(d) (martingale), with equality iff a is a leader at every leaf; the reachable
endpoints after exactly r games are exactly the d + delta above (spare games cancel in pairs); R_a is increasing in dab, dac and R_b
decreasing in dab, increasing in dbc, R_c decreasing in dac and dbc, so the extreme endpoints suffice. QED
Theorem 4 (infinitely many thresholds, accumulating at p = 2/3). At "A has beaten B k times, nothing else" (d = (k,0,0)), k >= 3,
with one game left, every game is optimal for x <= theta_k and only A-C for x > theta_k, where theta_k is the unique root in (1,2) of
x^(k-1) = x^(k-2) + ... + x + 1 (golden ratio, tribonacci, tetranacci, ...); theta_k increases to 2.
Proof. R_A = sigma(k)/2, R_C = 1/4, R_B = sigma(-k)/2 (Lemma 1, normalisation dropped), so R_C > R_B and Theorem 2 applies:
p R_C > q R_A iff x/4 > sigma(k)/2 iff x^k - 2x^(k-1) + 1 > 0 = (x-1)(x^(k-1) - x^(k-2) - ... - 1). The second factor is negative at
x = 1 for k >= 3, positive at 2, has one sign change (Descartes); theta_k = 2 - theta_k^(1-k), so theta_k increases to 2. QED
Lemma 5 (interchange identity). For games e, f at state t with r >= 2 games left,
V_e(t) - V_f(t) = sum_{u child of e} P(u) Loss_f(u) - sum_{u child of f} P(u) Loss_e(u), Loss_g(u) = V(u) - V_g(u) >= 0.
Proof. "e then f" and "f then e" reach the same four grandchildren with the same probabilities; V_e(t) = sum_u P(u)(V_f(u) + Loss_f(u))
and V_f(t) = sum_u P(u)(V_e(u) + Loss_e(u)). QED
Corollary 5 (inheritance). If e is optimal in both children of f, then V_e(t) >= V_f(t), with equality iff f is optimal in both
children of e. Hence when a game e is optimal at t for all p, the p-thresholds at which another game joins the optimal set at t are
thresholds of the children of e. Examples (section 6): "A beat B" at r inherits from "A beat B and C" at r-1 (A-C always optimal);
chain A>B>C at r inherits from "A beat B twice, B beat C" at r-1 (A-B always optimal).

Proposition 6 (high-p piece; PROVED using Ravikumar-Ganesan-Lakshmanan). Write P_W(3,N) = (1/6) sum_j a_j p^(N-j) q^j on the
piece next to p = 1. Then a_j = 6 C(N,j) exactly for j <= floor((N-2)/3) and a_j < 6 C(N,j) for j = floor((N-2)/3) + 1.
Proof. For every strategy and order s, the leaves with j upsets for s are C(N,j) in number (bijection with upset patterns), so
a_j = 6 C(N,j) iff every result sequence with j upsets of the true order is decoded correctly. On the piece next to p = 1 the optimal
polynomial maximises (a_0, a_1, ...) lexicographically (q -> 0), and finding the maximum of 3 against e lies needs and admits exactly
3e + 2 comparisons. QED  CHECKED: on the piece next to p = 1/2 the same index is smaller (6 instead of 8 at N = 26..28), so the optimal
policy near p = 1/2 does not correct all floor((N-2)/3) upsets.
CHECKED (N <= 32), first error term next to p = 1, e = floor((N-2)/3): 1 - P_W(3,N) = (c_N/6) q^(e+1) + O(q^(e+2)) with
c_N = 4 for N = 3e+4 (N >= 4); c_N = 4N+4 for N = 3e+3 (N >= 9); c_N = 18e^2 + 30e + 20 for N = 3e+2 (N >= 14).

Theorem 7 (every game counts; PROVED). For every N >= 0 and p in (1/2,1): P_W(3,N+1) > P_W(3,N). (False for K = 2.)
Proof. Let S be the set of states whose duels, oriented along one of the two 3-cycles (A>B>C>A or its reverse), have margins
m1, m2, m3 >= 0 (a duel at 0 counts as margin 0 in either orientation) with max m - min m <= 1. (0,0,0) is in S.
(i) S is closed under play: whatever game is chosen, take the result that lowers the margin of that duel if it is the strict maximum,
and otherwise the result that raises it in the cycle direction; the margins stay in {k, k+1}.
(ii) Every state of S has p R_2 > q R_1. With m_i = k + e_i, e_i in {0,1}, cycle A>B (m1), B>C (m2), C>A (m3):
R_A, R_B, R_C are proportional to x^e1 (1 + x^(k+e2)), x^e2 (1 + x^(k+e3)), x^e3 (1 + x^(k+e1)). Up to rotation e = (0,0,0) or (1,1,1):
three equal values; e = (1,0,0): largest x + x^(k+1), second 1 + x^(k+1), and x(1 + x^(k+1)) > x + x^(k+1); e = (1,1,0): largest
x + x^(k+2), second x + x^(k+1), and x(x + x^(k+1)) > x + x^(k+2).
Given an optimal N-game strategy, follow at each game the result of (i): the leaf reached (positive probability) lies in S, where
the strategy guesses with success R_1 while one more game (leader vs runner-up) gives p(R_1 + R_2) > R_1 (Theorem 2). QED
CHECKED: the same certificate found by search (monocert.py 3: greatest closed subset of the states with x R_2 > R_1 for all x > 1,
|d| <= 3, contains the start; its 10 classes are exactly these near-balanced cycles); and F(0,N+1) - (1+x) F(0,N) > 0 on all of
(1, inf) for N <= 35 (monotone.py 36).

Theorem 8 (p >= 2/3: guess and last game do not depend on p; PROVED). Write Z_y = x^alpha_y + x^beta_y (alpha_y >= beta_y), the two
orders with y on top, in the units of section 2 (alpha_y = (M + S)/2 for the larger of the two S-values, beta_y for the smaller).
For all x = p/q >= 2: (a) Z_y > Z_w iff (alpha_y, beta_y) > (alpha_w, beta_w) lexicographically; so the optimal final guess is the player
whose best consistent order has the fewest upsets, ties broken by its other order, for every p >= 2/3. (b) With one game left the set of
optimal games is the same for every p >= 2/3. Both fail below 2/3: the thresholds of Theorem 4 (and of the guess, e.g. 2x^s against
x^(s+1) + x^(s+1-k)) accumulate at x = 2 from below.
Proof. If alpha > alpha': x^alpha + x^beta > x^alpha >= 2 x^(alpha-1) >= 2 x^alpha' >= x^alpha' + x^beta'. If alpha = alpha', compare beta, beta'.
This gives (a). By Theorem 2 the optimal set with one game left is decided by comparisons among Z_a, Z_b, Z_c and of x Z_b with Z_a;
x Z_b = x^(alpha_b+1) + x^(beta_b+1) is again a sum of two monomials, so each comparison has the same outcome for all x >= 2. QED
CHECKED: every breakpoint of the optimal guess and of the optimal last game, over all states with M + r <= 32, is below 2 (max 1.99999999907).

Theorem 9 (no threshold above x = 2^(r+1); PROVED). For every state, the optimal guess (r = 0) and the set of optimal games (r >= 1)
are the same for all x = p/q > 2^(r+1). In particular P_W(3,N) is one polynomial for p/q > 2^(N+1) (the liar-optimal one, Prop 6).
Proof. F(d,r) is a sum over 2^r leaves of a sum of two monomials: a polynomial with nonnegative integer coefficients summing to 2^(r+1).
Induction on r: for r = 0 use Theorem 8(a). For r >= 1 and x > 2^(r+1), the children's F(., r-1) are fixed polynomials (induction,
2^r < 2^(r+1)), so each candidate V_e = c_+ F(d+e) + c_- F(d-e) is a fixed polynomial with coefficient sum 2^(r+1). If V_e != V_f, let m
be the largest exponent where their coefficients differ, larger for V_e; then V_e - V_f >= x^m - 2^(r+1) x^(m-1) > 0. So every
comparison, hence the optimal set and F(d,r), is constant on (2^(r+1), inf). QED
The order 2^r is right up to a polynomial factor: the CHECKED family below has threshold ~ C(r-1, r/2) at r = 2k+6.

## 4. Structure, CHECKED (all canonical states with M + r <= 28 unless stated, all p; l2test.py, argshow.py)
- r <= 2: leader vs runner-up is always optimal (every state with M + r <= 36, every p; and every labelled state with M <= 118 at
  23 values of p/q from 11/10 to 100, `l2big.sh U V 120`). (Fails for continuous posteriors: the lattice x^Z matters;
  `r2cont.py` finds counterexamples for arbitrary (pi_AB, pi_AC, pi_BC).)
- Share of canonical states (M + r <= 28) whose optimal set changes with p: 25% at r = 1, 29% at r = 2..4, 16% at r = 10, 27% at
  r = 20; 1545, 1364, 1198 thresholds in total at r = 1, 2, 3.
- Largest threshold with r games left (all states with M + r <= 32; r <= 3 also M + r <= 36): below 2 for r <= 3 (sup 2, Theorem 4), so with at most three games
  left the optimal game does not depend on p for p >= 2/3; r = 4..12: 3, 5, 9.42, 14.28, 34.41, 55.36, 125.44, 209.40, 461.45, all at
  states (m, 0, 1) (odd r: roots of x^2-14x-4, x^3-55x^2-20x-5, x^4-209x^3-83x^2-27x-6, same binomial pattern).
- Leader vs runner-up fails on a growing share of (state, p-interval) pairs: 1% at r = 4, 20% at r = 11, 31% at r = 20.
- r = 3: the only states where leader vs runner-up is not optimal are the near-cycles (k+1, 1-k, k), k >= 0 (A>B by k+1, B>C by k,
  C>A by k-1; k = 0 is "A beat B and C"): there B-C is the unique optimal game for every p (M + r <= 36: k <= 11; at the 23 grid values of p the exceptions for M <= 117 are
  exactly the near-cycles, 237 = 3 + 39*6 labelled states).
- Opening: game 1 arbitrary (symmetry). After A beat B: A-C is optimal for every p and every r <= 35 (and r <= 118 at 21 grid
  values of p, `w3fast12`); the second optimal game is B-C below and the rematch A-B above the threshold of "A beat B and C" with
  r-1 left. After A beat B and C: B-C below, A plays again above (thresholds section 6). In the chain A>B>C, A-B is always optimal (r <= 34).
- Top-threshold family: at d = (k+3, 0, 1) with r = 2k+6, A-C is optimal for x < theta_k and B-C for x > theta_k, where theta_k is the
  root > 1 of Q_k(x) = x^(k+2) - sum_{j=1}^{k+1} (C(k+4+j, j+1) - 1) x^j - (k+4), and V_AC - V_BC = -x^(k+4) (x-1) Q_k(x)
  (unnormalised F) exactly for x > beta_k, beta_k = 2, 3.58, 7.14, 14.17, 27.84, 54.51, 106.67, 208.91 (k = 0..7; beta_k < theta_k; k <= 7 from the M + r <= 32 atlas). CHECKED k = 0..8: theta_k = 9.42, 34.41, 125.44, 461.45, 1715.46, 6434.47,
  24309.47, 92377.47, 352715.48 (theta_k ~ C(2k+5, k+2)). These are the largest breakpoints of P_W(3,N) for N = 12+5k (k <= 4). HYPOTHESIS: all k.
  Companion family: at the near-cycles (k+4+j, -1-j, 2+j), j >= 0, with r = 2k+6, the optimal game switches from A-C to B-C (for all larger p) at the root of
  the same polynomial with constant term -(k+3) instead of -(k+4), independently of j (CHECKED k <= 5, all j in range). For k = 4 the two
  thresholds agree to 13 digits (1715.461212308...).
- Main line P_W(3,N): number of polynomial pieces on p in (1/2,1): 1 for N <= 6; 3, 2, 5, 4, 9, 8, 16, 19, 32, 31, 50, 54, 72, 89,
  110, 136, 168, 208, 248, 287, 341, 385, 461, 528, 589, 713, 754, 901, 976, 1143 for N = 7..36; smallest breakpoint 1.0028, largest
  1715.46 (N = 32, 34, 36); breakpoint degrees up to 13. Breakpoint sets grow by inclusion: bps(N) contains bps(N-2) for all N <= 36.
- The thresholds theta_k of Theorem 4 are breakpoints of the main-line value P_W(3,N) itself: golden ratio from N = 8 (even) /
  13 (all), tribonacci from N = 11/17, theta_5 from N = 20/22, theta_6 from N = 23, theta_7 from N = 24/26, theta_8 at N = 27.
  So p = 2/3 is an accumulation point of breakpoints of P_W(3,N) as N grows (CHECKED k <= 8, N <= 28).
- Opening at p = 2/3 (exact, w3fast12 at x = 2, all N <= 121): game 1 arbitrary. After A beat B (r = N-1 left): A-C always
  optimal (alone at r = 1), A-B also for odd 3 <= r <= 11, B-C also for even r and all r >= 12. After A beat B and C: all games at
  r = 1, A-B/A-C for even r <= 10, B-C alone for odd r >= 3 and all r >= 11. Chain A>B>C: A-B always (alone at r = 1), A-C also for
  odd 3 <= r <= 7, B-C also for even r and all r >= 7.

## 5. Values
P_W(3,N) at p = 2/3 for N <= 300: values_W_K3_p23_N300.tsv (exact fractions). For general p and N <= 36:
mainline_pieces_R36.txt. Example: N = 7: (1/6)(1+x)^-7 times
 8x^3+82x^4+118x^5+42x^6+6x^7 (x <= 3), 14x^3+74x^4+120x^5+42x^6+6x^7 (3 <= x <= 5), 24x^3+62x^4+122x^5+42x^6+6x^7 (x >= 5).

Main-line breakpoints in p (exact): N = 7: p = 3/4, 5/6. N = 8: p = 0.618 (x^2 = x+1). N = 9: p = 2/3, 3/4, 4/5, 5/6.
N = 10: 0.618, 2/3, 0.775 (x^2-2x-5). N = 11: 0.570 (x^3 = x+1), 0.642, 0.648 (tribonacci), 2/3, 3/4, 0.789, 4/5, 5/6.
N = 12: 0.533, 0.618, 0.644, 2/3, 0.762, 0.775, 0.904. p = 2/3 itself is a breakpoint of P_W(3,N) for every N in 9..36.

## 6. The checked thresholds, exact (x = p/q; CHECKED, verify_thr.py)
| state | r | optimal games | 
|---|---|---|
| A beat B | 6, 8, 10, 12 | A-C always; with B-C for x < 5, 4, root of 9x^2-34x+1 (3.7481), root of x^2+59x-227 (3.6248); with A-B above |
| A beat B and C | 5, 7, 9, 11, 13 | B-C for x < 5, 4, 3.7481, 3.6248, 3.5331 (11x^3+173x^2-744x-16); A-B/A-C above |
| chain A>B>C | 5, 7, 9 | A-B always; with A-C for x < 3, 2, 1.7927 (x^3-14x^2+23x-2); with B-C above |
| A beat B twice, C once | 4, 6, 8 | A-B for x < 3/2, 2; A-C above. r = 8: B-C < 8/7 < A-B < 33/14 < A-C |
| A beat B twice, B beat C | 4, 6, 8 | A-C for x < 3, 2, 1.7927; B-C above |
At every rational threshold all games of both sides tie exactly (e.g. all three games at x = 5, r = 5).
M4's values sqrt5, 2, sqrt3, sqrt2, sqrt(3/2) are the square roots of these: M4's wthresh.py weights orders by rho^S instead of
(p/q)^(S/2). Friedman's p = 2/3 (x = 2) is itself a threshold (chain A>B>C, r = 7; and the accumulation point of Theorem 4).
The "A beat B and C" threshold keeps falling with r: in (2.25, 2.375) for r = 101..118 (exact, w3fast12 at grid points);
HEURISTIC (long double DP to N = 400, w3float.cpp): it crosses 2.25, 2.2, 2.15, 2.1, 2.05 at r = 147, 176, 214, 271, 360 and stays
above 2 for r <= 398; nearly linear in 1/r, extrapolating to a limit near 1.9, i.e. at p = 2/3 the third game after "A beat B and C"
would switch from B-C to A playing again near N = 500 (extrapolation only).

## 7. Not proved
Theorem-level statements of section 4 for all states (r <= 2, r = 3 family, the opening, the top family for all k), and the limit of
the "A beat B and C" threshold as r -> infinity (numerically below 2.375 at r = 118, still decreasing).
