# SUMMARY (M4)
PROVED: (1) K=2 exact optimum, all p. (2) P_R(K,N) <= (2p)^N/K!, equality iff N <= g(K) (g = max-min depth of a
non-redundant sorting tree; 2^g <= K!; g >= sum floor(log2 i)). (3) P_W(2m,N) >= p P_W(m,N-m). (4) Error exponent lower bound
C_{1/K}(p) = -log(p^(1/K) q^(1-1/K) + p^(1-1/K) q^(1/K)) for every K, R and W. (5) K=3 R: the min-margin policy is optimal for
every N, p and state (Thm 6), so the optimum is one p-independent polynomial; it is also optimal in the relaxed 4-split model
(Thm 6', computer-verified lemma), so the simple "D-process" generates c_N(j). (6) K=3 R zero-loss threshold: exactly
j <= (N-3)/3 upsets are always corrected; ranking 3 players against e upsets needs exactly 3e+3 games (Thm 4, 4').
(7) Every game has strictly positive value at K=3 R (V(N+1) > V(N)).
PROVED (8): K=3 R and W error exponent is exactly C_{1/3}(p) (Thm 5 + 5').
CHECKED: K=4 R uniform optimality (N <= 12); K=4,5 "some min-margin game is
optimal"; no holonomic closed form for c_N(j).
HYPOTHESIS: exponent C_{1/K} for all K (R and W) (PROVED for K = 2, 3 and for structure-aware strategies, Thm 7);
g(K) = floor(log2(3 K!/4)) for K >= 3 (fits K = 3..11 including referee's g(10) = 21, g(11) = 24; predicts g(12) = 28, g(13) = 32, g(14) = 35).

# Math Magic #33, M4 theory notes

Labels: PROVED (proof below), CHECKED (exact computation, command given), HYPOTHESIS.
Notation: K players, uniform prior on the K! orders, better player wins w.p. p in (1/2,1), q = 1-p.
d_ij = net wins of i over j. For an order s, S_s = sum over pairs (i above j in s) of d_ij and
u_s = (N - S_s)/2 = number of games inconsistent with s ("upsets for s"). P(results | s) = p^(N-u_s) q^(u_s).
P_R = (1/K!) sum_leaves max_s p^(N-u_s) q^(u_s);  P_W = (1/K!) sum_leaves max_x sum_{s: top x} p^(N-u_s) q^(u_s).
C_a(p) := -log(p^a q^(1-a) + p^(1-a) q^a)  (Chernoff/Renyi coefficient of order a between Bern(p), Bern(q)).

## 1. K = 2 (PROVED)
Theorem 1. For all p, N: P_2(N) = sum_{k>N/2} C(N,k) p^k q^(N-k) + (1/2) C(N,N/2) (pq)^(N/2) [N even],
and P_2(2m) = P_2(2m-1). Error exponent C_{1/2}(p) = -log(2 sqrt(pq)), with 1-P_2(N) of order N^(-1/2) (2 sqrt(pq))^N.
Proof. One pair, so every strategy plays A-B N times; a leaf with k wins for A has weight max(p^k q^(N-k), p^(N-k) q^k)/2;
summing gives the formula (majority vote, ties split). For N = 2m condition on the first 2m-1 games: the last game changes
the majority decision only from a lead of exactly one, where it either keeps the decision or produces a tie worth 1/2 on each
side; the two cases have equal total weight, so P_2(2m) = P_2(2m-1). The asymptotic is the standard binomial tail at k = N/2. QED

## 2. Universal ranking bound and the tight range (PROVED)
Theorem 2. P_R(K,N) <= (2p)^N / K!  (= (4/3)^N/K! at p = 2/3). Equality holds iff N <= g(K), where
g(K) := max over comparison strategies that never compare two players already ordered by the transitive closure of
earlier results, of the minimum over all result paths of the number of comparisons until the order is total.
Proof. Each leaf weight is max_s p^(N-u_s) q^(u_s) <= p^N, and there are 2^N leaves. Equality needs u_s = 0 for some s at
every leaf, i.e. every leaf's results are consistent with a total order. If on some path a game i-j is played with i above j
forced by transitivity, the answer "j beats i" closes a cycle, so every leaf below has min_s u_s >= 1: strict inequality.
Conversely, if every game on every path compares an incomparable pair, the result digraph stays acyclic, so every leaf has
u_s = 0 for its linear extensions and the bound is attained. A non-redundant game exists at a node iff the poset there is
not total. So equality at N iff some strategy keeps every node of depth < N non-total, iff N <= g(K). The same argument
gives P_R <= (2p)^N/K! for every p with the same equality range. QED
Facts about g:
- (PROVED) 2^g(K) <= K!: the 2^g leaves at depth g have pairwise disjoint nonempty sets of linear extensions. So g(K) <= floor(log2 K!).
- (PROVED) g(K) >= sum_{i=2}^{K} floor(log2 i) >= log2 K! - (K-1): binary insertion inserts the i-th player into a sorted chain
  of i-1 by bisection; it compares the newcomer only with chain elements inside its current interval, which are incomparable
  to it, uses at least floor(log2 i) comparisons on every path, and the order is total only after the last insertion.
  Hence g(K) = log2 K! - O(K) = K log2 K - O(K).
- (PROVED) For K >= 3, K! is not a power of 2, so g(K) <= floor(log2 K!) < ceil(log2 K!) <= S(K) (S = minimum worst-case
  comparisons to sort). So g(K) <= S(K) - 1, with equality iff g(K) = floor(log2 K!) and S(K) = ceil(log2 K!).
  K = 2: g = S = 1 (2! = 2^1). K = 7: S = 13 = ceil(log2 5040) but g = 11 = floor(log2 5040) - 1, so g = S - 2.
- (CHECKED, two independent poset searches: mine `python3 tk/tk.py K` with pruning #linear-extensions >= 2^r, and M2's)
  g = 1, 2, 4, 6, 9, 11 for K = 2..7 (M2 also: g(8) = 14, g(9) = 18).
  floor(log2 K!) = 1, 2, 4, 6, 9, 12, 15, 18.
- Why K = 7 falls short: g >= r needs a strategy in which every node at depth d keeps at least 2^(r-d) linear extensions
  (its 2^(r-d) descendants at depth r need disjoint nonempty extension sets). For r = 12 the root has 5040 vs 4096 needed,
  slack factor 1.23. Comparisons cannot split extension counts evenly enough: e.g. after A>B, comparing A with a new C
  splits 2520 into 1680/840 < 1024, so the 2nd game must be disjoint, and the exhaustive search (758 canonical posets)
  finds no strategy reaching depth 12. K = 8 has the same slack (40320/32768 = 1.23) and also falls short; K = 6, 9 have
  slack 1.41, 1.38 and meet the bound.
- HYPOTHESIS: g(K) = floor(log2(K!/c)) for a constant c in (1.2305, 1.3843] for all K >= 3 (fits K = 3..9, e.g. c = 4/3).
  I did not find g in the literature in a brief search; it is the "largest best-case comparison count of a non-redundant
  sorting algorithm" (max over algorithms of the minimum leaf depth of the sorting tree).

## 3. Knockout first round (PROVED)
Theorem 3. For all m >= 1, N >= m, p: P_W(2m, N) >= p * P_W(m, N-m).
Proof. Strategy: pair the 2m players into m disjoint first-round games, then run an optimal (m, N-m) winner strategy on the
m winners as a fresh problem. Relabel so each first-listed player won. The joint law of (order, results) is invariant under
permuting the pairs, and so are the events "first-listed won every game" and "the overall best is a first-round winner".
Hence, conditionally on the results and on the best being a winner, the relative order of the winners is invariant under all
permutations of the pairs, i.e. uniform on m! orders; later games among winners depend only on that relative order. The
best wins its first game w.p. p, and then the sub-strategy names the best winner w.p. P_W(m, N-m). QED
Equality cases: for fixed m and p only finitely many N, since P_W(2m,N) -> 1 while p P_W(m,N-m) <= p < 1.
The exact equality sets (M3: (4,N) at N = 3, 5; (6,N) at N = 5, 8; (8,N) at N = 7, 8, 9, 11, for N in M3's range) are CHECKED, not proved.

## 4. K = 3 ranking
### 4.1 Hexagon / three-particle picture (PROVED)
The 6 orders form a hexagon (neighbours differ by one adjacent swap); a game on a pair splits it into two opposite arcs of 3,
and the answer adds one upset to each order of the losing arc. Antipodal orders s, rev(s) satisfy u_s + u_rev(s) = N.
With w_i = S of one order of the i-th antipodal pair, P_R = (1/6) sum_leaves p^((N+M)/2) q^((N-M)/2), M = max_i |w_i|.
Each game moves every w_i by +-1, never all three in the same direction; each |w_i| is a reflected simple random walk under
the counting measure whatever the strategy, so (counting measure, rho^2 = p/q)
  E[rho^M] = 3 E[rho^|X_N|] - E[rho^m2 + rho^m3]   (m1 >= m2 >= m3 the sorted |w_i|, X a simple random walk):
the optimal strategy minimises the weight of the second and third largest |w_i|.

### 4.2 Uniform optimality (CHECKED; now PROVED as Theorem 6)
- The optimum is P_R(3,N) = (1/6) sum_j c_N(j) p^(N-j) q^j with integers c_N(j) independent of p
  (`k3poly.py R 12`, 6 values of p, no p-dependent decision; `k3greedycheck`/`k3marg.py 18`, 7 values of p, all states, N <= 18).
- Optimal policy P*: play a pair of minimum margin. Margin of pair e := 0 if two maximum-likelihood orders disagree on e;
  otherwise min over orders t that orient e opposite to the MLE of D_t = (S* - S_t)/2, i.e. the upset gap between the leading
  order and the best order on the other side of game e. Equivalently: play a game separating the leading order from a runner-up.
  NOTE: this is not "play the pair with smallest |d_ij|"; that rule is strictly worse from N = 8 on (p = 2/3, N = 8: best
  tie-breaking 0.481227 vs optimum 0.486105; N = 9: 0.501279 vs 0.504530). E.g. with A>B>C by margins (12,1) and d_AC = 1,
  the long edge A-C has |d| = 1 but margin 2: it must not be played. Every min-margin pair is optimal at every state
  (N <= 18, 7 values of p). P* reproduces the full DP for N <= 26 (`hexpol.py`, `k3coef.py`) and M1's independent DP at
  p = 2/3 for all N <= 79 (80/80 values equal).
- P* is optimal simultaneously for every upset budget e: it maximises #{leaves with min_s u_s <= e} for all e (N <= 16, `liarcheck.py`).
- The optimal value depends on the state only through the multiset {|w_i|} (all d with |d_ij| <= 4, r <= 6, `vfun2.py`);
  in the relaxed model allowing all 4 sign patterns, both moves that split the top two |w| are optimal everywhere (r <= 12, `three.py`).
- c_N(j) tables to N = 240: k3R_coef_240.json. Last terms: N = 2m: c_N(m-1) = 3*2^m - 2; N = 2m+1: c_N(m) = 2.
- Error e(N,j) := 6C(N,j) - c_N(j) on diagonals t = 3j+2-N is a polynomial in j of degree t+1 for j >= 2t+1
  (t=0: 6j; t=1: 18j^2-6j-18; top coefficient 6(t+1)3^t in the basis C(j,t+1)). (CHECKED to N = 100.)

### 4.2' Main theorem: the min-margin policy is optimal for every N and p (PROVED)
Theorem 6. K = 3, ranking. For every p in (1/2,1), every N and every state d (any vector of net wins, reachable or not),
every game of minimum margin is an optimal next game. Hence P* is optimal, the optimal leaf distribution is that of P*, and
P_R(3,N) = (1/6) sum_j c_N(j) p^(N-j) q^j with integers c_N(j) independent of p. The same holds for every leaf payoff that is
a nondecreasing function of S* = max_s S_s (e.g. the number of result sequences decoded within e upsets, for every e).
Definitions. MLE set Z = orders with D = 0, where D_s = (S* - S_s)/2. Margin of pair e: 0 if two MLEs disagree on e;
otherwise min D over orders on the other side of e from Z. On the hexagon a game is a diameter; the answer adds 1 to D on the
losing arc, then D is renormalised to min 0.
Lemma A. If P has minimum margin at d and P' does not, then P has minimum margin in both children d +- e_P'.
Proof. Margin m = 0: P separates two MLEs z1, z2, and all MLEs lie on one side A of P'. If A wins, Z is unchanged; if A loses,
A's vertices get +1 and the other side has all D >= 1, so the new MLE set contains Z. Either way P still separates z1, z2.
Margin m >= 1: unique MLE v0 and runner-up set W (D = m), all of W on v0's side of P' (P' separates v0 from no runner-up),
so the other side has D >= m+1. If v0's side wins, W keeps D = m and the other side rises; if it loses, after
renormalisation v0's side is unchanged and the other side drops by 1 to D >= m. In both cases W is still the runner-up set
(possibly enlarged) at value m, and P separates v0 from some w in W. QED
Lemma B. If P and P' both have minimum margin at d, then either P has minimum margin in both children of P', or some
symmetry of the problem fixing d maps P' to P. The symmetries are player relabellings composed with optional reversal
(d -> -d, s -> reverse(s)); they preserve the leaf payoff, so then V(P) = V(P').
Proof. Write the hexagon around an MLE v0 as D = (0, x, x+L, x+y+L, y+L, y) on v0..v5, x = D(v1), y = D(v5); pairs:
Q1 = {v4,v5,v0}|{v1,v2,v3} (separates v0 from v1, v2, v3), Q2 = {v0,v1,v2}|{v3,v4,v5} (from v3, v4, v5),
Q3 = {v5,v0,v1}|{v2,v3,v4} (from v2, v3, v4). v3 has D = S*, never a runner-up unless d = 0.
Child rules for a pair P' with v0 unique MLE and runner-up set W (value m >= 1): if v0's side loses, the new runner-up set is
W' = W on the far side of P' (value m-1; co-MLEs if m = 1); if v0's side wins, W' = W on v0's side (value m) when nonempty,
otherwise W' contains W on the far side at value m+1. P keeps minimum margin if it separates v0 from some element of W'.
Unique-MLE cases (W determined by sign of L and x vs y), min-margin pairs, and the check for every ordered pair (P, P'):
 (a) L>0, x<y: W={v1}: only Q1.                 L>0, y<x: W={v5}: only Q2.
 (b) L>0, x=y: W={v1,v5}: {Q1,Q2}. P'=Q2 loses: W'={v5}, Q1 fails. Profile symmetric under v1<->v5, v2<->v4 (relabel A<->C
     plus reversal), which swaps Q1 and Q2: V(Q1) = V(Q2).
 (c) L=0, x<y: W={v1,v2}: {Q1,Q3}. P=Q1,P'=Q3: loses W'={v2} (Q1 ok), wins W'={v1} (Q1 ok). P=Q3,P'=Q1: loses W'={v1,v2}
     (Q3 separates v2: ok), wins W' contains v1,v2 at m+1 (Q3 ok).
 (d) L=0, y<x: mirror of (c) with {Q2,Q3}.
 (e) L=0, x=y: W={v1,v2,v4,v5}: {Q1,Q2,Q3}. (Q1,Q3) and (Q2,Q3) in either order: as in (c), P keeps min margin
     (P'=Q3 loses: W'={v2,v4}; wins: W'={v1,v5}; P'=Q1 loses: W'={v1,v2}, wins: {v4,v5}; P'=Q2 symmetric). (Q1,Q2): symmetric
     profile as in (b).
 (f) L<0, x<y: W={v2}: {Q1,Q3}. P'=Q3 loses: W'={v2} (Q1 ok); wins: W' contains v2 at m+1 (Q1 ok). P'=Q1: loses W'={v2}
     (Q3 ok); wins W' contains v2 at m+1 (Q3 ok).     L<0, y<x: mirror with W={v4}, {Q2,Q3}.
 (g) L<0, x=y: W={v2,v4}: {Q1,Q2,Q3}. (Q1,Q3): P'=Q3 loses W'={v2,v4}, wins W' contains v2,v4 at m+1 (Q1 ok); P'=Q1 loses
     W'={v2}, wins W'={v4} (Q3 ok). (Q2,Q3) mirror. (Q1,Q2): symmetric profile.
Tie cases (m = 0; Z = MLE set, at most one order per antipodal pair):
 Z = {v0,v1} (or any adjacent pair): a single min-margin pair.
 Z = {v0,v2} (distance 2): {Q1,Q3}; Q2 keeps them together. P'=Q3: v0's side wins -> Z'={v0}, runner-up v2 at 1, Q1 separates;
   loses -> Z'={v2}, runner-up v0 at 1, Q1 separates. P'=Q1: symmetric argument for Q3.
 Z = {v0,v1,v2}: {Q1,Q3}. P'=Q3: wins -> Z'={v0,v1} (Q1 margin 0); loses -> Z'={v2}, runner-ups v0,v1 (Q1 separates v2|v0).
   P'=Q1: wins -> Z'={v0}, runner-ups v1,v2 (Q3 separates v0|v2); loses -> Z'={v1,v2} (Q3 margin 0).
 Z = {v0,v2,v4}: D(v1)=D(v3)=D(v5)=S*, invariant under rotation by two steps (cyclic relabelling), transitive on Q1,Q2,Q3.
 d = 0: fully symmetric. QED
(Computer check of both lemmas over all |d_ij| <= 16: `python3 claimM.py 16`: Lemma A no exception; every exception to
"P keeps minimum margin" in Lemma B has a symmetry mapping P' to P.)
Proof of Theorem 6. Induction on the number r of games left. r = 1: an edge separating two MLEs gives both children S*+1,
any other edge gives S*+1 and S*-1; so the margin-0 edges are optimal when they exist and otherwise all edges tie.
r >= 2: let P have minimum margin and P'' be optimal, P'' != P. Unless V(P) = V(P'') by symmetry (Lemma B), P has minimum
margin in both children of P'' (Lemma A or B), hence is optimal there by induction. Playing P'' then P in both children
reaches the same four grandchildren d +- e_P'' +- e_P as P then P'', so V(P'') = value(P'', then P) = value(P, then P'') <= V(P). QED
Consequences (all PROVED): Theorem 4/4' and the 3-pile description below describe the optimum itself; "A plays everyone
first" (after A beats B, A or B vs C) is optimal for every N; the uniform optimality over p and over upset budgets.

Theorem 6' (relaxed model; PROVED). Allow all four splits that put one order of each antipodal pair on each side (the three
games plus the "alternating" split {v0,v2,v4}|{v1,v3,v5}). Every minimum-margin split is still optimal.
Coordinates: for the antipodal pairs (v_i, v_{i+3}) put w_i = S(v_i) = -S(v_{i+3}); a split chooses one member of each pair
for side 1, and its result moves every w_i by +-1. The six likelihood exponents are +-w_i; with |w| sorted x >= y >= z the
leading order u_x has S = x, then u_y (S = y), u_z (S = z); all w_i have the parity of t, so x > y means x >= y + 2.
Lemma A holds verbatim (its proof never used the arc structure). Lemma B': if P, P' are distinct minimum-margin splits, then P
keeps minimum margin in both children of P', or some symmetry fixing the state (coordinate permutations and sign changes of
the w_i) maps P' to P (then V(P) = V(P')). Proof, five cases:
 (1) x > y > z. Min-margin splits separate u_x from u_y: P_C (u_z with u_x) and P_D (u_z with u_y). Children of P_D are
   (x+1, y-1, z-1) and (x-1, y+1, z+1) (absolute values): u_x stays the leader with u_y the unique runner-up, except that
   u_x, u_y tie when x = y + 2 (and u_y may tie with the pair-3 order at value 1 when y = 2, z = 0); in all cases P_C still
   separates u_x from a runner-up or two co-leaders, so it keeps minimum margin. Children of P_C are (x+1, y-1, z+1) and
   (x-1, y+1, z-1): runner-up u_y (tied with u_z if y = z + 2) or co-leaders u_x, u_y, and P_D separates u_x from u_y.
 (2) x > y = z > 0. Runner-ups u_y, u_z; min-margin splits: P_D (both opposite u_x), P_y (only u_y opposite), P_z.
   P_y vs P_z: swapping pairs 2 and 3 (with signs) fixes the state and maps one to the other. P_y in children of P_D:
   (x+1, y-1, y-1) and (x-1, y+1, y+1) (three co-leaders if x = y + 2): P_y separates u_x from u_y. P_D in children of P_y:
   u_x wins gives u_z = y+1 > u_y = y-1, runner-up u_z, separated from u_x by P_D; u_x loses gives runner-up u_y (or co-leader),
   separated by P_D. P_z is symmetric to P_y.
 (3) x = y > z. Co-leaders u_x, u_y; the two min-margin splits differ only in the side of u_z, and swapping pairs 1 and 2
   fixes the state and exchanges them.
 (4) x = y = z > 0. Three co-leaders; the three min-margin splits (all but the one keeping u_x, u_y, u_z together) are
   permuted transitively by the permutations of the three pairs, which fix the state.
 (5) y = z = 0 (including x = 0). Every split is min-margin, and sign changes of w_2, w_3 (and w_1 if x = 0) fix the state
   and act transitively on the four splits. QED  (Also machine-checked for all states with |w_i| <= 30: `claimR.py 30`.)
Consequences: (a) the relaxed optimum equals the true optimum for every p (min margins agree, and P* is min-margin in both);
(b) the "D-process" (split the top two |w|, third particle moving with the second) is min-margin at every state, hence
optimal, so its leaf distribution is exactly c_N for every N (checked equal for N <= 120). D-process in |w| coordinates
x >= y >= z: if x > y: (x+1, y-1, z-1) or (x-1, y+1, z+1); if x = y: (x+1, x-1, z-1) and (x+1, x-1, z+1) (|.| then sort);
c_N(j) = #{paths with N - (final x) = 2j}.

### 4.3 Three-pile description of P* (PROVED equivalence; counts CHECKED equal to 4.2 for N <= 60)
In MLE coordinates let a <= C be the two adjacent margins and R >= 0 the long edge. P* plays the edge with margin a:
 win: a+1 (if a = C the roles swap: (C, C+1, R)); loss: a-1 (one more upset for the MLE); a = 0: both answers are upset-free,
 children (1, C, R) and (1, R, C) (re-sorted). Start (0,0,0). Then M = a+C+R, u* = #losses, and the second-best order has
 u_(2) = (N - Q)/2 with Q := C + R - a = m2.

### 4.4 Zero-loss regime
Theorem 4 (PROVED for P*). Under P*, after t games every path has 3Q <= t + 4, hence u_(2) >= (t-2)/3.
Consequently P* ranks correctly every result sequence with at most floor((N-3)/3) upsets of the true order, and
c_N(j) = 6 C(N,j) for all j <= (N-3)/3.
Proof. Let F = 3(C+R) - a - 4 + 2[C = a] + 2[R = 0]. F(0,0,0) = 0. Every transition raises F by at most 1:
 win with a < C: dF = -1 + 2[C = a+1] <= 1;  loss: dF = 1 - 2[C = a] <= 1;  win at a = C: dF = 3 - 2 = 1;
 a = 0, child (1,C,R) with C >= 1: dF = -1 + 2[C = 1] <= 1; with C = 0 it is (0,1,R): dF = 3 - 2 = 1;
 child (1,R,C) with R >= 1: dF = -1 + 2[R = 1] <= 1; with R = 0 it is (0,1,C): dF = 3 - 2 = 1.
So F <= t, and 3Q = 3(C+R) - 3a <= F + 4 - 2a <= t + 4. If at most e <= (N-3)/3 upsets hit the true order s, then
u_s <= e < (N-2)/3 <= u_(2), so s is the unique MLE. QED
Sharpness (CHECKED): max over paths of Q equals N - 2 floor(N/3) for N <= 120, so u_(2) = floor(N/3) is attained.
Theorem 4' (PROVED, computer-assisted). For every strategy and every N there is a result path whose second-best order has
u_(2) <= floor(N/3), i.e. m2 >= N - 2 floor(N/3). With Theorem 4: min over strategies of max over paths of m2 is exactly
N - 2 floor(N/3), and ranking 3 players correctly against every pattern of at most e upsets needs exactly 3e+3 games
(N = 3e+2 always leaves a path with two orders within e upsets).
Proof. Relaxed "free" model: three integer particles, each step the questioner chooses which particles move together
(any of the 4 sign patterns up to a global sign), the adversary chooses the global sign, no reflection at 0.
(i) Domination: couple the true process |w_i| with free particles v_i that move in the same |.|-direction whenever w_i != 0;
then |w_i| >= v_i for every label at all times (at w_i = 0 the true value jumps to 1 >= v_i +- 1 because v_i <= 0), so the
true second-largest is at least the free one, against every questioner (the true questioner's moves are a subset).
(ii) First two games: all |w_i| = 1 after game 1; in game 2 at least two |.|-directions agree, and the adversary sends them up,
so the true state dominates (2,2,0), i.e. free gaps (g,h) = (0,2) with m2 = 2.
(iii) Closed form of the free adversary game. With g = m1-m2, h = m2-m3, r games left, let
 nu(j,rho) = the element of {j-1, j, j+1} congruent to rho mod 3,  Per(g,h,r) = 2 nu((g-h)/2, r mod 3),
 T2(g,r) = 2r if r <= g/2, else 3g/2 - 3[(r - g/2) odd] - r,  Vf(g,h,r) = min(2r, max(T2(g,r), Per(g,h,r))).
Vf equals 3A - r for the exact game value A (max-min gain of m2) on g,h <= 22, r <= 44 (`advformula.py`). For the bound we
need only: Vf(.,.,0) <= 0, and for every state, r >= 1 and partition there is a sign with 3 dm2 - 1 + Vf(child, r-1) >= Vf(state, r).
This adversary condition is verified for all g, h <= 80, r <= 170 (`advproof.py 80 170`). It extends to all states:
 Vf(g+2,h,r+1) = Vf(g,h,r) + 2 identically, and every state with g >= 2 has the same move structure, so the condition is
 invariant under (g,h,r) -> (g+2,h,r+1) on g >= 2; if g >= 2r+2 the cap is active, Vf = 2r, and a move raising the second
 particle (always available when g >= 4) satisfies it; for g in {0,2}: Vf(g,h+6,r+6) = Vf(g,h,r) - 6 (this identity holds for all g <= 4, r >= 3, and is also needed at g = 4
 because children of g = 2 states have g' <= 4) and all
 states with h >= 2 share a move structure, so the condition descends from (g,h,r) to (g,h-6,r-6); for h >= g+r+10 the term
 Per is dominated in the state and its children and the condition is independent of h; for h <= 8 and r >= 20, Vf = Per in the
 state and its children and the condition is 3-periodic in r. All residual cases lie inside the verified box.
 By induction on r, from (g,h) = (0,2) the adversary forces 3A - r >= Vf(0,2,r) = 0, -4, -2 for r = 0, 1, 2 mod 3, i.e.
 final m2 >= 2 + A = N - 2 floor(N/3) with N = r + 2. QED
Literature: sorting 3 elements = finding min and max of 3. Hoffmann-Matousek-Okamoto-Zumstein (2010) and Gerbner-Palvolgyi-
Patkos-Wiener (2010) give bounds of the form (k+1+c_k)n - D for large n; at k = 1, n = 3 their lower bound ceil(87n/32)-3 = 6 = 3k+3
agrees. I did not find the exact value 3k+3 for n = 3 and all k there (Aigner 1997 not checked in full).
### 4.5 Error exponent
Theorem 5 (PROVED). For every K >= 2, p, and strategy: 1 - P_R(K,N) >= 1 - P_W(K,N) >= exp(-N C_{1/K}(p) - O(sqrt(N) log N)).
Proof. P_W >= P_R, so it suffices to treat W. For an order s = s_1 > ... > s_K and i = 2..K let s^(i) be s with s_i moved to
the top, and D_i = {pairs (s_j, s_i): j < i}. The D_i are disjoint, and s^(i) differs from s exactly on D_i, so
P(leaf | s^(i)) / P(leaf | s) = (q/p)^(X_i) with X_i = sum over D_i of d (oriented as in s): every game on a pair of D_i is a
+-1 step of X_i, +1 w.p. p under s. At a leaf the guessed top x covers only orders with top x, so the leaf's error is at least
(1/Delta) sum over edges {s, s^(i)} with different tops of min(P(leaf|s), P(leaf|s^(i))), Delta the maximal degree of this
graph on orders (a constant). Hence 1 - P_W >= (1/(2 K! Delta)) sum_s sum_i E_s[min(1, (q/p)^(X_i(N)))].
Fix s, mu in [0,1), a = (1+mu)/2, n1 = ceil((K-1)N/K) (for W every game lies on some D_i, so T = n1 exactly;
for K = 2 the optimum is mu = 0, i.e. no tilt in phase 1 and a fair walk in phase 2). Tilted law Q: steps of every X_i are +1 w.p. a until the time T at which
the total number of games on D_2..D_K reaches n1; let i* be the index with fewest games n_i*(T) <= n1/(K-1) <= N/K + 1 at T;
after T, steps of X_i* are +1 w.p. 1-a, all other games follow the true law. Under Q (Azuma, adaptive bounded increments),
with Q-probability >= 1/2: log(dP_s/dQ) >= -n1 I(mu) - n' I(-mu) - O(sqrt(N log N)) and X_i*(N) <= mu (n_i*(T) - n') + O(sqrt(N log N)),
where n' <= N/K is the number of games on D_i* after T and I(v) = KL(Bern((1+v)/2) || Bern(p)).
Using I(-mu) = I(mu) + mu log(p/q): n' I(-mu) + mu (n_i*(T) - n')^+ log(p/q) <= (N/K) I(-mu) + O(1). Therefore
E_s[min(1,(q/p)^X_i*)] >= E_Q[dP_s/dQ * min(1, (q/p)^X_i*); good] >= exp(-N[((K-1)/K) I(mu) + (1/K) I(-mu)] - O(sqrt(N) log N)).
(If T never occurs the same bound holds with n' = 0.) Minimising over mu gives min_r [(1-1/K) D(r||p) + (1/K) D(r||q)] = C_{1/K}(p),
at (1+mu)/(1-mu) = (p/q)^(1-2/K). QED
Theorem 5' (K = 3, matching upper bound; PROVED, using Thm 6'). For every p:
 1 - P_R(3,N) <= poly(N) exp(-N C_{1/3}(p)), hence (with Thm 5) lim -(1/N) log(1 - P) = C_{1/3}(p) = -log(p^(1/3) q^(2/3) + p^(2/3) q^(1/3))
 for both R and W at K = 3 (W because 1 - P_W <= 1 - P_R). Numerically the prefactor is about N^1 (R).
Proof. By Thm 6/6' the optimum equals the D-process (relaxed model, top two split, third particle moving with the second),
whose leaves are in bijection with label sequences xi in {+-1}^N: a coin step is labelled by the move of the max x; the two
children of a tie (x = y) are labelled +1 (third particle down) and -1 (third particle up). Counting identity:
 1 - P = (1/6) sum_j e(N,j) p^(N-j) q^j,  e(N,j) = #{leaves: m2 = N-2j} + #{leaves: m3 = N-2j} <= 2 #{leaves: y_N >= N-2j},
since each signed coordinate performs a fair walk (so 6 C(N,j) leaf-order pairs have j upsets) and only non-top coordinates err.
Pathwise lemma: 3 y_N <= Phi3 + 8, where Phi_k = best alternating (+,-,+,-...) segment sum of xi with at most k sign switches
(empty segments allowed); write B_k(t) for the best sum with at most k switches ending at t in a segment of sign (-1)^k, so
B_k(0) = 0, B_k(t+1) = max(B_{k-1}(t), B_k(t)) + (-1)^k xi_{t+1}, B_k >= B_{k-2}, and max(B_0,B_1)(t) = max_{tau<=t} (2S(tau) - S(t)). With cap = (x+y)/2, h = y - z (always 0 or 2: h rises only at triple pushes,
which need h = 0), by induction on t:
 (L1) max(B_0, B_1) >= y. Proof: if a cap push (y = 0, x up) has occurred, the last one at tau3 gives the exact identity
   y_t = 1 + S(tau3) - S(t) - 2 T--(tau3,t] (T-- = minus-labelled ties that are not triple pushes); pick tau = tau3 or 0, using
   parity y = S = t mod 2 when S(tau3) = 0. Without pushes y_t = 1 + xi_1 - S_t - 2 T--.
 (D2) B_2 >= 2 cap - y - 2. Steps with x up (E1, cap pushes) add +1 to both sides' change consistently; x down (E2) lowers
   both sides by 1; at a tie or triple push switch: B_2' >= max(B_1,B_2) + xi >= max(B_0,B_1) + xi >= y - 1 = cap - 1, the required value.
 (D3) B_3 >= 2 cap + y - h - 6. Without switching: E1 and E2 move both sides equally; a minus-labelled tie raises the right side
   by 1 (y-1, h-2) and B_3 by 1; a plus-labelled tie lowers both by 1; a triple push raises the right side by 3 - 2 = 1 and B_3
   by 1. Switch from B_2 (B_3' >= B_2 - 1) at a cap push (needs 2cap - 3 >= 2(cap+1) + 1 - 6), at an E1 step reflecting the third
   particle (then y = h = 2: needs 2cap - 5 >= 2cap + 1 - 6), and at a tie with the third particle at 0 (then cap = h <= 2).
 Hence 3y <= 2cap + y <= B_3 + h + 6 <= B_3 + 8 <= Phi3 + 8. Only B_3 <= Phi3 is used (B_3 is the restricted recursion and can
 be smaller than Phi3). The constant 8 is not sharp: 3y <= B_3 + 4 holds on all paths for N <= 44 (mine) and N <= 140 (referee).
 (All three invariants also checked on all paths, N <= 44: `dverify.py`.)
Counting: for fixed switch times the map xi -> eps xi is a bijection of {+-1}^N, so #{y_N >= k} <= (N+1)^3 #{X_N >= 3k-8} with X a
simple random walk; thus e(N,j) <= 2 (N+1)^3 sum_{i <= 3j-N+4} C(N,i), and summing against p^(N-j) q^j (substitute j = (N+i)/3)
gives poly(N) (p^(2/3) q^(1/3) + p^(1/3) q^(2/3))^N. For j >= N/2 - 2 the bound holds trivially (e(N,j) <= 6 C(N,j) <= 6 2^N
while the sum is >= 2^(N-1)), so e(N,j) <= 12 (N+1)^3 sum_{i <= 3j-N+4} C(N,i) for every j. QED
### 4.5' General K: what the upper bound needs
Lemma M (min-moving particles; PROVED). K-1 integer particles start at 0; at each step the smallest (any tie rule) moves by
xi_t in {+-1}. With S_t = sum_{u<=t} xi_u (= sum of particles), m_t = min particle, M* = max_{t<=N} m_t attained at u:
 m_N >= S_N - (K-2)(M* + 1) >= S_N - ((K-2)/(K-1)) S_u - (K-2).
Proof: a particle rises only from the minimum, so every particle is <= M* + 1; hence m_N >= S_N - (K-2)(M*+1); and
M* = m_u <= S_u/(K-1) (minimum <= average). QED
Lemma J (PROVED). min over theta in [0,1], a, b of theta I(a) + (1-theta) I(b) subject to theta a/(K-1) + (1-theta) b <= 0
equals C_{1/K}(p) (I(v) = KL(Bern((1+v)/2) || Bern(p))). Proof: perspective form makes it a convex program; at
theta = (K-1)/K, a = -b = mu with (1+mu)/(1-mu) = (p/q)^(1-2/K) the KKT conditions hold (I'(-mu) = (K-1) I'(mu) =
-(1-1/K) log(p/q), and I(mu) - mu I'(mu) = I(-mu) + mu I'(-mu) by I(-mu) = I(mu) + mu log(p/q)); value as in Thm 5. QED
Theorem 7 (structure-aware strategies; PROVED). (W) If the champion is the true top throughout and it always plays the
opponent against which its net record is smallest, then P(error) <= P(m_N <= 0) <= (N+1) e^{O(K)} e^{-N C_{1/K}(p)}.
(R) The same holds when the adjacent pairs of the true order are played by smallest net margin. Proof: the K-1 records are
min-moving particles driven by i.i.d. labels (+1 w.p. p); by Lemma M the error forces S_N - ((K-2)/(K-1)) S_u <= K-2 for some u;
for each u Chernoff gives exp(-N rate(u/N)) with rate >= C_{1/K} by Lemma J. QED. So C_{1/K} is exactly the exponent of the
min-moving mechanism, and Thm 5 shows no strategy beats it. In counting form the same lemma gives S_(2) <= ((K-2)/K) Phi1 + O(1)
(runner-up exponent sum against the one-switch functional), which is exactly the scaling that yields C_{1/K}.
Obstructions for full strategies (CHECKED):
 - Truth-relative pathwise bounds fail. Maximin-champion W at K = 3 has error paths with only N/4 upsets
   (cycle 0>1, 1>2, 2>0, one upset per cycle). Even for the optimal K = 3 policy, weighted alternating functionals with
   <= 6 switches grow with N (`wpath2.py`, `rpath.py`).
 - Counting form (process labels): min-margin R at K = 4 with plain tie labels gives deficits S_(2) - Phi_s/2 that grow
   for s <= 7, N <= 15 (`rcount.py`). K = 3 is bounded only with the special tie labels of the D-process.
 - Numerics: maximin-champion W at K = 3, p = 2/3: local rate .0478 at N = 120, rising (C_{1/3} = .0522).
Route not yet carried out: induction on N, splitting time into periods where the leading order is right
(Theorem 7 dynamics) and wrong, and showing each wrong-period pattern has rate >= C_{1/K}. Heuristic rates of the
avoidance cycles exceed C_{1/K} by about sqrt(q) as p -> 1.
HYPOTHESIS: for every K, both R and W have error exponent exactly C_{1/K}(p) (K = 2: Theorem 1; K = 3: Theorem 5').
Note C_{1/K}(p) ~ (p-q) log(p/q) / K, about 4x the rate C_{1/2}/(K-1) of a fixed knockout/round-robin split at p = 2/3.

### 4.6 Structure
- (PROVED, Thm 6) K = 3 R: after A beats B, playing A or B vs C (margin 0) is optimal for every N and p; "A plays everyone
  first" is optimal. The rematch (margin 1) can also be optimal (M1: N = 4) but is never needed.
- (PROVED) Value of the last game: V_R(3, N+1) > V_R(3, N) for every N >= 0 and p. Proof: one extra game at a leaf never
  lowers its weight, and at a leaf with two maximum-likelihood orders the game separating them multiplies the weight by 2p > 1.
  The optimal P* has such leaves at every depth: in the 3-pile process (0,1,0) recurs at all odd depths ((0,1,0) -> (1,1,0)
  -> loss -> (0,1,0)) and (0,1,1) at all even depths >= 2. (For K = 2 the even games are worthless: P_2(2m) = P_2(2m-1).)
- (CHECKED) Closed form: the K = 3 R error sequence at p = 2/3 (240 terms) satisfies no linear recurrence with polynomial
  coefficients of order + degree <= 25 (`holomod.py`), and is not C-finite (Berlekamp-Massey order N/2), so no simple
  hypergeometric/holonomic closed form is expected; the exact answer for any N is the O(N^3) D-process / 3-pile recursion,
  with the explicit regime structure of 4.2 (no loss for j <= (N-3)/3; diagonal polynomials; last terms 3*2^m - 2 and 2).
- (CHECKED) K = 4, 5 ranking: at every reachable state SOME minimum-margin game is optimal (K = 4, N <= 9; K = 5, N <= 6;
  p = 2/3, 3/4, 11/21), but not every one (about 10% of states; e.g. the fresh pair C-D beats A-C after A beats B for large N,
  both margin 0). K = 4: the optimal success polynomial is the same for p = 2/3, 3/4, 11/21, 9/10 for N <= 14, i.e. uniform
  optimality appears to persist (`k4poly.py`, `k4marg.py`).
- (CHECKED) K = 4 ranking, horizon-free: at every state within 4 games of the start (1289 states) some game is optimal for
  every remaining horizon r = 2..7 simultaneously (p = 4/5 and 9/10, identical sets) (`k4U.py`). Simple count rules do not pick
  it: (a) min margin + most even split of near-top orders; (b) lexicographic balance of cumulative level counts (parent or
  children); (c) min margin + most runner-ups on the far side. Typical counterexample: results B>A twice, C>A, D>C; MLEs BDCA,
  DBCA, DCBA. B-D and B-C both split the MLEs 1|2 with mirror-image level profiles, yet only B-D is optimal: it puts 8
  level-1 orders in the child with a unique MLE (B-C: 5) and 3 in the two-MLE child (B-C: 6).
- (CHECKED) K = 4: the optimal value is not a function of the level counts (#orders at each likelihood level): 3 resp. 9
  inconsistent profiles at r = 3, 4 among states within 5 games (`k4profile.py`). Two games can produce children with
  identical level profiles and still differ in value. Example: results B>A twice, C>A, D>B (insert C into D>B>A): B-C is
  optimal and C-D is not, though both split the three leaders 1|2 with identical child profiles. Compare results B>A twice,
  C>A, D>C (insert B into D>C>A): there B-D (top element) is optimal and B-C (middle) is not. So the K = 4 rule depends on
  which results are single (weak) and which repeated, i.e. on the geometry of the near-top orders, not on counts.
- (PROVED by M3, re-checked) W, last game: for any posterior and p >= 1/2 the best last game is leader vs runner-up by P(best),
  value p pi_a + max(q pi_a, p pi_b). So for K = 3 W the p-dependence comes from depth >= 2.
- (CHECKED) K = 3 W p-dependence (`wswitch.py`, `wthresh2.py`; thresholds bisected to 1e-30 and identified by integer
  relations, rho = p/q; d = (AB, AC, BC) up to relabelling, r = games left):
    after A beats B, r = 6 (N = 7): rho < sqrt5 (p < (5-sqrt5)/4 = .6910): C plays A or B; rho > sqrt5: A-C or rematch A-B.
      r = 8 (N = 9): threshold rho = 2 (p = 2/3).
    A has beaten B and C: r = 5: rho < sqrt5: B-C; rho > sqrt5: A plays again. r = 7: rho = 2. r = 9: rho^2 = (17+2 sqrt70)/9.
    chain A>B>C: r = 5: rho < sqrt3: A-B or A-C; above: A-B or B-C. r = 7: rho = sqrt2. r = 9: rho = 1.33893 (degree > 8).
    A beat B twice and C once, r = 4: rho^2 = 3/2 (A-B below, A-C above); r = 6: rho^2 = 2.
    A beat B twice, B beat C, r = 4: rho = sqrt3 (A-C below, B-C above); r = 6: rho = sqrt2.
    remaining switches are deep (r <= 3) between "all games tie" and "A-C" at p in (.51,.59).
  Reading: low p favours bringing the third player in (find the challenger), high p favours confirming the leader; the
  switch point moves toward p = 1/2 as more games remain (HYPOTHESIS: thresholds decrease to a limit as r grows).
- (PROVED) Lemma A holds verbatim for every K (its proof uses only that a game splits the orders into two classes). So
  for every K: if a non-minimum-margin game is optimal at a state whose children all admit every min-margin game as optimal,
  then every min-margin game is optimal; the K = 3 induction breaks for K >= 4 only through Lemma B.
- K = 3 W: the optimal strategy depends on p from N = 7 on (`k3poly.py W 13`), so no single polynomial; exponent as R.
