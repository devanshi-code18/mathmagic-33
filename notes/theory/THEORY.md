# SUMMARY (M4)
PROVED: (1) K=2 exact optimum, all p. (2) P_R(K,N) <= (2p)^N/K!, equality iff N <= g(K). (3) P_W(2m,N) >= p P_W(m,N-m).
(4) Error exponent lower bound C_{1/K}(p) for every K, R and W (Thm 5). (5) K=3 R: min-margin optimal for every N, p, state
(Thm 6), also in the relaxed 4-split model (Thm 6'); the D-process generates c_N(j). (6) K=3 zero-loss threshold j <= (N-3)/3;
3 players against e upsets need exactly 3e+3 games (Thm 4, 4'). (7) V_R(3,N+1) > V_R(3,N). (8) K=3 R and W error exponent
is exactly C_{1/3}(p) (Thm 5'). (9) General K: Lemma M, Lemma J, Thm 7 (structure-aware strategies reach C_{1/K} exactly);
Prop L (p -> 1 limit of the exponent = liar-game lie fraction); W: lim_{p->1} E_W/log(1/q) = 1/K (with Ravikumar et al.);
Prop L2: R lie fraction >= 1/(K + S(K)).
CHECKED: K=4 R uniform optimality (N <= 14); some min-margin game always optimal (K=4,5); K=4 value not a function of level
counts; K=3 W switch thresholds rho = sqrt5, 2, sqrt3, sqrt2, sqrt(3/2); liar game N_K(e) = K e + S(K) (K <= 5, small e);
horizon-free min-margin u_(2)(t) >= (t - c_K)/K (K = 4: t <= 40, K = 5: t <= 22); no holonomic closed form for c_N(j).
HYPOTHESIS: exponent C_{1/K} for all K (R and W); N_K(e) = K e + S(K); g(K) = floor(log2(3K!/4)) for K >= 3.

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
opponent against which its net record is smallest, deciding for the final champion, then P(error) <= P(m_N <= 0) <= (N+1) (p/q)^{O(K)} e^{-N C_{1/K}(p)}.
(R) The same holds when the adjacent pairs of the true order are played by smallest net margin. Proof: the K-1 records are
min-moving particles driven by i.i.d. labels (+1 w.p. p); by Lemma M the error forces S_N - ((K-2)/(K-1)) S_u <= K-2 for some u;
for each u Chernoff gives exp(-N rate(u/N)) with rate >= C_{1/K} by Lemma J. QED. (The genie schedule uses the unknown true order, so it is not an achievable strategy; Thm 7 isolates the mechanism.)
So C_{1/K} is exactly the exponent of the min-moving mechanism, and Thm 5 shows no strategy beats it. In counting form the same lemma gives S_(2) <= ((K-2)/K) Phi1 + O(1)
(runner-up exponent sum against the one-switch functional), which is exactly the scaling that yields C_{1/K}.
Obstructions for full strategies (CHECKED):
 - Truth-relative pathwise bounds fail. Maximin-champion W at K = 3 has error paths with only N/4 upsets
   (cycle 0>1, 1>2, 2>0, one upset per cycle). Even for the optimal K = 3 policy, weighted alternating functionals with
   <= 6 switches grow with N (`wpath2.py`, `rpath.py`).
 - Counting form (process labels): min-margin R at K = 4 with plain tie labels gives deficits S_(2) - Phi_s/2 that grow
   for s <= 7, N <= 15 (`rcount.py`). K = 3 is bounded only with the special tie labels of the D-process.
 - Numerics: maximin-champion W at K = 3, p = 2/3: local rate .0478 at N = 120, rising (C_{1/3} = .0522).
Liar-game form (the p -> 1 limit).
Proposition L (PROVED). Let e*(N) be the largest e for which some N-game strategy is correct against every pattern of at most e
upsets (R or W); alpha_- = liminf e*(N)/N, alpha_+ = limsup e*(N)/N; E_-(p), E_+(p) the liminf/limsup of -(1/N) log(1-P).
Then alpha_- <= liminf_{p->1} E_-(p)/log(1/q) and limsup_{p->1} E_+(p)/log(1/q) <= alpha_+ (no limits assumed).
Proof: 1 - P <= sum_{j > e*} C(N,j) p^(N-j) q^j gives E >= D(alpha||q) = alpha log(1/q) - H(alpha) + o(1) as q -> 0; one error
path with e*+1 upsets gives E <= alpha log(1/q) + log(1/p) + o(1). QED. Since C_{1/K}(p)/log(1/q) -> 1/K, the exponent
conjecture predicts alpha = 1/K, i.e. N_K(e) := min games against e lies = K e + o(e).
 - W: finding the maximum against e lies takes exactly (e+1)K - 1 comparisons (Ravikumar, Ganesan, Lakshmanan), so alpha = 1/K
   and lim_{p->1} E_W(p)/log(1/q) = 1/K: the W conjecture holds to first order as p -> 1 (PROVED, using that result).
 - R (CHECKED, `liar/liar.py`, exact liar-game search with symmetry and volume pruning): N_K(e) = K e + S(K), S(K) =
   minimum comparisons to sort (1, 3, 5, 7, ...): K = 2 (all e), K = 3 (PROVED, Thm 4'), K = 4 for e <= 4 (5, 9, 13, 17, 21),
   K = 5 for e <= 2 (7, 12, 17). Restricting the questioner to minimum-margin games loses nothing in every
   case tested (`liar_mm.py`). So sorting costs exactly K extra comparisons per lie.
Theorem 8 (K = 4 liar sorting; PROVED, upper bounds computer-assisted). For every e: 4e + 3 <= N_4(e) <= 4e + 5.
(Part A below gives <= 4e + 6 with a horizon-free policy; Part B gives the exact upper bound 4e + 5 with a horizon-dependent one.)
Consequently lim_{p->1} E_R(4,p)/log(1/q) = 1/4 (Prop L); with Thm 5, the high-reliability limit of the K = 4 ranking exponent
equals that of C_{1/4}. (Exact value N_4(e) = 4e + 5 CHECKED for e <= 4.)
Lower bound: sorting finds the maximum, which needs (e+1)K - 1 = 4e + 3 comparisons (Ravikumar, Ganesan, Lakshmanan).
Upper bound: the canonical adjacent-only policy (`k4cert/k4pot.py`). Coordinates of the leading order pi = 1234:
w = (a,b,c,x,y,z) = (d12, d23, d34, d13, d24, d14); among several leaders take the one with lexicographically smallest w; play
the adjacent pair with the smallest of a, b, c (leftmost). Facts: (i) w >= 0 always (a new leader differs from the old only on
pairs with value 0, or the just-played pair at -1, so its coordinates are a permutation of old values with 0 -> 1); hence
the runner-up gap is m = min(a,b,c) and 3 S_(2) + S* = 4 S* - 6m. (ii) Every decision (pair, leaders, canonical choice, m)
depends only on comparisons between single coordinates and zero tests, and one step changes one coordinate by 1. So with
compress(w) = values replaced by their rank structure with base and consecutive gaps clipped at C = 3, the compressed child
and the change delta of 3 S_(2) + S* depend only on compress(w) and on which clipped gaps are exactly 3. (iii) The abstract graph
on compressed states reachable from 0, built from one representative per such type (`k4cert/abstract.py`), has 247262 states
and no positive cycle for the weights delta - 2; its longest-path potential Phi satisfies Phi(0) = 10. Then
F(w) = 3 S_(2) + S* + Phi(compress w) obeys F(child) <= F(w) + 2, so 3 S_(2) + S* <= 2t + 10, i.e. 3 u_(2) + u* >= t - 5 and
4 u_(2) >= t - 5 on every result sequence. At N = 4e + 6 this forces u_(2) >= e + 1. QED
(Checks: the same construction with clip C = 4 has 869428 abstract states and again Phi(0) = 10; the inequality holds on all concrete reachable states to depth 36; 3000 random large canonical states map into the
abstract edge sets; `k4cert/final_check.py`, `k4cert/inspect_delta.py`.) The fixed policy's worst case is exactly periodic
(t - 4 u_(2) <= 5 with equality at t = 1 mod 4), so 4e + 6 is sharp for it; 4e + 5 needs a horizon-dependent endgame.
Part B (upper bound 4e + 5, `k4cert/abstractQ.py`). Same coordinates and canonical leader; the questioner may play any of
the three adjacent pairs, chosen by a value iteration on compressed states (clip C = 3, 1367380 abstract states) in which the
ADVERSARY chooses both the result and the concretization type (sound for an upper bound). Target Q = 3 S_(2) + S*, step
payoff dQ - 2, terminal payoff -2 min(m, C) with m = min(a,b,c) <= true gap. The values V_r satisfy V_r = V_(r-4) on all states
from r = 45 on, and V_N(0) <= 8 for every N = 1 mod 4 (log: 2, 2, 2, 2, 8, 8, ...). Since G := N - 4 u_(2) = (Q - 2N)/2 - m,
this gives G(N) <= 4 on every result sequence, and G(N) = N = 1 (mod 4) forces G(N) <= 1, i.e. u_(2) >= e + 1 at N = 4e + 5. QED
(An attempt with target G itself fails: the abstraction forgets m, so repeated losses form positive abstract cycles.)
Lower bound 4e + 5: open as a theorem (CHECKED for e <= 4; the adversary that answers non-adjacent games for the leader still
holds at 4e + 4 for e <= 3, `k4cert/adv_restricted.py`). The compressed abstraction cannot certify it: the adversary has to let the
runner-up gap grow to order N and pull it down at the end, so a certificate must track the gap against the games left, as the
closed form Vf(g, h, r) did for K = 3 (a questioner-chooses-type abstraction gives L_N(0) -> -infinity, `k4cert/lowerQ.py`).
Notes on closing N_4(e) = 4e + 5:
 - Upper bound: restricting the questioner to the three adjacent pairs of the canonical leader still wins at 4e + 5 for
   e = 1, 2, 3 (`k4cert/liar_adj.py`). A finite-horizon abstract game on compressed states with target G = 2 S_(2) - t fails: the
   abstraction forgets the size of the runner-up gap m, so repeated losses (each raising G by 1) form positive abstract
   cycles. Using instead the target Q = 3 S_(2) + S* (loss steps are neutral) with terminal payoff -2 min(m, C) (G = (Q-2t)/2 - m)
   removes these cycles; that computation is `k4cert/abstractQ.py`.
 - Lower bound: the tilted-measure adversary of Thm 5 run in the liar setting (truthful for the first (K-1)N/K games, then
   lying on every game of the alternative "s_i on top" with fewest games) shows N_K(e) >= K e + 1 for every K. The
   max-finding bound (e+1)K - 1 is stronger. The data fit N_K(e) = (e+1)K - 1 + (S(K) - (K-1)): max-finding plus the extra
   comparisons that noiseless sorting needs beyond max-finding. A proof of the +2 at K = 4 needs an adversary that forces both.
Theorem 9 (liar sorting, every K; PROVED, analytic). N_K(e) <= K e + K(K-1)/2 for all K >= 2, e >= 0. Hence, with Thm 5 and
Prop L, lim_{p->1} E_R(K,p)/log(1/q) = 1/K for every K (the high-reliability limit of C_{1/K}). Exact for K = 2, 3.
Policy P0: if the maximum-likelihood order is not unique, play any pair with d = 0 on which two leaders differ; otherwise play
an adjacent pair of the leader pi with the smallest margin.
Invariant (canonical nonnegativity): in the orientation of every leader all d >= 0. (Start 0; a game on a margin >= 1 pair
leaves it >= 0; a tie game sets a zero pair to +1 for the winning leaders; leaders differ only on zero pairs.) Consequences:
leaders = orders differing from pi only on zero pairs; with a unique leader, every tau != pi inverts an adjacent pair of pi, so
the runner-up gap is m = min adjacent margin and u_(2) = u* + m.
Potential. Psi = t - (K-1) u_(2) - u*; z = number of pairs with d = 0; k = number of adjacent pairs at margin m (k = 1 at a tie);
Theta = Psi + (k - 1) + z - j, where j = 1 during a tie phase that began with a loss at k = 1, else 0. Steps:
 tie game, still tied: Psi + 1, z - 1                                       dTheta = 0
 tie game, unique leader results: Psi - (K-2), z - 1, k - 1: 0 -> <= K-2, j -> 0   dTheta <= 0
 m >= 1, win, other margin-m pairs remain: Psi + 1, k - 1                     dTheta = 0
 m >= 1, win on the last margin-m pair: Psi - (K-2), k: 1 -> <= K-1           dTheta <= 0
 m >= 2, loss: Psi + 0, k -> 1                                                dTheta <= 0
 m = 1, loss (tie created): Psi + 0, z + 1, k -> 1, j = [k_old = 1]           dTheta = 2 - k_old - j <= 0
At the end of the first tie phase (T0 games): Theta = (T0 - 1 - (K-2)) + (k - 1) + (K(K-1)/2 - T0) <= K(K-1)/2 - 1, and during it
Psi = t <= K(K-1)/2 - z <= K(K-1)/2 - 1. Afterwards Psi = Theta - (k-1) - z + j <= K(K-1)/2 - 1 (z >= 1 >= j in a tie phase).
So K u_(2) >= (K-1) u_(2) + u* = t - Psi >= t - K(K-1)/2 + 1, and at N = K e + K(K-1)/2, u_(2) >= e + 1/K, i.e. >= e + 1. QED
(CHECKED: max Psi = K(K-1)/2 - 1 exactly under P0 on all answer sequences, K = 3, 4 (t <= 30), K = 5 (t <= 20), `t1/p0check.py`.)
Gap to K e + S(K): the z term charges every untested pair; a smarter policy (optimal noiseless sorting in ties, ordering
within rounds) reaches max Psi = S(K) - 1 (K = 4 checked to t = 26, T3 certificates to K = 7), but its exact potential exceeds
(k - 1) at states with untested pairs at distance 2 in the leader order (losing the adjacent pair between them creates a tie set
larger than two orders), and the excess is covered only by slack accumulated earlier. No analytic description of that slack.
Horizon-free form (CHECKED, `liar/gbound.py`): the fixed min-margin policy (first minimum-margin pair in lexicographic
order) guarantees, against every result sequence, u_(2)(t) >= (t - c_K)/K with exact periodic worst case:
 K = 3: floor((t-2)/3) (PROVED, Thm 4);  K = 4: floor((t-2)/4) for all t <= 40;  K = 5: floor(t/5) - 1 for 10 <= t <= 22.
So the second-best order always carries at least a 1/K fraction of upsets. One extra lie costs exactly K games, which is
the worst-case shadow of C_{1/K}. Genie version PROVED: with the true order fixed and its adjacent pairs played by smallest
margin, spread = sum (a_i - m) <= (K-2)(M* + 1 - m) and M* - m <= lies, giving K u_(2) >= t - (K-2).
For the real policy: a run of wins raises the runner-up gap m after at most K-1 games (the K-1 adjacent pairs of the leader
hit every other order), and m falls only at losses. This bookkeeping alone gives u_(2) >= t/(2(K-1)) - O(1); reaching 1/K
needs the credit that interrupted runs leave in the raised orders. Not closed.
Exact bookkeeping for the real policy: Psi := t - (K-1) u_(2) - u* changes by +1 at a win that does not raise the runner-up
gap m (or a tie game that keeps >= 2 leaders), by -(K-2) at a win raising m, and by 0 at a loss. So the target K u_(2) >= t - c
is "non-raising wins <= (K-2) raising wins + c". Let k(W) be the hitting number of the runner-up set W (the fewest games
separating the leader from all of W; k <= K-1 because the leader's adjacent pairs hit every order). If each game lies in a
minimum hitting set, Theta := Psi + k - 1 does not increase at wins (k drops by 1, or m rises and the new k is <= K-1) or at
losses with m >= 2 (the new runner-up set is a subset of W). It can rise only at a loss that creates a tie (m: 1 -> 0),
by at most a constant c_K. That gives u_(2) >= (t - c)/(K + c_K), a rigorous linear bound but short of 1/K.
Proposition L2 (PROVED). For every K the hitting-set min-margin policy (inside a tie: an optimal isolating game) satisfies
u_(2)(t) >= (t - c)/(K + S(K) - 1) against every result sequence. Reason: a tie set can be cut to one leader by the
non-redundant games of a sorting algorithm, so each tie-creating loss raises Theta by at most S(K) - 1. Hence
N_K(e) <= (K + S(K) - 1)(e + 1) + c, and with Prop L 1/(K + S(K) - 1) <= liminf_{p->1} E_R(p)/log(1/q) <= limsup <= 1/K.
CHECKED: Psi <= 5 for K = 4 (t <= 20) and <= 2 for K = 3, so the tie phases are paid back in practice. The analogue of the
genie particle bound fails: S* - m - (K-2)(M*+1) grows like t/3.5 at K = 4 (`liar/spreadA.py`).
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
