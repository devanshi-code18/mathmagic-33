# K = 4 runner-up chain: no Lyapunov pair (V, W) exists (Q2, 2026-12-15)

Labels: PROVED (hand proof), CHECKED (exact or converged computation), HYPOTHESIS.
Chain: LE's runner-up chain in pi-relative scores (`q4_lyap/lyap4.cpp`), normalized kernel Kt with weights
u = p/F = s^3/(s^2+1) if S_2 rises, d = q/F = 1/(s(s^2+1)) if it falls, s = (p/q)^{1/4}.
B_n = Kt^n 1, so A_N = F^N B_N(root). Z = zero states (minimum adjacent score 0, root excluded).
Program under test (Q3/Q4): V >= 1, W >= 0, Kt W <= W, Kt V <= V + lam W on all reachable states; then
B_N(root) <= V(root) + lam N W(root).

## 1. A necessary condition (PROVED)
Let FH_n(x) be the total weight of paths from x that hit Z for the first time within n steps, and
R(x) = lim_n FH_n(x)/n for x not in Z (R = 0 on Z). If (V, W) is a pair as above, then for x not in Z
  V(x) >= FH_n(x) - lam * sum_{k<n} (K_Z^k W)(x) >= FH_n(x) - lam n W(x)   for every n
(iterate Kt V <= V + lam W along paths killed on entering Z, use V >= 1 on Z, V >= 0 elsewhere,
K_Z^k W <= Kt^k W <= W). Hence lam W >= R on Z^c, and since Kt^k W <= W,
  lam W(root) >= (Kt^k R)(root)   for every k.                                      (*)

## 2. The adjacent dynamics climbs and falls (CHECKED; mechanism PROVED)
While the minimum adjacent score m_1 >= 1, only the three adjacent scores move, and the sorted triple
(m_1, m_2, m_3) is a Markov chain that does not see the nonadjacent scores; m_2, m_3 never decrease.
W_A = s^{3 m_1 - m_2 - m_3} is exactly harmonic there (bulk, tie, triple tie). Under the W_A-transform the
three piles rise together (up-probability s^2/(s^2+1) in bulk, at ties and at triple ties), so from a triple
tie T_m the chain climbs T_m -> T_{m+1} -> ... with first-passage weight (pi_j / s) per level, pi_j -> 1,
while the fall from T_{m+j} to Z has weight >= c s^{m+j} (1D walk: first-hit weight s^{m_1}).
So each level adds about c s^m to the first-hit weight: FH_n grows linearly, independent of the
nonadjacent scores. Numbers (s = 3, `q2_lyap/zhit.cpp`):
- from T_1, e.g. x_k = (1, k, 0, 1, k-1, 1) [scores (01,02,03,12,13,23)]: FH_150 = 741.2, FH_200 = 984.6,
  i.e. R ~ 4.93 per step, the same for every k;
- from T_4: R ~ 187 per step (~2.3 s^4).
Meanwhile B_n itself stays bounded at these states: B_n(x_10) oscillates between 10.69 and 17.22 for
n = 15..200 (`q2_lyap/bfrom.cpp`), B_n(T_4 with nonadjacent scores 6) -> 450.05. After the fall the
weight decays (zero states with large piles: both children have weight d), which a V >= 1 at Z cannot see.
s = 2: R(x_10) ~ 0.66 per step, B_n(x_10) in [6.0, 7.3].

## 3. Consequences
(a) Q4's W class is impossible (PROVED given R(x_k) > 0, which is CHECKED and has the proof sketch in 2):
every W in the class satisfies W <= C s^{4 g_2 - S_1}. The states x_k are reachable (depth about 4k;
first triple tie with Y - m >= 20 at depth 44, Y - m = 48 at depth 100), are triple ties with m = 1 and
S_1 = 2k + 2, so W(x_k) <= C s^{2 - 2k} -> 0 while R(x_k) ~ 4.93 for all k. By 1, no V >= 1 exists for any
lam. Q4's exact W at s = 3: W(x_k) = 1.51, 1.86e-2, 2.29e-4, 2.83e-6, 3.49e-8, 4.31e-10 for k = 2, 4, ..., 12.
So the failure is in W, not in V's basis: no choice of V (positional or not) can be paired with it.
(b) No pair (V, W) of any form exists (CHECKED): (Kt^k R)(root) grows linearly, contradicting (*).
`q2_lyap/rtest2.cpp` (R estimated as (FH_N - FH_{N-2})/2; N = 40 and N = 80 agree to 5 digits):
s = 3: Kt^k R(root) = 718.8, 2035.8, 3110.5, 4037.5, 4927.1, 5809.6, 6691.0, 7572.4, 8453.7, 9335.1 for
k = 10, 20, ..., 100 (increment 881.4 per 10 steps from k = 60 on);
s = 2: 34.9, 144.8, 282.8, 419.4, 545.8, 662.9, 773.8, 881.3, 987.0, 1091.8 (increment ~105 per 10 steps).
The same holds for V >= g with any g bounded below on Z (e.g. g = B_j for a fixed j): replace 1 by inf g.
So bound (a) cannot be closed by a Lyapunov pair on LE's own chain. The K = 3 Lean proof avoided this by
working on LD's D-process (a relaxation), and Q3 already noted that LE's own K = 3 chain escapes the
D-process bound; this is presumably the same phenomenon (HYPOTHESIS, not checked at K = 3).

## 4. What can still work
- Space-time supersolutions: V(x, t) with V(., 0) >= 1, V(., t) >= Kt V(., t-1), V(root, N) = O(N). They are
  not subject to 1 (at a zero state reached with time-to-go t' > 0 only V >= B_{t'} is needed). A minimum of
  supersolutions is a supersolution, and each piece only needs the inequality where it is the minimum, so a
  decaying piece near fallen zero states (theta^t s^{2 m_1}, theta = 2s/(s^2+1), is the exact local decay mode)
  can be combined with a (V_1, W_A)-type piece elsewhere. Note: any ansatz V_2 + theta^t A + (lam t + c) W with
  Kt A <= theta A + mu W everywhere collapses to a classical pair (V_2 + A, W) and is excluded by 3(b).
- Weaker exponent: a three-level hierarchy V >= 1, Kt V <= V + lam W, Kt W <= W + mu U, Kt U <= U gives
  B_N <= C N^2 and is not excluded by 1 (W ~ R, U dominating the zero-state defect of R, whose root averages
  stay bounded at ~88 per step at s = 3). That would prove 1 - P_LE(4, N) <= C N^2 F^N, not the target.
- A dominating relaxation of the chain without the climb-and-fall trap (K = 4 analogue of the D-process).
  Resetting all nonadjacent scores to 0 is NOT one: it lowers B_100(root) from 21903 to 12.3 (s = 3), and
  B_n is not monotone in the nonadjacent scores.

## 5. Route (i): space-time ansatz that is not excluded (work in progress, 2026-12-15)
Ansatz V(x, t) = P(x) + t Q(x) + theta^t S(x), with S allowed to be NEGATIVE, theta = 2s/(s^2+1).
V(., t) >= Kt V(., t-1) for all t >= 1 and V(., 0) >= 1 follow from (PROVED, linear in y = theta^{t-1}):
  (C1) Kt Q <= Q, Q >= 0;  (C2) Kt P <= P + Kt Q;  (C3) Kt V0 <= theta V0 + (1 - theta) P + Kt Q with V0 = P + S;
  (C4) V0 >= 1.  Then B_N(root) <= P(root) + N Q(root) + theta^N S(root).
P need not be >= 1 (it can vanish at fallen zero states), so section 1 does not apply to it; if S >= 0 everywhere
the ansatz collapses to a classical pair (V0, Q) and is excluded, so negative S is essential.
Exact facts used for building blocks (PROVED by direct substitution, s-generic):
- theta is the local decay rate near zero states: s^{2 m_1} and m_1 s^{2 m_1} satisfy Kt f = theta f in the bulk,
  and s^{2 m_1} also at zero states whose two children both have minimum 1.
- psi = s^{2 m_1 - 2 m_2 - 2 m_3} satisfies Kt psi = theta psi at every state of the adjacent dynamics (bulk, tie,
  triple tie); it fails only at zero-state swaps that bring a small nonadjacent score into adjacency.
- W_A = s^{3 m_1 - m_2 - m_3} is exactly harmonic on the adjacent dynamics and is s^m on triple ties T_m: the natural
  P (plateau) term; s^{3 m_1 - 2 m_2} is harmonic in bulk and strictly superharmonic at ties (ratio (s+1)/(s^2+1)).
- On the 2-pile system, theta-eigenfunctions (a(m_2) + b(m_2) m_1) s^{2 m_1} with a = 1 exist (b from the tie
  recursion 1 + m b(m+1) = s^{-2}(1 + b(m)(m+1)) + ..., b(m) ~ -1/m): equal to 1 at all zero states.
Next: LP over these blocks (P, Q, S coefficients) on depths 24..80 at s = 3, exact check if feasible.

## 6. Why theta = 2s/(s^2+1) fails in the ansatz (ladder-climb argument, PROVED sketch, s = 3 numbers)
Fallen ladder: states (j, k, k), j = 0..k, top child T_k. C3 + C4 on the ladder with small sources force
g(j) = V0(j)/s^{2j} to be (almost) concave with g(0) >= 1, so V0(k-1, k, k) >= s^{2k-2}/k (gambler's-ruin profile).
Climb T_k -> (k,k,k+1) -> (k,k+1,k+1) -> T_{k+1} has weights u, u, d, so C3 gives
V0(T_k) >= (u^2 d / theta^3) V0(T_{k+1}) - sources, and with V0(T_{k+1}) ~ s^{2k+2}/(k+1) the factor per level is
u^2 d s^2 / theta^3 = 10.1 at s = 3: V0(T_k) = infinity unless P or Q grow like s^{2m} on triple ties, which C2/C1 forbid
(their climb factor u^2 d s^2 = 2.19 > 1). This matches the LP: C4 residual at fallen [0, k, k] states.
Fix: use a slower rate theta' in (theta, 1). On the ladder the profile becomes r1^{m1} with d r1 + u/r1 = theta'
(r1 -> s as theta' -> 1) and the climb factor u^2 d r1 / theta'^3 drops below 1 for theta' > ~0.93 (0.907 at 0.95).

## 7. LP results
s = 3 unless noted; basis: s^{a m1 + b m2 + c m3 + e Y + f inc} x {1, zero, tie, triple, zero-with-incoming-0, min-pair-middle},
1536 terms; inc = nonadjacent score the swap brings next to the min pair; U or Q = mu * (Q4's exact W)). Logs in q2_lyap/st/.
Route (i), V = P + tQ + theta'^t S, total slack:
  depths 24-35: theta' = 0.6: 3.41 (positional) / 65 (Y only); 0.9: 1.11; 0.95: 0.74; 0.98: 0.60 (3 edge states).
  depths 24-43, theta' = 0.98: ~825 (C2 6.6, C3 393 on 1895 states, C4 426 on 1276), interior: bulk [1,2,2] with
  Y = 18-20, near-tie zero states [1,k,k]. s = 2, depths 24-35: 0 (but Q4's W is not exact at s = 2).
Route (ii), V >= 1, Kt V <= V + W, Kt W <= W + mu U: depths 24-35: 0; depths 24-43: 166 (H1 33.5 at middle zero
  states with an incoming 0, e.g. [1,10,1,0,0,10]; H2 45 at large-Y zero states [0,2,2]; H3 87.7 at fallen [0,k,k]).
Multipliers sit at their caps in every run. Conclusion (COMPUTED): neither route closes with this generic basis;
both fail on the same three structures (fallen ladders [0,k,k], middle zero states with incoming 0, large-Y near
triple ties), so a structured construction on the adjacent dynamics is needed rather than a larger basis.
