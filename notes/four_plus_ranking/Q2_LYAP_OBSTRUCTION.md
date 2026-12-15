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
