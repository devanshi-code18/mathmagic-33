# M5 notes: beyond exact DP (Math Magic #33)

Conventions: K players, N games, better player wins w.p. 2/3. Leaf numerator for a result set: R: max_s 2^{#games consistent with s}; W: max_x sum_{s: top x} 2^{#consistent}. Value = sum over the 2^N leaves / (K! 3^N). All values exact integers/rationals.

## Tools
- `mm.c`: canonical states (individualization-refinement + twin pruning), modes `exact` (full DP), `restr m` (DP restricted to games among the top-m players by posterior top-mass, ties included; value is that of a real strategy), `bound D` (DP to depth D, frontier volume bound), `bb [D]` (branch and bound, frontier volume bound, actions pruned by child bounds; D=N gives the exact optimum). JSON dump: `./mm R|W K N mode param 0 file.json`.
- `pdp.c`: multithreaded level-synchronous DP to depth D, frontier volume bound (exact when D=N). `./pdp W K N D threads E`: levels > D-E evaluated on the fly.
- `replay.py`: independent exact replay of a JSON strategy (raw win counts, no canonical forms, no memo).
- `vbound.py`, `cbound.py`: root volume bound, class bound.

## Upper bound 1: volume bound (PROVED)
Fix a strategy and a true order s. Given s each game is consistent (prob 2/3) or an upset (1/3), and leaves are in bijection with upset patterns in {0,1}^N, so P(leaf | s) = 2^{N-j}/3^N with exactly C(N,j) leaves at j upsets.
- R: P = (1/K!) sum_s sum_{leaves guessed s} P(leaf|s) <= (1/K!) sum_s F(n_s), n_s = #leaves guessed s, sum n_s = 2^N, F(n) = sum of the n largest entries of {2^{N-j}/3^N, mult C(N,j)}. F is concave piecewise linear with integer breakpoints, so
  VB_R = (sum of the 2^N largest entries of {2^{N-j}, mult K!·C(N,j)}) / (K! 3^N).
- W: same with n_x = #leaves guessed x shared by the (K-1)! orders with top x:
  VB_W = (sum of the 2^N largest entries of {(K-1)! 2^{N-j}, mult K·C(N,j)}) / (K! 3^N).
- From any state with posterior numerators w_s and r games left the same argument gives B(state, r) (R: entries w_s 2^{r-j}, mult C(r,j); W: entries M_x 2^{r-j}, M_x = sum_{s top x} w_s). B is excessive: B(state, r) >= B(child+, r-1) + B(child-, r-1) for every game (split each order's binomial multiset by the first game). Hence max over the first D games of sum of B at depth D is an upper bound, non-increasing in D (modes `bound`, `bb`, `pdp`).

## Upper bound 2: class bound for W (PROVED)
For a reference order sigma and player z let s_z(sigma) = z moved to the top of sigma. Each order s equals s_z(sigma) for exactly K pairs (z = top(s), sigma = s with z re-inserted anywhere), so
P(correct) = (1/(K·K!)) sum_sigma sum_z P(guess z | s_z(sigma)) <= (1/(K·K!)) sum_sigma sum_leaves max_z P(leaf | s_z(sigma)).
P(leaf | s_z) = P(leaf | sigma)·2^{phi_z}, phi_z = (#z beat players above z in sigma) - (#players above z beat z) (phi_top = 0). Under sigma every game is a test of its lower player (lower wins w.p. 1/3, phi_lower += ±1), so for every strategy the inner sum is at most
R(K,N) = max over adaptive testing policies of E[2^{max(0, max_z phi_z)}]  (exact small DP over sorted phi vectors),
and P <= R(K,N)/K. Equivalent genie: reveal s with its top player re-inserted at a uniformly random position. Exact for K=2 and (K,N)=(3,2); for K >= 5 much tighter than VB at the root (W(7,12): CB 0.4603, VB 0.5310, optimum 0.4144). Non-uniform re-insertion weights do not help (checked).

## R: consistent regime (PROVED)
R(K,N) = (4/3)^N/K! (the trivial bound, = VB when 2^N <= K!) iff some strategy keeps every leaf consistent, i.e. never plays a pair already ordered by transitivity before game N on any path. Let T_K = max such N: T_6 = 9, T_7 = 11, T_8 = 14, T_9 >= 17, T_10 >= 16 (equality of DP/BB value with the trivial bound; strictly below at N = T_K + 1 for K = 6,7,8).

## Min-loss search (mode `ml`)
IDA* on the telescoped losses: ml(state, r, B) = exact minimum total loss if <= B, else a lower bound > B; value = VB(root) - min loss. Independent route to exact optima (agrees with DP/BB on R(6,13), R(6,14), R(7,12), R(7,16), R(8,15)). Efficient when VB is nearly attained (R); useless for W (VB slack too large).

## Parallel depth-D DP (`pdp.c`, run via wrapper `pdp`)
Levels 0..D-E stored (lock-free open addressing, canonical keys), forward generation then backward values; last E levels evaluated on the fly with actions ordered by child VB and pruned when the VB sum cannot beat the best (VB excessive), early exit when an action reaches the state's own VB; lazy concurrent memo for the first on-the-fly level (FMLOG = log2 slots). D = N gives the exact optimum.

## creplay.c
Independent streaming C replay of strategy JSON (raw counts, own subset DP), for trees too large for replay.py.

## Structure observations (CHECKED on the cases listed)
- W: restricting every game to the current top-m players by posterior top-probability (ties at the cut included) loses nothing for m=3 at W(8,13), W(9,12), W(9,13), W(10,12), W(10,13); m=4 at W(8,12), W(9,14); m=5 at W(7,12); m=6 at W(8,14) (m=4: 3.5e-5 below, m=5: 1.3e-6 below). So optimal W strategies concentrate games on the few leading candidates, but not always on the top 3.
- R: in the consistent regime the optimum is any strategy that never compares an already-ordered pair (T_K above). Beyond it, wherever R = VB the strategy is a perfect comparison code: every game on it is VB-additive; in all K >= 6 cases found the VB radius is 1, i.e. every order has its own consistent leaf and every other leaf is at upset distance exactly 1.
