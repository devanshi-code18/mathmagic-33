# Referee verdict: M4 Thm 5' (K=3 error exponent upper bound) 2026-12-13)

SOUND for both R and W, every p: lim -(1/N) log(1 - P) = C_{1/3}(p) = -log(p^(1/3) q^(2/3) + p^(2/3) q^(1/3)). No counterexample; write-up gaps only.
- Thm 6' (relaxed 4-split model): finite check up to |w| <= 30 suffices, no shift argument needed; Lemma B' has a short hand proof in sorted |w| coordinates (5 cases: x>y>z, x>y=z, x=y>z, x=y=z, y=z=0); Lemma A carries over; min margin over 4 splits = min over 3 real games, so relaxed optimum = true optimum and the D-process has the optimal leaf distribution c_N. FIX: replace the "offsets <= 2" remark with the 5 cases.
- Invariants L1, D2, D3 checked by hand for every move type; referee's own D-process (built from the splits, not M4's code): all three hold on every path to N = 140 (M4 checked 44), h in {0,2}; brute force over all 2^14 paths agrees. Slack: 3y <= B_3 + 4 ("+8" can be "+4"). Note B_3 != Phi3; only B_3 <= Phi3 is needed.
- Counting step correct (bijection for fixed switch times; union over (N+1)^3 switch times). D-process leaf counts = c_N for N <= 200. At p = 2/3 bound·e^(NC)/(N+1)^3 stays in [0.8, 1.2] at N = 30..200.
- W case correct: 1 - P_W <= 1 - P_R, lower bound from Thm 5.
=> K = 3 is solved for both objectives: optimal policy (Thm 6), exact values for every N and p (O(N^3) recursion), zero-loss threshold, 3e+3 worst case, and the error exponent, all refereed SOUND.
