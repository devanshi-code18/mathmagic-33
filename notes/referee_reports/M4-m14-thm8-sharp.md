# Referee verdict: M4 sharpened Thm 8, N_4(e) <= 4e+5 2026-12-13)

SOUND, computer-assisted. With the max-finding lower bound: 4e+3 <= N_4(e) <= 4e+5 for every e.
- (1) Adversary choosing the concretization type is sound for an upper bound (induction on games left; each concrete step equals the step of a stand-in state with the same "gap exactly 3 or >= 4" pattern; M13 exactness fact holds for all three adjacent pairs). Abstract graph built with 4 and with 7 for ">= 4": identical edges and identical values on all 1.37M states for r <= 60.
- (2) Periodicity: V_46 = V_42 on all states gives V_(r+4) = V_r for r >= 42; N <= 45 computed directly; V_N(start) for N ≡ 1 mod 4 is 2 up to N = 17 and 8 from N = 21 on.
- (3) Algebra: G = 2S_(2) - N = (Q - 2N)/2 - m; V <= 8 => G <= 4; G ≡ N mod 4 => G <= 1 at N = 4e+5 => u_(2) >= e+1.
- (4) Referee rebuild (parallel expansion, value iteration in C): 1,367,380 states (matches), V_r(start) matches M4 entry for entry, period-4 from r = 46.
- Concrete check of the derived policy, exhaustive for N = 4e+5, e <= 10 (N <= 45): G <= 1 at every end state, equality reached.
- Horizon-free 4e+6 certificate with clip 4: 869,428 states, potential 10 (matches).
Open: lower bound 4e+5 (exact search confirms N_4(e) = 4e+5 for e <= 4).
