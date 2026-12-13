import NoisyTournaments.Tables.R2
import NoisyTournaments.Tables.R3
import NoisyTournaments.Tables.R4
import NoisyTournaments.Tables.R5
import NoisyTournaments.Tables.R6
import NoisyTournaments.Tables.W2
import NoisyTournaments.Tables.W3
import NoisyTournaments.Tables.W4
import NoisyTournaments.Tables.W2z
import NoisyTournaments.Tables.W3z
import NoisyTournaments.Tables.W4z
import NoisyTournaments.Tables.W5z
import NoisyTournaments.Tables.W6z
import NoisyTournaments.Tables.W7z
import NoisyTournaments.Tables.W5
import NoisyTournaments.Tables.W6
import NoisyTournaments.Tables.W7

/-! Friedman's published best-known values (Math Magic, Feb 2020): all 118 are the exact optima. -/

namespace NoisyTournament.Tables

/-- Friedman's ranking table: (K, N, value), K = 2..6, N = 0..7. -/
def friedmanR : List (ℕ × ℕ × ℚ) :=
  [(2, 0, (1 / 2 : ℚ)),
  (2, 1, (2 / 3 : ℚ)),
  (2, 2, (2 / 3 : ℚ)),
  (2, 3, (20 / 27 : ℚ)),
  (2, 4, (20 / 27 : ℚ)),
  (2, 5, (64 / 81 : ℚ)),
  (2, 6, (64 / 81 : ℚ)),
  (2, 7, (1808 / 2187 : ℚ)),
  (3, 0, (1 / 6 : ℚ)),
  (3, 1, (2 / 9 : ℚ)),
  (3, 2, (8 / 27 : ℚ)),
  (3, 3, (28 / 81 : ℚ)),
  (3, 4, (88 / 243 : ℚ)),
  (3, 5, (296 / 729 : ℚ)),
  (3, 6, (944 / 2187 : ℚ)),
  (3, 7, (2992 / 6561 : ℚ)),
  (4, 0, (1 / 24 : ℚ)),
  (4, 1, (1 / 18 : ℚ)),
  (4, 2, (2 / 27 : ℚ)),
  (4, 3, (8 / 81 : ℚ)),
  (4, 4, (32 / 243 : ℚ)),
  (4, 5, (112 / 729 : ℚ)),
  (4, 6, (352 / 2187 : ℚ)),
  (4, 7, (1216 / 6561 : ℚ)),
  (5, 0, (1 / 120 : ℚ)),
  (5, 1, (1 / 90 : ℚ)),
  (5, 2, (2 / 135 : ℚ)),
  (5, 3, (8 / 405 : ℚ)),
  (5, 4, (32 / 1215 : ℚ)),
  (5, 5, (128 / 3645 : ℚ)),
  (5, 6, (512 / 10935 : ℚ)),
  (5, 7, (1984 / 32805 : ℚ)),
  (6, 0, (1 / 720 : ℚ)),
  (6, 1, (1 / 540 : ℚ)),
  (6, 2, (1 / 405 : ℚ)),
  (6, 3, (4 / 1215 : ℚ)),
  (6, 4, (16 / 3645 : ℚ)),
  (6, 5, (64 / 10935 : ℚ)),
  (6, 6, (256 / 32805 : ℚ)),
  (6, 7, (1024 / 98415 : ℚ))]

/-- Friedman's winner table: (K, N, value), K = 2..7, N = 0..12. -/
def friedmanW : List (ℕ × ℕ × ℚ) :=
  [(2, 0, (1 / 2 : ℚ)),
  (2, 1, (2 / 3 : ℚ)),
  (2, 2, (2 / 3 : ℚ)),
  (2, 3, (20 / 27 : ℚ)),
  (2, 4, (20 / 27 : ℚ)),
  (2, 5, (64 / 81 : ℚ)),
  (2, 6, (64 / 81 : ℚ)),
  (2, 7, (1808 / 2187 : ℚ)),
  (2, 8, (1808 / 2187 : ℚ)),
  (2, 9, (16832 / 19683 : ℚ)),
  (2, 10, (16832 / 19683 : ℚ)),
  (2, 11, (640 / 729 : ℚ)),
  (2, 12, (640 / 729 : ℚ)),
  (3, 0, (1 / 3 : ℚ)),
  (3, 1, (4 / 9 : ℚ)),
  (3, 2, (14 / 27 : ℚ)),
  (3, 3, (44 / 81 : ℚ)),
  (3, 4, (140 / 243 : ℚ)),
  (3, 5, (148 / 243 : ℚ)),
  (3, 6, (1376 / 2187 : ℚ)),
  (3, 7, (4304 / 6561 : ℚ)),
  (3, 8, (13256 / 19683 : ℚ)),
  (3, 9, (13664 / 19683 : ℚ)),
  (3, 10, (41936 / 59049 : ℚ)),
  (3, 11, (128848 / 177147 : ℚ)),
  (3, 12, (1182112 / 1594323 : ℚ)),
  (4, 0, (1 / 4 : ℚ)),
  (4, 1, (1 / 3 : ℚ)),
  (4, 2, (7 / 18 : ℚ)),
  (4, 3, (4 / 9 : ℚ)),
  (4, 4, (38 / 81 : ℚ)),
  (4, 5, (40 / 81 : ℚ)),
  (4, 6, (1124 / 2187 : ℚ)),
  (4, 7, (392 / 729 : ℚ)),
  (4, 8, (10936 / 19683 : ℚ)),
  (4, 9, (3776 / 6561 : ℚ)),
  (4, 10, (104984 / 177147 : ℚ)),
  (4, 11, (4000 / 6561 : ℚ)),
  (4, 12, (332528 / 531441 : ℚ)),
  (5, 0, (1 / 5 : ℚ)),
  (5, 1, (4 / 15 : ℚ)),
  (5, 2, (14 / 45 : ℚ)),
  (5, 3, (16 / 45 : ℚ)),
  (5, 4, (52 / 135 : ℚ)),
  (5, 5, (1496 / 3645 : ℚ)),
  (5, 6, (944 / 2187 : ℚ)),
  (5, 7, (986 / 2187 : ℚ)),
  (5, 8, (3085 / 6561 : ℚ)),
  (5, 9, (143816 / 295245 : ℚ)),
  (5, 10, (447236 / 885735 : ℚ)),
  (5, 11, (276712 / 531441 : ℚ)),
  (5, 12, (4276042 / 7971615 : ℚ)),
  (6, 0, (1 / 6 : ℚ)),
  (6, 1, (2 / 9 : ℚ)),
  (6, 2, (7 / 27 : ℚ)),
  (6, 3, (8 / 27 : ℚ)),
  (6, 4, (26 / 81 : ℚ)),
  (6, 5, (28 / 81 : ℚ)),
  (6, 6, (268 / 729 : ℚ)),
  (6, 7, (7624 / 19683 : ℚ)),
  (6, 8, (296 / 729 : ℚ)),
  (6, 9, (124736 / 295245 : ℚ)),
  (6, 10, (1164556 / 2657205 : ℚ)),
  (6, 11, (3616384 / 7971615 : ℚ)),
  (6, 12, (11194744 / 23914845 : ℚ)),
  (7, 0, (1 / 7 : ℚ)),
  (7, 1, (4 / 21 : ℚ)),
  (7, 2, (2 / 9 : ℚ)),
  (7, 3, (16 / 63 : ℚ)),
  (7, 4, (52 / 189 : ℚ)),
  (7, 5, (8 / 27 : ℚ)),
  (7, 6, (20 / 63 : ℚ)),
  (7, 7, (572 / 1701 : ℚ)),
  (7, 8, (243823 / 688905 : ℚ)),
  (7, 9, (5680 / 15309 : ℚ)),
  (7, 10, (1436096 / 3720087 : ℚ)),
  (7, 11, (4470392 / 11160261 : ℚ)),
  (7, 12, (13874431 / 33480783 : ℚ))]

/-- Every entry of Friedman's R table is the exact optimum (p = 2/3, horizon exactly N). -/
theorem friedmanR_exact : ∀ e ∈ friedmanR, IsOptimalR (2 / 3 : ℚ) e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [friedmanR, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [optR_2_0, optR_2_1, optR_2_2, optR_2_3, optR_2_4, optR_2_5, optR_2_6, optR_2_7, optR_3_0, optR_3_1, optR_3_2, optR_3_3, optR_3_4, optR_3_5, optR_3_6, optR_3_7, optR_4_0, optR_4_1, optR_4_2, optR_4_3, optR_4_4, optR_4_5, optR_4_6, optR_4_7, optR_5_0, optR_5_1, optR_5_2, optR_5_3, optR_5_4, optR_5_5, optR_5_6, optR_5_7, optR_6_0, optR_6_1, optR_6_2, optR_6_3, optR_6_4, optR_6_5, optR_6_6, optR_6_7]

/-- Every entry of Friedman's W table is the exact optimum (p = 2/3, horizon exactly N). -/
theorem friedmanW_exact : ∀ e ∈ friedmanW, IsOptimalW (2 / 3 : ℚ) e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [friedmanW, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [optW_2_0, optW_2_1, optW_2_2, optW_2_3, optW_2_4, optW_2_5, optW_2_6, optW_2_7, optW_2_8, optW_2_9, optW_2_10, optW_2_11, optW_2_12, optW_3_0, optW_3_1, optW_3_2, optW_3_3, optW_3_4, optW_3_5, optW_3_6, optW_3_7, optW_3_8, optW_3_9, optW_3_10, optW_3_11, optW_3_12, optW_4_0, optW_4_1, optW_4_2, optW_4_3, optW_4_4, optW_4_5, optW_4_6, optW_4_7, optW_4_8, optW_4_9, optW_4_10, optW_4_11, optW_4_12, optW_5_0, optW_5_1, optW_5_2, optW_5_3, optW_5_4, optW_5_5, optW_5_6, optW_5_7, optW_5_8, optW_5_9, optW_5_10, optW_5_11, optW_5_12, optW_6_0, optW_6_1, optW_6_2, optW_6_3, optW_6_4, optW_6_5, optW_6_6, optW_6_7, optW_6_8, optW_6_9, optW_6_10, optW_6_11, optW_6_12, optW_7_0, optW_7_1, optW_7_2, optW_7_3, optW_7_4, optW_7_5, optW_7_6, optW_7_7, optW_7_8, optW_7_9, optW_7_10, optW_7_11, optW_7_12]

theorem friedman_count : friedmanR.length + friedmanW.length = 118 := by decide

end NoisyTournament.Tables
