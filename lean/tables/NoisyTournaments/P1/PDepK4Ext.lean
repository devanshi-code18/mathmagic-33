import NoisyTournaments.P1.PDepK4
import NoisyTournaments.P1.LexK4N22
import NoisyTournaments.P1.LexK4N23
import NoisyTournaments.P1.LexK4N24
import NoisyTournaments.P1.LexK4N25
import NoisyTournaments.P1.LexK4N26
import NoisyTournaments.Tables.Ext.R4_21_26

/-!
# p-dependence for K = 4, N = 22..26 (native; beyond P1(a))

For each N = 22, ..., 26 no horizon-N ranking strategy for 4 players is optimal at both
`p = 2/3` and `p = 9/10` (T5: K = 4 is p-dependent at N = 20 and every N in 22..50).
-/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.P1


/-- K = 4, N = 22: no horizon-22 ranking strategy is optimal at both `p = 2/3` and `p = 9/10`
(best success at 2/3 among 9/10-optimal strategies: 315558526976/(24·3^22) < optimum 4382892032/10460353203). -/
theorem K4_N22_no_common_optimal :
    ¬ ∃ t : Strategy 4 (Equiv.Perm (Fin 4)) 22, OptimalAtR (2 / 3 : ℚ) t ∧ OptimalAtR (9 / 10 : ℚ) t := by
  have h := lex_pdep (K := 4) (F := ℚ) (9, 1) (2, 1) (by norm_num) (by norm_num) (by norm_num) 22
    lexDP_K4_N22_910_23 (vB := 4382892032 / 10460353203) (by rw [ratio_23]; exact Tables.Ext.optR_4_22)
    (by norm_num [Nat.factorial])
  rw [ratio_910, ratio_23] at h
  rintro ⟨t, h23, h910⟩
  exact h ⟨t, h910, h23⟩


/-- K = 4, N = 23: no horizon-23 ranking strategy is optimal at both `p = 2/3` and `p = 9/10`
(best success at 2/3 among 9/10-optimal strategies: 978155601920/(24·3^23) < optimum 122269908992/282429536481). -/
theorem K4_N23_no_common_optimal :
    ¬ ∃ t : Strategy 4 (Equiv.Perm (Fin 4)) 23, OptimalAtR (2 / 3 : ℚ) t ∧ OptimalAtR (9 / 10 : ℚ) t := by
  have h := lex_pdep (K := 4) (F := ℚ) (9, 1) (2, 1) (by norm_num) (by norm_num) (by norm_num) 23
    lexDP_K4_N23_910_23 (vB := 122269908992 / 282429536481) (by rw [ratio_23]; exact Tables.Ext.optR_4_23)
    (by norm_num [Nat.factorial])
  rw [ratio_910, ratio_23] at h
  rintro ⟨t, h23, h910⟩
  exact h ⟨t, h910, h23⟩


/-- K = 4, N = 24: no horizon-24 ranking strategy is optimal at both `p = 2/3` and `p = 9/10`
(best success at 2/3 among 9/10-optimal strategies: 3027302088704/(24·3^24) < optimum 42047504384/94143178827). -/
theorem K4_N24_no_common_optimal :
    ¬ ∃ t : Strategy 4 (Equiv.Perm (Fin 4)) 24, OptimalAtR (2 / 3 : ℚ) t ∧ OptimalAtR (9 / 10 : ℚ) t := by
  have h := lex_pdep (K := 4) (F := ℚ) (9, 1) (2, 1) (by norm_num) (by norm_num) (by norm_num) 24
    lexDP_K4_N24_910_23 (vB := 42047504384 / 94143178827) (by rw [ratio_23]; exact Tables.Ext.optR_4_24)
    (by norm_num [Nat.factorial])
  rw [ratio_910, ratio_23] at h
  rintro ⟨t, h23, h910⟩
  exact h ⟨t, h910, h23⟩


/-- K = 4, N = 25: no horizon-25 ranking strategy is optimal at both `p = 2/3` and `p = 9/10`
(best success at 2/3 among 9/10-optimal strategies: 9355624710144/(24·3^25) < optimum 1169461018624/2541865828329). -/
theorem K4_N25_no_common_optimal :
    ¬ ∃ t : Strategy 4 (Equiv.Perm (Fin 4)) 25, OptimalAtR (2 / 3 : ℚ) t ∧ OptimalAtR (9 / 10 : ℚ) t := by
  have h := lex_pdep (K := 4) (F := ℚ) (9, 1) (2, 1) (by norm_num) (by norm_num) (by norm_num) 25
    lexDP_K4_N25_910_23 (vB := 1169461018624 / 2541865828329) (by rw [ratio_23]; exact Tables.Ext.optR_4_25)
    (by norm_num [Nat.factorial])
  rw [ratio_910, ratio_23] at h
  rintro ⟨t, h23, h910⟩
  exact h ⟨t, h910, h23⟩


/-- K = 4, N = 26: no horizon-26 ranking strategy is optimal at both `p = 2/3` and `p = 9/10`
(best success at 2/3 among 9/10-optimal strategies: 28877516439552/(24·3^26) < optimum 3609842647040/7625597484987). -/
theorem K4_N26_no_common_optimal :
    ¬ ∃ t : Strategy 4 (Equiv.Perm (Fin 4)) 26, OptimalAtR (2 / 3 : ℚ) t ∧ OptimalAtR (9 / 10 : ℚ) t := by
  have h := lex_pdep (K := 4) (F := ℚ) (9, 1) (2, 1) (by norm_num) (by norm_num) (by norm_num) 26
    lexDP_K4_N26_910_23 (vB := 3609842647040 / 7625597484987) (by rw [ratio_23]; exact Tables.Ext.optR_4_26)
    (by norm_num [Nat.factorial])
  rw [ratio_910, ratio_23] at h
  rintro ⟨t, h23, h910⟩
  exact h ⟨t, h910, h23⟩

end NoisyTournament.P1.Results
