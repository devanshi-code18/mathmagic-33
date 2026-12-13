import NoisyTournaments.P1.LexChecker
import NoisyTournaments.Tables.Ext.R4_8_20

/-!
# P1(a): p-dependence for K = 4, N = 20 (ranking)

No horizon-20 strategy for 4 players is optimal at both `p = 2/3` and `p = 9/10`.
Native evaluation (`native_decide`) of the verified lexicographic checker `lverify_sound`.
-/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.P1

/-- Lexicographic optimum at the root, K = 4, N = 20: maximise the value at `p = 9/10`
(`V_A`, over `4!·10^20`), then the value at `p = 2/3` (`V_B`, over `4!·3^20`). -/
theorem lexDP_K4_N20_910_23 :
    lexDP (K := 4) (9, 1) (2, 1) 20 (fun _ _ => 0) = toLex (2380731887815058366784, 32683524096) := by
  have h := lverify_sound (K := 4) (9, 1) (2, 1) (by norm_num) (base := 0) (canonFn_spec 4)
    (lleaf_spec (9, 1) (2, 1))
    (T := lbuild 4 9 2 0 (lleaf 9 1 2 1 (lexTable 4)) [(20, zeroSt 4)])
    (vals := [(20, zeroSt 4, (2380731887815058366784, 32683524096))]) (by native_decide)
  have := h _ (List.mem_singleton_self _) (by simp [zeroSt])
  rwa [toNet_zeroSt] at this

/-- Lexicographic optimum at the root, K = 4, N = 20: maximise the value at `p = 2/3`, then at
`p = 9/10`. -/
theorem lexDP_K4_N20_23_910 :
    lexDP (K := 4) (2, 1) (9, 1) 20 (fun _ _ => 0) = toLex (32684048384, 2380729772982689197056) := by
  have h := lverify_sound (K := 4) (2, 1) (9, 1) (by norm_num) (base := 0) (canonFn_spec 4)
    (lleaf_spec (2, 1) (9, 1))
    (T := lbuild 4 2 9 0 (lleaf 2 1 9 1 (lexTable 4)) [(20, zeroSt 4)])
    (vals := [(20, zeroSt 4, (32684048384, 2380729772982689197056))]) (by native_decide)
  have := h _ (List.mem_singleton_self _) (by simp [zeroSt])
  rwa [toNet_zeroSt] at this

lemma ratio_910 : (((9, 1) : ℕ × ℕ).1 : ℚ) / (((9, 1) : ℕ × ℕ).1 + ((9, 1) : ℕ × ℕ).2) = 9 / 10 := by
  norm_num

lemma ratio_23 : (((2, 1) : ℕ × ℕ).1 : ℚ) / (((2, 1) : ℕ × ℕ).1 + ((2, 1) : ℕ × ℕ).2) = 2 / 3 := by
  norm_num

/-- **P1(a), K = 4, N = 20.** No horizon-20 ranking strategy for 4 players is optimal at both
`p = 2/3` and `p = 9/10`. -/
theorem K4_N20_no_common_optimal :
    ¬ ∃ t : Strategy 4 (Equiv.Perm (Fin 4)) 20, OptimalAtR (2 / 3 : ℚ) t ∧ OptimalAtR (9 / 10 : ℚ) t := by
  have h := lex_pdep (K := 4) (F := ℚ) (9, 1) (2, 1) (by norm_num) (by norm_num) (by norm_num) 20
    lexDP_K4_N20_910_23 (vB := 4085506048 / 10460353203) (by rw [ratio_23]; exact Tables.Ext.optR_4_20)
    (by norm_num [Nat.factorial])
  rw [ratio_910, ratio_23] at h
  rintro ⟨t, h23, h910⟩
  exact h ⟨t, h910, h23⟩

/-- **P1(a), K = 4, N = 20, exact values.** The optimum at `p = 9/10` is
`2380731887815058366784/(4!·10^20)`; some strategy optimal at `9/10` has success
`32683524096/(4!·3^20)` at `p = 2/3`, and every strategy optimal at `9/10` has success at most
that at `p = 2/3`, strictly below the optimum `32684048384/(4!·3^20)` at `2/3` (LA's
`optR_4_20`). -/
theorem K4_N20_best_23_among_910_optimal :
    IsOptimalR (9 / 10 : ℚ) 4 20 (2380731887815058366784 / (24 * 10 ^ 20)) ∧
    (∃ t : Strategy 4 (Equiv.Perm (Fin 4)) 20, OptimalAtR (9 / 10 : ℚ) t ∧
      successR (2 / 3 : ℚ) t = 32683524096 / (24 * 3 ^ 20)) ∧
    (∀ t : Strategy 4 (Equiv.Perm (Fin 4)) 20, OptimalAtR (9 / 10 : ℚ) t →
      successR (2 / 3 : ℚ) t ≤ 32683524096 / (24 * 3 ^ 20)) ∧
    (32683524096 / (24 * 3 ^ 20) : ℚ) < 32684048384 / (24 * 3 ^ 20) ∧
    IsOptimalR (2 / 3 : ℚ) 4 20 (32684048384 / (24 * 3 ^ 20)) := by
  have h := lex_best (K := 4) (F := ℚ) (9, 1) (2, 1) (by norm_num) (by norm_num) (by norm_num) 20
    lexDP_K4_N20_910_23
  rw [ratio_910, ratio_23] at h
  have e1 : ((2380731887815058366784 : ℕ) : ℚ) / ((Nat.factorial 4 : ℕ) * (((9, 1) : ℕ × ℕ).1 + ((9, 1) : ℕ × ℕ).2 : ℚ) ^ 20)
      = 2380731887815058366784 / (24 * 10 ^ 20) := by norm_num [Nat.factorial]
  have e2 : ((32683524096 : ℕ) : ℚ) / ((Nat.factorial 4 : ℕ) * (((2, 1) : ℕ × ℕ).1 + ((2, 1) : ℕ × ℕ).2 : ℚ) ^ 20)
      = 32683524096 / (24 * 3 ^ 20) := by norm_num [Nat.factorial]
  rw [e1, e2] at h
  refine ⟨h.1, h.2.1, h.2.2, by norm_num, ?_⟩
  have := Tables.Ext.optR_4_20
  convert this using 1
  norm_num

/-- **P1(a), K = 4, N = 20, reverse direction.** Every strategy optimal at `p = 2/3` has success
at most `2380729772982689197056/(4!·10^20)` at `p = 9/10`, strictly below the optimum there;
the bound is attained by a strategy optimal at `2/3`. -/
theorem K4_N20_best_910_among_23_optimal :
    (∃ t : Strategy 4 (Equiv.Perm (Fin 4)) 20, OptimalAtR (2 / 3 : ℚ) t ∧
      successR (9 / 10 : ℚ) t = 2380729772982689197056 / (24 * 10 ^ 20)) ∧
    (∀ t : Strategy 4 (Equiv.Perm (Fin 4)) 20, OptimalAtR (2 / 3 : ℚ) t →
      successR (9 / 10 : ℚ) t ≤ 2380729772982689197056 / (24 * 10 ^ 20)) ∧
    (2380729772982689197056 / (24 * 10 ^ 20) : ℚ) < 2380731887815058366784 / (24 * 10 ^ 20) := by
  have h := lex_best (K := 4) (F := ℚ) (2, 1) (9, 1) (by norm_num) (by norm_num) (by norm_num) 20
    lexDP_K4_N20_23_910
  rw [ratio_910, ratio_23] at h
  have e2 : ((2380729772982689197056 : ℕ) : ℚ) / ((Nat.factorial 4 : ℕ) * (((9, 1) : ℕ × ℕ).1 + ((9, 1) : ℕ × ℕ).2 : ℚ) ^ 20)
      = 2380729772982689197056 / (24 * 10 ^ 20) := by norm_num [Nat.factorial]
  rw [e2] at h
  exact ⟨h.2.1, h.2.2, by norm_num⟩

end NoisyTournament.P1.Results
