import NoisyTournaments.P4.UBChecker
import P4PKernel
import NoisyTournaments.P4.CanonIR
import NoisyTournaments.P4.HistVB

/-! Ranking, K = 10, N = 26: every strategy is strictly below the volume bound (upper-bound
certificate, native evaluation). -/

namespace NoisyTournament.P4.UBD

open NoisyTournament NoisyTournament.Impl

def btR10_26 : Array (Array ℕ) := binomTable 26
def emptyKLR10_26 : KeyLevel := { keys := #[], offs := #[], sb := 0 }

/-- Certificate states (`data/ub/R_10_26.vbt.fcert`, lines `r d_0 .. d_(NP-1)`; untrusted). -/
def certR10_26 : String := include_str "../../../data/ub/R_10_26.vbt.fcert"

def levelsR10_26 : List KeyLevel :=
  certLevels 10 26 14 (canonKeyIR 10 6 100000) (parseCertFixed 10 certR10_26)

/-- Native evaluation: the root upper bound is at most `VB - 1`. -/
theorem checkR10_26 :
    verifyU 10 6 (canonIR 10 6 100000) (fun a => phiRFast 10 (aboveTable 10) a)
      (vbHist 10 (binomTable 26)) 2 levelsR10_26 [(26, 2373562136526847)] = true := by
  native_decide

theorem hubR10_26 : hDP (α := Equiv.Perm (Fin 10)) RankCorrect 26 (fun _ _ => 0) ≤ 2373562136526847 :=
  verifyU_sound (K := 10) (canonIR_spec 10 6 100000) (phiRFast_spec 10 (by norm_num))
    (fun r a ha hd => vbHist_ge (by norm_num) 26 r a ha hd) (by norm_num) (by norm_num) checkR10_26
    (26, 2373562136526847) (by simp)

/-- The volume bound at R(10,26) is `2373562136526848/(10! 3^26)` = 9271727095808/36030948116563575 (kernel). -/
theorem vbR10_26 : (((Nat.factorial 10) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 10) 26 (2 ^ 26)
    = ((2373562136526848 : ℕ) : ℚ) / (((Nat.factorial 10) : ℕ) * 3 ^ 26 : ℚ) :=
  vbR_value (by decide)

/-- **Strictly below the volume bound at R(10,26)**: every horizon-26 ranking strategy has success
`< (1/10!) topSum(2/3, 10!, 26, 2^26)`. -/
theorem belowVB_R_10_26 : ∀ t : Strategy 10 (Equiv.Perm (Fin 10)) 26,
    successR (2 / 3 : ℚ) t
      < (((Nat.factorial 10) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 10) 26 (2 ^ 26) := by
  intro t
  have h := (isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 10)) RankCorrect (by norm_num) 26).1 t
  have hu : (hDP (α := Equiv.Perm (Fin 10)) RankCorrect 26 (fun _ _ => 0) : ℚ) ≤ (2373562136526847 : ℕ) := by
    exact_mod_cast hubR10_26
  rw [vbR10_26]
  refine lt_of_le_of_lt h ?_
  apply div_lt_div_of_pos_right _ (by positivity)
  calc (hDP (α := Equiv.Perm (Fin 10)) RankCorrect 26 (fun _ _ => 0) : ℚ) ≤ (2373562136526847 : ℕ) := hu
    _ < ((2373562136526848 : ℕ) : ℚ) := by norm_num

end NoisyTournament.P4.UBD
