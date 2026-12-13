import NoisyTournaments.P4.UBChecker

/-! Ranking, K = 7, N = 20: every strategy is strictly below the volume bound (upper-bound
certificate, native evaluation). -/

namespace NoisyTournament.P4.UBD

open NoisyTournament NoisyTournament.Impl

def tblR7_20 : List (Array ℕ) := aboveTable 7
def btR7_20 : Array (Array ℕ) := binomTable 20
def emptyKLR7_20 : KeyLevel := { keys := #[], offs := #[], sb := 0 }

/-- Certificate states (`data/ub/R_7_20.vbt.cert`, lines `r d_0 .. d_(NP-1)`; untrusted). -/
def certR7_20 : String := include_str "../../../data/ub/R_7_20.vbt.cert"

def levelsR7_20 : List KeyLevel :=
  certLevels 7 20 8 (canonKeySig 7 6 720) (parseCert 7 certR7_20)

/-- Native evaluation: the root upper bound is at most `VB - 1`. -/
theorem checkR7_20 :
    verifyU 7 6 (canonSig 7 6 720) (phiRFast 7 (aboveTable 7))
      (vbNat (aboveTable 7) (binomTable 20)) 1 levelsR7_20 [(20, 305265639423)] = true := by
  native_decide

theorem hubR7_20 : hDP (α := Equiv.Perm (Fin 7)) RankCorrect 20 (fun _ _ => 0) ≤ 305265639423 :=
  verifyU_sound (K := 7) (canonSig_spec 7 6 720) (phiRFast_spec 7 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 20 r a ha hd) (by norm_num) (by norm_num) checkR7_20
    (20, 305265639423) (by simp)

/-- The volume bound at R(7,20) is `305265639424/(7! 3^20)` = 19079102464/1098337086315 (kernel). -/
theorem vbR7_20 : (((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 20 (2 ^ 20)
    = ((305265639424 : ℕ) : ℚ) / (((Nat.factorial 7) : ℕ) * 3 ^ 20 : ℚ) :=
  vbR_value (by decide)

/-- **Strictly below the volume bound at R(7,20)**: every horizon-20 ranking strategy has success
`< (1/7!) topSum(2/3, 7!, 20, 2^20)`. -/
theorem belowVB_R_7_20 : ∀ t : Strategy 7 (Equiv.Perm (Fin 7)) 20,
    successR (2 / 3 : ℚ) t
      < (((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 20 (2 ^ 20) := by
  intro t
  have h := (isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 20).1 t
  have hu : (hDP (α := Equiv.Perm (Fin 7)) RankCorrect 20 (fun _ _ => 0) : ℚ) ≤ (305265639423 : ℕ) := by
    exact_mod_cast hubR7_20
  rw [vbR7_20]
  refine lt_of_le_of_lt h ?_
  apply div_lt_div_of_pos_right _ (by positivity)
  calc (hDP (α := Equiv.Perm (Fin 7)) RankCorrect 20 (fun _ _ => 0) : ℚ) ≤ (305265639423 : ℕ) := hu
    _ < ((305265639424 : ℕ) : ℚ) := by norm_num

end NoisyTournament.P4.UBD
