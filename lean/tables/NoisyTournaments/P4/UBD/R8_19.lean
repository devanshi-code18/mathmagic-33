import NoisyTournaments.P4.UBChecker
import P4PKernel

/-! Ranking, K = 8, N = 19: every strategy is strictly below the volume bound (upper-bound
certificate, native evaluation). -/

namespace NoisyTournament.P4.UBD

open NoisyTournament NoisyTournament.Impl

def tblR8_19 : List (Array ℕ) := aboveTable 8
def btR8_19 : Array (Array ℕ) := binomTable 19
def emptyKLR8_19 : KeyLevel := { keys := #[], offs := #[], sb := 0 }

/-- Certificate states (`data/ub/R_8_19.vbt.fcert`, lines `r d_0 .. d_(NP-1)`; untrusted). -/
def certR8_19 : String := include_str "../../../data/ub/R_8_19.vbt.fcert"

def levelsR8_19 : List KeyLevel :=
  certLevels 8 19 14 (canonKeySig 8 6 720) (parseCertFixed 8 certR8_19)

/-- Native evaluation: the root upper bound is at most `VB - 1`. -/
theorem checkR8_19 :
    verifyU 8 6 (canonSig 8 6 720) (phiRFast 8 (aboveTable 8))
      (vbNat (aboveTable 8) (binomTable 19)) 4 levelsR8_19 [(19, 148008599551)] = true := by
  native_decide

theorem hubR8_19 : hDP (α := Equiv.Perm (Fin 8)) RankCorrect 19 (fun _ _ => 0) ≤ 148008599551 :=
  verifyU_sound (K := 8) (canonSig_spec 8 6 720) (phiRFast_spec 8 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 19 r a ha hd) (by norm_num) (by norm_num) checkR8_19
    (19, 148008599551) (by simp)

/-- The volume bound at R(8,19) is `148008599552/(8! 3^19)` = 1156317184/366112362105 (kernel). -/
theorem vbR8_19 : (((Nat.factorial 8) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 8) 19 (2 ^ 19)
    = ((148008599552 : ℕ) : ℚ) / (((Nat.factorial 8) : ℕ) * 3 ^ 19 : ℚ) :=
  vbR_value (by decide)

/-- **Strictly below the volume bound at R(8,19)**: every horizon-19 ranking strategy has success
`< (1/8!) topSum(2/3, 8!, 19, 2^19)`. -/
theorem belowVB_R_8_19 : ∀ t : Strategy 8 (Equiv.Perm (Fin 8)) 19,
    successR (2 / 3 : ℚ) t
      < (((Nat.factorial 8) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 8) 19 (2 ^ 19) := by
  intro t
  have h := (isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 8)) RankCorrect (by norm_num) 19).1 t
  have hu : (hDP (α := Equiv.Perm (Fin 8)) RankCorrect 19 (fun _ _ => 0) : ℚ) ≤ (148008599551 : ℕ) := by
    exact_mod_cast hubR8_19
  rw [vbR8_19]
  refine lt_of_le_of_lt h ?_
  apply div_lt_div_of_pos_right _ (by positivity)
  calc (hDP (α := Equiv.Perm (Fin 8)) RankCorrect 19 (fun _ _ => 0) : ℚ) ≤ (148008599551 : ℕ) := hu
    _ < ((148008599552 : ℕ) : ℚ) := by norm_num

end NoisyTournament.P4.UBD
