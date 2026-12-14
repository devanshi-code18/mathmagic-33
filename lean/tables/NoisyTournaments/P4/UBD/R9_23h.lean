import NoisyTournaments.P4.UBChecker
import NoisyTournaments.P4.CanonIR
import NoisyTournaments.P4.HistPhi

/-! Ranking, K = 9, N = 23: every strategy is strictly below the volume bound (upper-bound
certificate, native evaluation). -/

namespace NoisyTournament.P4.UBD

open NoisyTournament NoisyTournament.Impl

def btR9_23h : Array (Array ℕ) := binomTable 23
def emptyKLR9_23h : KeyLevel := { keys := #[], offs := #[], sb := 0 }

/-- Certificate states (`data/ub/R_9_23.vbt.cert`, lines `r d_0 .. d_(NP-1)`; untrusted). -/
def certR9_23h : String := include_str "../../../data/ub/R_9_23.vbt.cert"

def levelsR9_23h : List KeyLevel :=
  certLevels 9 23 14 (canonKeyIR 9 6 100000) (parseCert 9 certR9_23h)

/-- Native evaluation: the root upper bound is at most `VB - 1`. -/
theorem checkR9_23h :
    verifyU 9 6 (canonIR 9 6 100000) (phiRHist 9)
      (vbHist 9 (binomTable 23)) 1 levelsR9_23h [(23, 36706401124351)] = true := by
  native_decide

theorem hubR9_23h : hDP (α := Equiv.Perm (Fin 9)) RankCorrect 23 (fun _ _ => 0) ≤ 36706401124351 :=
  verifyU_sound (K := 9) (canonIR_spec 9 6 100000) (phiRHist_spec 9 (by norm_num))
    (fun r a ha hd => vbHist_ge (by norm_num) 23 r a ha hd) (by norm_num) (by norm_num) checkR9_23h
    (23, 36706401124351) (by simp)

/-- The volume bound at R(9,23) is `36706401124352/(9! 3^23)` = 286768758784/266895911974545 (kernel). -/
theorem vbR9_23h : (((Nat.factorial 9) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 9) 23 (2 ^ 23)
    = ((36706401124352 : ℕ) : ℚ) / (((Nat.factorial 9) : ℕ) * 3 ^ 23 : ℚ) :=
  vbR_value (by decide)

/-- **Strictly below the volume bound at R(9,23)**: every horizon-23 ranking strategy has success
`< (1/9!) topSum(2/3, 9!, 23, 2^23)`. -/
theorem belowVB_R_9_23h : ∀ t : Strategy 9 (Equiv.Perm (Fin 9)) 23,
    successR (2 / 3 : ℚ) t
      < (((Nat.factorial 9) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 9) 23 (2 ^ 23) := by
  intro t
  have h := (isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 9)) RankCorrect (by norm_num) 23).1 t
  have hu : (hDP (α := Equiv.Perm (Fin 9)) RankCorrect 23 (fun _ _ => 0) : ℚ) ≤ (36706401124351 : ℕ) := by
    exact_mod_cast hubR9_23h
  rw [vbR9_23h]
  refine lt_of_le_of_lt h ?_
  apply div_lt_div_of_pos_right _ (by positivity)
  calc (hDP (α := Equiv.Perm (Fin 9)) RankCorrect 23 (fun _ _ => 0) : ℚ) ≤ (36706401124351 : ℕ) := hu
    _ < ((36706401124352 : ℕ) : ℚ) := by norm_num

end NoisyTournament.P4.UBD
