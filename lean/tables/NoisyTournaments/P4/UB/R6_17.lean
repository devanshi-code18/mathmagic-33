import NoisyTournaments.P4.UBChecker

/-! Ranking, K = 6, N = 17: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_6_17.cert`). -/
def certR6_17 : String := include_str "../../../data/ub/R_6_17.cert"

/-- Above-index table and binomial table, as constants (built once). -/
def tblR6_17 : List (Array ℕ) := aboveTable 6
def btR6_17 : Array (Array ℕ) := binomTable 17

/-- Certificate key levels `r = 2..17` (untrusted). -/
def levelsR6_17 : List KeyLevel :=
  certLevels 6 17 16 (canonKeySig 6 6 720) (parseCert 6 certR6_17)

/-- Native evaluation of the upper-bound certificate. -/
theorem checkR6_17 :
    verifyU 6 6 (canonSig 6 6 720) (phiRFast 6 (aboveTable 6))
      (vbNat (aboveTable 6) (binomTable 17)) 64 levelsR6_17 [(17, 4022534144)] = true := by
  native_decide

/-- `hDP 17 0 ≤ 4022534144` (ranking, K = 6). -/
theorem hubR6_17 : hDP (α := Equiv.Perm (Fin 6)) RankCorrect 17 (fun _ _ => 0) ≤ 4022534144 :=
  verifyU_sound (K := 6) (canonSig_spec 6 6 720) (phiRFast_spec 6 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 17 r a ha hd) (by norm_num) (by norm_num) checkR6_17
    (17, 4022534144) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_6_17.dat`). -/
def dataR6_17 : String := include_str "../../../data/vb/R_6_17.dat"

/-- The explicit strategy. -/
def stratR6_17 : Strategy 6 (Equiv.Perm (Fin 6)) 17 :=
  decodeR 6 (by norm_num) dataR6_17.toUTF8 11 17 0 (zeroSt 6)

/-- Native evaluation of the strategy's exact integer value. -/
theorem valR6_17 : hStratValAPar (leafRgFast 6) 11 stratR6_17 (zeroSt 6) = 4022534144 := by
  native_decide

/-- **R(6,17) = 251408384/5811307335 ≈ 0.043261932**, the optimum over all adaptive horizon-17 strategies. -/
theorem optR_6_17 : IsOptimalR (2 / 3 : ℚ) 6 17 (251408384 / 5811307335 : ℚ) := by
  have h := isOptimalR_of_ub (K := 6) (N := 17) (by norm_num) 4022534144 hubR6_17 stratR6_17
    (successR_decodeR _ _ _ _ _ valR6_17)
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
