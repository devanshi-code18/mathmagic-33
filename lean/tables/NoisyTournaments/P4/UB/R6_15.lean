import NoisyTournaments.P4.UBChecker

/-! Ranking, K = 6, N = 15: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_6_15.cert`). -/
def certR6_15 : String := include_str "../../../data/ub/R_6_15.cert"

/-- Above-index table and binomial table, as constants (built once). -/
def tblR6_15 : List (Array ℕ) := aboveTable 6
def btR6_15 : Array (Array ℕ) := binomTable 15

/-- Certificate key levels `r = 2..15` (untrusted). -/
def levelsR6_15 : List KeyLevel :=
  certLevels 6 15 14 (canonKeySig 6 6 720) (parseCert 6 certR6_15)

/-- Native evaluation of the upper-bound certificate. -/
theorem checkR6_15 :
    verifyU 6 6 (canonSig 6 6 720) (phiRFast 6 (aboveTable 6))
      (vbNat (aboveTable 6) (binomTable 15)) 64 levelsR6_15 [(15, 370245632)] = true := by
  native_decide

/-- `hDP 15 0 ≤ 370245632` (ranking, K = 6). -/
theorem hubR6_15 : hDP (α := Equiv.Perm (Fin 6)) RankCorrect 15 (fun _ _ => 0) ≤ 370245632 :=
  verifyU_sound (K := 6) (canonSig_spec 6 6 720) (phiRFast_spec 6 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 15 r a ha hd) (by norm_num) (by norm_num) checkR6_15
    (15, 370245632) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_6_15.dat`). -/
def dataR6_15 : String := include_str "../../../data/vb/R_6_15.dat"

/-- The explicit strategy. -/
def stratR6_15 : Strategy 6 (Equiv.Perm (Fin 6)) 15 :=
  decodeR 6 (by norm_num) dataR6_15.toUTF8 9 15 0 (zeroSt 6)

/-- Native evaluation of the strategy's exact integer value. -/
theorem valR6_15 : hStratValAPar (leafRgFast 6) 9 stratR6_15 (zeroSt 6) = 370245632 := by
  native_decide

/-- **R(6,15) = 23140352/645700815 ≈ 0.035837576**, the optimum over all adaptive horizon-15 strategies. -/
theorem optR_6_15 : IsOptimalR (2 / 3 : ℚ) 6 15 (23140352 / 645700815 : ℚ) := by
  have h := isOptimalR_of_ub (K := 6) (N := 15) (by norm_num) 370245632 hubR6_15 stratR6_15
    (successR_decodeR _ _ _ _ _ valR6_15)
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
