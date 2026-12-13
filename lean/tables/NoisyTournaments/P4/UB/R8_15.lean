import NoisyTournaments.P4.UBChecker

/-! Ranking, K = 8, N = 15: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_8_15.cert`). -/
def certR8_15 : String := include_str "../../../data/ub/R_8_15.cert"

/-- Certificate key levels `r = 2..15` (untrusted). -/
def levelsR8_15 : List KeyLevel :=
  certLevels 8 15 10 (canonKeySig 8 6 720) (parseCert 8 certR8_15)

/-- Native evaluation of the upper-bound certificate. -/
theorem checkR8_15 :
    verifyU 8 6 (canonSig 8 6 720) (phiRFast 8 (aboveTable 8))
      (fun r a => vbNat (aboveTable 8) (binomTable 15) r a) 4 levelsR8_15 [(15, 1069547520)] = true := by
  native_decide

/-- `hDP 15 0 ≤ 1069547520` (ranking, K = 8). -/
theorem hubR8_15 : hDP (α := Equiv.Perm (Fin 8)) RankCorrect 15 (fun _ _ => 0) ≤ 1069547520 :=
  verifyU_sound (K := 8) (canonSig_spec 8 6 720) (phiRFast_spec 8 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 15 r a ha hd) (by norm_num) (by norm_num) checkR8_15
    (15, 1069547520) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_8_15.dat`). -/
def dataR8_15 : String := include_str "../../../data/vb/R_8_15.dat"

/-- The explicit strategy. -/
def stratR8_15 : Strategy 8 (Equiv.Perm (Fin 8)) 15 :=
  decodeR 8 (by norm_num) dataR8_15.toUTF8 9 15 0 (zeroSt 8)

/-- Native evaluation of the strategy's exact integer value. -/
theorem valR8_15 : hStratValAPar (leafRgFast 8) 9 stratR8_15 (zeroSt 8) = 1069547520 := by
  native_decide

/-- **R(8,15) = 557056/301327047 ≈ 0.001848676**, the optimum over all adaptive horizon-15 strategies. -/
theorem optR_8_15 : IsOptimalR (2 / 3 : ℚ) 8 15 (557056 / 301327047 : ℚ) := by
  have h := isOptimalR_of_ub (K := 8) (N := 15) (by norm_num) 1069547520 hubR8_15 stratR8_15
    (successR_decodeR _ _ _ _ _ valR8_15)
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
