import MM33P2.Break
import NoisyTournaments.Tables.Ext.W3_41_60

/-! P2(e) extension: breakpoint certificates for N = 45..48 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,45)`. -/
theorem w3_breakpoint_45 : ¬ DifferentiableAt ℝ (Vfun 45) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 45 (R.eval p) :=
  breakpoint_of_check 45 16903664779816117207040 (Tables.Ext.hDP_W3_41_60 (45, 16903664779816117207040) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 45 1) (buildT 45 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,46)`. -/
theorem w3_breakpoint_46 : ¬ DifferentiableAt ℝ (Vfun 46) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 46 (R.eval p) :=
  breakpoint_of_check 46 50827502081580802244608 (Tables.Ext.hDP_W3_41_60 (46, 50827502081580802244608) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 46 1) (buildT 46 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,47)`. -/
theorem w3_breakpoint_47 : ¬ DifferentiableAt ℝ (Vfun 47) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 47 (R.eval p) :=
  breakpoint_of_check 47 152841658579657363947520 (Tables.Ext.hDP_W3_41_60 (47, 152841658579657363947520) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 47 1) (buildT 47 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,48)`. -/
theorem w3_breakpoint_48 : ¬ DifferentiableAt ℝ (Vfun 48) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 48 (R.eval p) :=
  breakpoint_of_check 48 459471878949304736677888 (Tables.Ext.hDP_W3_41_60 (48, 459471878949304736677888) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 48 1) (buildT 48 2) (by native_decide)

end MM33P2
