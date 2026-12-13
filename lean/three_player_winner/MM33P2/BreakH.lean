import MM33P2.Break
import NoisyTournaments.Tables.Ext.W3_41_60

/-! P2(e) extension: breakpoint certificates for N = 49..51 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,49)`. -/
theorem w3_breakpoint_49 : ¬ DifferentiableAt ℝ (Vfun 49) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 49 (R.eval p) :=
  breakpoint_of_check 49 1381332834132584698740736 (Tables.Ext.hDP_W3_41_60 (49, 1381332834132584698740736) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 49 1) (buildT 49 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,50)`. -/
theorem w3_breakpoint_50 : ¬ DifferentiableAt ℝ (Vfun 50) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 50 (R.eval p) :=
  breakpoint_of_check 50 4151711874645562021904384 (Tables.Ext.hDP_W3_41_60 (50, 4151711874645562021904384) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 50 1) (buildT 50 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,51)`. -/
theorem w3_breakpoint_51 : ¬ DifferentiableAt ℝ (Vfun 51) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 51 (R.eval p) :=
  breakpoint_of_check 51 12478801462511214620311552 (Tables.Ext.hDP_W3_41_60 (51, 12478801462511214620311552) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 51 1) (buildT 51 2) (by native_decide)

end MM33P2
