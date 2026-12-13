import MM33P2.Break
import NoisyTournaments.Tables.Ext.W3_31_40

/-! P2(e) extension: breakpoint certificates for N = 37..40 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,37)`. -/
theorem w3_breakpoint_37 : ¬ DifferentiableAt ℝ (Vfun 37) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 37 (R.eval p) :=
  breakpoint_of_check 37 2513815368162672640 (Tables.Ext.hDP_W3_31_40 (37, 2513815368162672640) (by simp [Tables.Ext.valsW3_31_40]))
    (buildT 37 1) (buildT 37 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,38)`. -/
theorem w3_breakpoint_38 : ¬ DifferentiableAt ℝ (Vfun 38) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 38 (R.eval p) :=
  breakpoint_of_check 38 7569004232937586688 (Tables.Ext.hDP_W3_31_40 (38, 7569004232937586688) (by simp [Tables.Ext.valsW3_31_40]))
    (buildT 38 1) (buildT 38 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,39)`. -/
theorem w3_breakpoint_39 : ¬ DifferentiableAt ℝ (Vfun 39) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 39 (R.eval p) :=
  breakpoint_of_check 39 22787758180541562880 (Tables.Ext.hDP_W3_31_40 (39, 22787758180541562880) (by simp [Tables.Ext.valsW3_31_40]))
    (buildT 39 1) (buildT 39 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,40)`. -/
theorem w3_breakpoint_40 : ¬ DifferentiableAt ℝ (Vfun 40) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 40 (R.eval p) :=
  breakpoint_of_check 40 68584356333974978560 (Tables.Ext.hDP_W3_31_40 (40, 68584356333974978560) (by simp [Tables.Ext.valsW3_31_40]))
    (buildT 40 1) (buildT 40 2) (by native_decide)

end MM33P2
