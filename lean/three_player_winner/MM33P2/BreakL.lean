import MM33P2.Break
import NoisyTournaments.Tables.Ext.W3_61_62

/-! P2(e) extension: breakpoint certificates for N = 61..62 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,61)`. -/
theorem w3_breakpoint_61 : ¬ DifferentiableAt ℝ (Vfun 61) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 61 (R.eval p) :=
  breakpoint_of_check 61 747176165840067009807160180736 (Tables.Ext.hDP_W3_61_62 (61, 747176165840067009807160180736) (by simp [Tables.Ext.valsW3_61_62]))
    (buildT 61 1) (buildT 61 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,62)`. -/
theorem w3_breakpoint_62 : ¬ DifferentiableAt ℝ (Vfun 62) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 62 (R.eval p) :=
  breakpoint_of_check 62 2243821090933529112672869548032 (Tables.Ext.hDP_W3_61_62 (62, 2243821090933529112672869548032) (by simp [Tables.Ext.valsW3_61_62]))
    (buildT 62 1) (buildT 62 2) (by native_decide)

end MM33P2
