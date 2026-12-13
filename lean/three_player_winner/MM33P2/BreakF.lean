import MM33P2.Break
import NoisyTournaments.Tables.Ext.W3_41_60

/-! P2(e) extension: breakpoint certificates for N = 41..44 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,41)`. -/
theorem w3_breakpoint_41 : ¬ DifferentiableAt ℝ (Vfun 41) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 41 (R.eval p) :=
  breakpoint_of_check 41 206415139999166234624 (Tables.Ext.hDP_W3_41_60 (41, 206415139999166234624) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 41 1) (buildT 41 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,42)`. -/
theorem w3_breakpoint_42 : ¬ DifferentiableAt ℝ (Vfun 42) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 42 (R.eval p) :=
  breakpoint_of_check 42 621025030671131082752 (Tables.Ext.hDP_W3_41_60 (42, 621025030671131082752) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 42 1) (buildT 42 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,43)`. -/
theorem w3_breakpoint_43 : ¬ DifferentiableAt ℝ (Vfun 43) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 43 (R.eval p) :=
  breakpoint_of_check 43 1868488403501004750848 (Tables.Ext.hDP_W3_41_60 (43, 1868488403501004750848) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 43 1) (buildT 43 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,44)`. -/
theorem w3_breakpoint_44 : ¬ DifferentiableAt ℝ (Vfun 44) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 44 (R.eval p) :=
  breakpoint_of_check 44 5619840864149252866048 (Tables.Ext.hDP_W3_41_60 (44, 5619840864149252866048) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 44 1) (buildT 44 2) (by native_decide)

end MM33P2
