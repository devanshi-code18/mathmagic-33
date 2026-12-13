import MM33LCEval.LiarOneExec
import MM33LC.SortCert

/-! One lie, 9 players: liarNumber 9 1 = 9 + sortingNumber 9 = 28. -/
namespace MM33LC.LiarOne
open Exec

private def table9 : Table := buildTable (include_str "liarone/zl9.txt")

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check9 : check 28 (strategy 7 table9) = true := by native_decide

theorem liar_nine_one_upper : NoisyTournament.liarNumber 9 1 ≤ 28 := liar_one_of_check check9

/-- Exact one-lie liar number and noiseless sorting number for 9 players. -/
theorem liar_nine_one : NoisyTournament.liarNumber 9 1 = 28 ∧ NoisyTournament.sortingNumber 9 = 19 := by
  have hl := Bridge.liar_lower 9 1 (by decide)
  have hu := liar_nine_one_upper
  have hs : 18 < S 9 := depth_lt_S_of_factorial 9 18 (by decide)
  rw [Bridge.shared_sortingNumber_eq (by decide)] at hl ⊢
  omega

end MM33LC.LiarOne
