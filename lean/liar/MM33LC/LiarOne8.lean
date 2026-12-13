import MM33LCEval.LiarOneExec
import MM33LC.SortCert

/-! One lie, 8 players: liarNumber 8 1 = 8 + sortingNumber 8 = 24. -/
namespace MM33LC.LiarOne
open Exec

private def table8 : Table := buildTable (include_str "liarone/zl8.txt")

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check8 : check 24 (strategy 6 table8) = true := by native_decide

theorem liar_eight_one_upper : NoisyTournament.liarNumber 8 1 ≤ 24 := liar_one_of_check check8

/-- Exact one-lie liar number and noiseless sorting number for 8 players. -/
theorem liar_eight_one : NoisyTournament.liarNumber 8 1 = 24 ∧ NoisyTournament.sortingNumber 8 = 16 := by
  have hl := Bridge.liar_lower 8 1 (by decide)
  have hu := liar_eight_one_upper
  have hs : 15 < S 8 := depth_lt_S_of_factorial 8 15 (by decide)
  rw [Bridge.shared_sortingNumber_eq (by decide)] at hl ⊢
  omega

end MM33LC.LiarOne
