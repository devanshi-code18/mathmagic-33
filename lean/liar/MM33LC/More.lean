import MM33LC.Four
import MM33LC.PackedMask

namespace MM33LC

private def data5 := (include_str "masks/K5.packed").toUTF8
private def data6 := (include_str "masks/K6.packed").toUTF8
private def data7 := (include_str "masks/K7.packed").toUTF8

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem v5 : PackedMask.check 4 data5 7 = true := by native_decide
private theorem v6 : PackedMask.check 5 data6 10 = true := by native_decide
private theorem v7 : PackedMask.check 6 data7 13 = true := by native_decide

/-- The five-player all-budget upper bound, in the shared model. -/
theorem liar_five_upper (e : ℕ) : NoisyTournament.liarNumber 5 e ≤ 5*e+7 := by
  rw [Bridge.shared_liarNumber_eq (by decide)]
  exact PackedMask.sound (by decide) v5 e

/-- The six-player all-budget upper bound, in the shared model. -/
theorem liar_six_upper (e : ℕ) : NoisyTournament.liarNumber 6 e ≤ 6*e+10 := by
  rw [Bridge.shared_liarNumber_eq (by decide)]
  exact PackedMask.sound (by decide) v6 e

/-- The seven-player all-budget upper bound, in the shared model. -/
theorem liar_seven_upper (e : ℕ) : NoisyTournament.liarNumber 7 e ≤ 7*e+13 := by
  rw [Bridge.shared_liarNumber_eq (by decide)]
  exact PackedMask.sound (by decide) v7 e

end MM33LC
