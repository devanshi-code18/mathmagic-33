import MM33LC.LiarOne11c_0_1
import MM33LC.LiarOne11c_0_2
import MM33LC.LiarOne11c_0_3
import MM33LC.LiarOne11c_0_4
import MM33LC.LiarOne11c_0_5
import MM33LC.LiarOne11c_0_6
import MM33LC.LiarOne11c_0_7
import MM33LC.LiarOne11c_0_8
import MM33LC.LiarOne11c_0_9
import MM33LC.LiarOne11c_0_10
import MM33LC.LiarOne11c_1_0
import MM33LC.LiarOne11c_1_2
import MM33LC.LiarOne11c_1_3
import MM33LC.LiarOne11c_1_4
import MM33LC.LiarOne11c_1_5
import MM33LC.LiarOne11c_1_6
import MM33LC.LiarOne11c_1_7
import MM33LC.LiarOne11c_1_8
import MM33LC.LiarOne11c_1_9
import MM33LC.LiarOne11c_1_10
import MM33LC.LiarOne11c_2_0
import MM33LC.LiarOne11c_2_1
import MM33LC.LiarOne11c_2_3
import MM33LC.LiarOne11c_2_4
import MM33LC.LiarOne11c_2_5
import MM33LC.LiarOne11c_2_6
import MM33LC.LiarOne11c_2_7
import MM33LC.LiarOne11c_2_8
import MM33LC.LiarOne11c_2_9
import MM33LC.LiarOne11c_2_10
import MM33LC.LiarOne11c_3_0
import MM33LC.LiarOne11c_3_1
import MM33LC.LiarOne11c_3_2
import MM33LC.LiarOne11c_3_4
import MM33LC.LiarOne11c_3_5
import MM33LC.LiarOne11c_3_6
import MM33LC.LiarOne11c_3_7
import MM33LC.LiarOne11c_3_8
import MM33LC.LiarOne11c_3_9
import MM33LC.LiarOne11c_3_10
import MM33LC.LiarOne11c_4_0
import MM33LC.LiarOne11c_4_1
import MM33LC.LiarOne11c_4_2
import MM33LC.LiarOne11c_4_3
import MM33LC.LiarOne11c_4_5
import MM33LC.LiarOne11c_4_6
import MM33LC.LiarOne11c_4_7
import MM33LC.LiarOne11c_4_8
import MM33LC.LiarOne11c_4_9
import MM33LC.LiarOne11c_4_10
import MM33LC.LiarOne11c_5_0
import MM33LC.LiarOne11c_5_1
import MM33LC.LiarOne11c_5_2
import MM33LC.LiarOne11c_5_3
import MM33LC.LiarOne11c_5_4
import MM33LC.LiarOne11c_5_6
import MM33LC.LiarOne11c_5_7
import MM33LC.LiarOne11c_5_8
import MM33LC.LiarOne11c_5_9
import MM33LC.LiarOne11c_5_10
import MM33LC.LiarOne11c_6_0
import MM33LC.LiarOne11c_6_1
import MM33LC.LiarOne11c_6_2
import MM33LC.LiarOne11c_6_3
import MM33LC.LiarOne11c_6_4
import MM33LC.LiarOne11c_6_5
import MM33LC.LiarOne11c_6_7
import MM33LC.LiarOne11c_6_8
import MM33LC.LiarOne11c_6_9
import MM33LC.LiarOne11c_6_10
import MM33LC.LiarOne11c_7_0
import MM33LC.LiarOne11c_7_1
import MM33LC.LiarOne11c_7_2
import MM33LC.LiarOne11c_7_3
import MM33LC.LiarOne11c_7_4
import MM33LC.LiarOne11c_7_5
import MM33LC.LiarOne11c_7_6
import MM33LC.LiarOne11c_7_8
import MM33LC.LiarOne11c_7_9
import MM33LC.LiarOne11c_7_10
import MM33LC.LiarOne11c_8_0
import MM33LC.LiarOne11c_8_1
import MM33LC.LiarOne11c_8_2
import MM33LC.LiarOne11c_8_3
import MM33LC.LiarOne11c_8_4
import MM33LC.LiarOne11c_8_5
import MM33LC.LiarOne11c_8_6
import MM33LC.LiarOne11c_8_7
import MM33LC.LiarOne11c_8_9
import MM33LC.LiarOne11c_8_10
import MM33LC.LiarOne11c_9_0
import MM33LC.LiarOne11c_9_1
import MM33LC.LiarOne11c_9_2
import MM33LC.LiarOne11c_9_3
import MM33LC.LiarOne11c_9_4
import MM33LC.LiarOne11c_9_5
import MM33LC.LiarOne11c_9_6
import MM33LC.LiarOne11c_9_7
import MM33LC.LiarOne11c_9_8
import MM33LC.LiarOne11c_9_10
import MM33LC.LiarOne11c_10_0
import MM33LC.LiarOne11c_10_1
import MM33LC.LiarOne11c_10_2
import MM33LC.LiarOne11c_10_3
import MM33LC.LiarOne11c_10_4
import MM33LC.LiarOne11c_10_5
import MM33LC.LiarOne11c_10_6
import MM33LC.LiarOne11c_10_7
import MM33LC.LiarOne11c_10_8
import MM33LC.LiarOne11c_10_9
import MM33LC.SortCert

/-! One lie, 11 players: liarNumber 11 1 = 11 + sortingNumber 11 = 37. The check is split by the
ranks of players 0 and 1 into 110 compiled evaluations, each streaming over the other ranks. -/
namespace MM33LC.LiarOne
open Exec

theorem liar_eleven_one_upper : NoisyTournament.liarNumber 11 1 ≤ 37 := by
  apply liar_one_of_prefix2_checks (n := 9) (t := strategy 9 table11)
  intro a ha b hb hab
  interval_cases a
  · interval_cases b
    · exact absurd rfl hab
    · exact check11_0_1
    · exact check11_0_2
    · exact check11_0_3
    · exact check11_0_4
    · exact check11_0_5
    · exact check11_0_6
    · exact check11_0_7
    · exact check11_0_8
    · exact check11_0_9
    · exact check11_0_10
  · interval_cases b
    · exact check11_1_0
    · exact absurd rfl hab
    · exact check11_1_2
    · exact check11_1_3
    · exact check11_1_4
    · exact check11_1_5
    · exact check11_1_6
    · exact check11_1_7
    · exact check11_1_8
    · exact check11_1_9
    · exact check11_1_10
  · interval_cases b
    · exact check11_2_0
    · exact check11_2_1
    · exact absurd rfl hab
    · exact check11_2_3
    · exact check11_2_4
    · exact check11_2_5
    · exact check11_2_6
    · exact check11_2_7
    · exact check11_2_8
    · exact check11_2_9
    · exact check11_2_10
  · interval_cases b
    · exact check11_3_0
    · exact check11_3_1
    · exact check11_3_2
    · exact absurd rfl hab
    · exact check11_3_4
    · exact check11_3_5
    · exact check11_3_6
    · exact check11_3_7
    · exact check11_3_8
    · exact check11_3_9
    · exact check11_3_10
  · interval_cases b
    · exact check11_4_0
    · exact check11_4_1
    · exact check11_4_2
    · exact check11_4_3
    · exact absurd rfl hab
    · exact check11_4_5
    · exact check11_4_6
    · exact check11_4_7
    · exact check11_4_8
    · exact check11_4_9
    · exact check11_4_10
  · interval_cases b
    · exact check11_5_0
    · exact check11_5_1
    · exact check11_5_2
    · exact check11_5_3
    · exact check11_5_4
    · exact absurd rfl hab
    · exact check11_5_6
    · exact check11_5_7
    · exact check11_5_8
    · exact check11_5_9
    · exact check11_5_10
  · interval_cases b
    · exact check11_6_0
    · exact check11_6_1
    · exact check11_6_2
    · exact check11_6_3
    · exact check11_6_4
    · exact check11_6_5
    · exact absurd rfl hab
    · exact check11_6_7
    · exact check11_6_8
    · exact check11_6_9
    · exact check11_6_10
  · interval_cases b
    · exact check11_7_0
    · exact check11_7_1
    · exact check11_7_2
    · exact check11_7_3
    · exact check11_7_4
    · exact check11_7_5
    · exact check11_7_6
    · exact absurd rfl hab
    · exact check11_7_8
    · exact check11_7_9
    · exact check11_7_10
  · interval_cases b
    · exact check11_8_0
    · exact check11_8_1
    · exact check11_8_2
    · exact check11_8_3
    · exact check11_8_4
    · exact check11_8_5
    · exact check11_8_6
    · exact check11_8_7
    · exact absurd rfl hab
    · exact check11_8_9
    · exact check11_8_10
  · interval_cases b
    · exact check11_9_0
    · exact check11_9_1
    · exact check11_9_2
    · exact check11_9_3
    · exact check11_9_4
    · exact check11_9_5
    · exact check11_9_6
    · exact check11_9_7
    · exact check11_9_8
    · exact absurd rfl hab
    · exact check11_9_10
  · interval_cases b
    · exact check11_10_0
    · exact check11_10_1
    · exact check11_10_2
    · exact check11_10_3
    · exact check11_10_4
    · exact check11_10_5
    · exact check11_10_6
    · exact check11_10_7
    · exact check11_10_8
    · exact check11_10_9
    · exact absurd rfl hab

/-- Exact one-lie liar number and noiseless sorting number for 11 players. -/
theorem liar_eleven_one : NoisyTournament.liarNumber 11 1 = 37 ∧ NoisyTournament.sortingNumber 11 = 26 := by
  have hl := Bridge.liar_lower 11 1 (by decide)
  have hu := liar_eleven_one_upper
  have hs : 25 < S 11 := depth_lt_S_of_factorial 11 25 (by decide)
  rw [Bridge.shared_sortingNumber_eq (by decide)] at hl ⊢
  omega

end MM33LC.LiarOne
