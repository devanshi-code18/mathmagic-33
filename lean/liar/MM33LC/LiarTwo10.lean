import MM33LC.LiarTwo10c_0_1
import MM33LC.LiarTwo10c_0_2
import MM33LC.LiarTwo10c_0_3
import MM33LC.LiarTwo10c_0_4
import MM33LC.LiarTwo10c_0_5
import MM33LC.LiarTwo10c_0_6
import MM33LC.LiarTwo10c_0_7
import MM33LC.LiarTwo10c_0_8
import MM33LC.LiarTwo10c_0_9
import MM33LC.LiarTwo10c_1_0
import MM33LC.LiarTwo10c_1_2
import MM33LC.LiarTwo10c_1_3
import MM33LC.LiarTwo10c_1_4
import MM33LC.LiarTwo10c_1_5
import MM33LC.LiarTwo10c_1_6
import MM33LC.LiarTwo10c_1_7
import MM33LC.LiarTwo10c_1_8
import MM33LC.LiarTwo10c_1_9
import MM33LC.LiarTwo10c_2_0
import MM33LC.LiarTwo10c_2_1
import MM33LC.LiarTwo10c_2_3
import MM33LC.LiarTwo10c_2_4
import MM33LC.LiarTwo10c_2_5
import MM33LC.LiarTwo10c_2_6
import MM33LC.LiarTwo10c_2_7
import MM33LC.LiarTwo10c_2_8
import MM33LC.LiarTwo10c_2_9
import MM33LC.LiarTwo10c_3_0
import MM33LC.LiarTwo10c_3_1
import MM33LC.LiarTwo10c_3_2
import MM33LC.LiarTwo10c_3_4
import MM33LC.LiarTwo10c_3_5
import MM33LC.LiarTwo10c_3_6
import MM33LC.LiarTwo10c_3_7
import MM33LC.LiarTwo10c_3_8
import MM33LC.LiarTwo10c_3_9
import MM33LC.LiarTwo10c_4_0
import MM33LC.LiarTwo10c_4_1
import MM33LC.LiarTwo10c_4_2
import MM33LC.LiarTwo10c_4_3
import MM33LC.LiarTwo10c_4_5
import MM33LC.LiarTwo10c_4_6
import MM33LC.LiarTwo10c_4_7
import MM33LC.LiarTwo10c_4_8
import MM33LC.LiarTwo10c_4_9
import MM33LC.LiarTwo10c_5_0
import MM33LC.LiarTwo10c_5_1
import MM33LC.LiarTwo10c_5_2
import MM33LC.LiarTwo10c_5_3
import MM33LC.LiarTwo10c_5_4
import MM33LC.LiarTwo10c_5_6
import MM33LC.LiarTwo10c_5_7
import MM33LC.LiarTwo10c_5_8
import MM33LC.LiarTwo10c_5_9
import MM33LC.LiarTwo10c_6_0
import MM33LC.LiarTwo10c_6_1
import MM33LC.LiarTwo10c_6_2
import MM33LC.LiarTwo10c_6_3
import MM33LC.LiarTwo10c_6_4
import MM33LC.LiarTwo10c_6_5
import MM33LC.LiarTwo10c_6_7
import MM33LC.LiarTwo10c_6_8
import MM33LC.LiarTwo10c_6_9
import MM33LC.LiarTwo10c_7_0
import MM33LC.LiarTwo10c_7_1
import MM33LC.LiarTwo10c_7_2
import MM33LC.LiarTwo10c_7_3
import MM33LC.LiarTwo10c_7_4
import MM33LC.LiarTwo10c_7_5
import MM33LC.LiarTwo10c_7_6
import MM33LC.LiarTwo10c_7_8
import MM33LC.LiarTwo10c_7_9
import MM33LC.LiarTwo10c_8_0
import MM33LC.LiarTwo10c_8_1
import MM33LC.LiarTwo10c_8_2
import MM33LC.LiarTwo10c_8_3
import MM33LC.LiarTwo10c_8_4
import MM33LC.LiarTwo10c_8_5
import MM33LC.LiarTwo10c_8_6
import MM33LC.LiarTwo10c_8_7
import MM33LC.LiarTwo10c_8_9
import MM33LC.LiarTwo10c_9_0
import MM33LC.LiarTwo10c_9_1
import MM33LC.LiarTwo10c_9_2
import MM33LC.LiarTwo10c_9_3
import MM33LC.LiarTwo10c_9_4
import MM33LC.LiarTwo10c_9_5
import MM33LC.LiarTwo10c_9_6
import MM33LC.LiarTwo10c_9_7
import MM33LC.LiarTwo10c_9_8
import MM33LC.SortCert

/-! 2 lies, 10 players: liarNumber 10 2 = 2·10 + sortingNumber 10 = 42 (board policy,
every set of at most 2 lie positions, 90 compiled evaluations split by the ranks of players 0, 1). -/
namespace MM33LC.LiarOne
open Exec

theorem liar_ten_two_upper : NoisyTournament.liarNumber 10 2 ≤ 42 := by
  apply liar_of_prefix2_checksE (n := 8) (t := boardStrategy 8 table10all 42)
  intro a ha b hb hab
  interval_cases a
  · interval_cases b
    · exact absurd rfl hab
    · exact checkTwo10_0_1
    · exact checkTwo10_0_2
    · exact checkTwo10_0_3
    · exact checkTwo10_0_4
    · exact checkTwo10_0_5
    · exact checkTwo10_0_6
    · exact checkTwo10_0_7
    · exact checkTwo10_0_8
    · exact checkTwo10_0_9
  · interval_cases b
    · exact checkTwo10_1_0
    · exact absurd rfl hab
    · exact checkTwo10_1_2
    · exact checkTwo10_1_3
    · exact checkTwo10_1_4
    · exact checkTwo10_1_5
    · exact checkTwo10_1_6
    · exact checkTwo10_1_7
    · exact checkTwo10_1_8
    · exact checkTwo10_1_9
  · interval_cases b
    · exact checkTwo10_2_0
    · exact checkTwo10_2_1
    · exact absurd rfl hab
    · exact checkTwo10_2_3
    · exact checkTwo10_2_4
    · exact checkTwo10_2_5
    · exact checkTwo10_2_6
    · exact checkTwo10_2_7
    · exact checkTwo10_2_8
    · exact checkTwo10_2_9
  · interval_cases b
    · exact checkTwo10_3_0
    · exact checkTwo10_3_1
    · exact checkTwo10_3_2
    · exact absurd rfl hab
    · exact checkTwo10_3_4
    · exact checkTwo10_3_5
    · exact checkTwo10_3_6
    · exact checkTwo10_3_7
    · exact checkTwo10_3_8
    · exact checkTwo10_3_9
  · interval_cases b
    · exact checkTwo10_4_0
    · exact checkTwo10_4_1
    · exact checkTwo10_4_2
    · exact checkTwo10_4_3
    · exact absurd rfl hab
    · exact checkTwo10_4_5
    · exact checkTwo10_4_6
    · exact checkTwo10_4_7
    · exact checkTwo10_4_8
    · exact checkTwo10_4_9
  · interval_cases b
    · exact checkTwo10_5_0
    · exact checkTwo10_5_1
    · exact checkTwo10_5_2
    · exact checkTwo10_5_3
    · exact checkTwo10_5_4
    · exact absurd rfl hab
    · exact checkTwo10_5_6
    · exact checkTwo10_5_7
    · exact checkTwo10_5_8
    · exact checkTwo10_5_9
  · interval_cases b
    · exact checkTwo10_6_0
    · exact checkTwo10_6_1
    · exact checkTwo10_6_2
    · exact checkTwo10_6_3
    · exact checkTwo10_6_4
    · exact checkTwo10_6_5
    · exact absurd rfl hab
    · exact checkTwo10_6_7
    · exact checkTwo10_6_8
    · exact checkTwo10_6_9
  · interval_cases b
    · exact checkTwo10_7_0
    · exact checkTwo10_7_1
    · exact checkTwo10_7_2
    · exact checkTwo10_7_3
    · exact checkTwo10_7_4
    · exact checkTwo10_7_5
    · exact checkTwo10_7_6
    · exact absurd rfl hab
    · exact checkTwo10_7_8
    · exact checkTwo10_7_9
  · interval_cases b
    · exact checkTwo10_8_0
    · exact checkTwo10_8_1
    · exact checkTwo10_8_2
    · exact checkTwo10_8_3
    · exact checkTwo10_8_4
    · exact checkTwo10_8_5
    · exact checkTwo10_8_6
    · exact checkTwo10_8_7
    · exact absurd rfl hab
    · exact checkTwo10_8_9
  · interval_cases b
    · exact checkTwo10_9_0
    · exact checkTwo10_9_1
    · exact checkTwo10_9_2
    · exact checkTwo10_9_3
    · exact checkTwo10_9_4
    · exact checkTwo10_9_5
    · exact checkTwo10_9_6
    · exact checkTwo10_9_7
    · exact checkTwo10_9_8
    · exact absurd rfl hab

/-- Exact 2-lie liar number for 10 players. -/
theorem liar_ten_two : NoisyTournament.liarNumber 10 2 = 42 := by
  have hl := Bridge.liar_lower 10 2 (by decide)
  have hu := liar_ten_two_upper
  have hs : 21 < S 10 := depth_lt_S_of_factorial 10 21 (by decide)
  rw [Bridge.shared_sortingNumber_eq (by decide)] at hl
  omega

end MM33LC.LiarOne
