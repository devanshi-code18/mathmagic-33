import MM33LC.LiarTwo9c_0_1
import MM33LC.LiarTwo9c_0_2
import MM33LC.LiarTwo9c_0_3
import MM33LC.LiarTwo9c_0_4
import MM33LC.LiarTwo9c_0_5
import MM33LC.LiarTwo9c_0_6
import MM33LC.LiarTwo9c_0_7
import MM33LC.LiarTwo9c_0_8
import MM33LC.LiarTwo9c_1_0
import MM33LC.LiarTwo9c_1_2
import MM33LC.LiarTwo9c_1_3
import MM33LC.LiarTwo9c_1_4
import MM33LC.LiarTwo9c_1_5
import MM33LC.LiarTwo9c_1_6
import MM33LC.LiarTwo9c_1_7
import MM33LC.LiarTwo9c_1_8
import MM33LC.LiarTwo9c_2_0
import MM33LC.LiarTwo9c_2_1
import MM33LC.LiarTwo9c_2_3
import MM33LC.LiarTwo9c_2_4
import MM33LC.LiarTwo9c_2_5
import MM33LC.LiarTwo9c_2_6
import MM33LC.LiarTwo9c_2_7
import MM33LC.LiarTwo9c_2_8
import MM33LC.LiarTwo9c_3_0
import MM33LC.LiarTwo9c_3_1
import MM33LC.LiarTwo9c_3_2
import MM33LC.LiarTwo9c_3_4
import MM33LC.LiarTwo9c_3_5
import MM33LC.LiarTwo9c_3_6
import MM33LC.LiarTwo9c_3_7
import MM33LC.LiarTwo9c_3_8
import MM33LC.LiarTwo9c_4_0
import MM33LC.LiarTwo9c_4_1
import MM33LC.LiarTwo9c_4_2
import MM33LC.LiarTwo9c_4_3
import MM33LC.LiarTwo9c_4_5
import MM33LC.LiarTwo9c_4_6
import MM33LC.LiarTwo9c_4_7
import MM33LC.LiarTwo9c_4_8
import MM33LC.LiarTwo9c_5_0
import MM33LC.LiarTwo9c_5_1
import MM33LC.LiarTwo9c_5_2
import MM33LC.LiarTwo9c_5_3
import MM33LC.LiarTwo9c_5_4
import MM33LC.LiarTwo9c_5_6
import MM33LC.LiarTwo9c_5_7
import MM33LC.LiarTwo9c_5_8
import MM33LC.LiarTwo9c_6_0
import MM33LC.LiarTwo9c_6_1
import MM33LC.LiarTwo9c_6_2
import MM33LC.LiarTwo9c_6_3
import MM33LC.LiarTwo9c_6_4
import MM33LC.LiarTwo9c_6_5
import MM33LC.LiarTwo9c_6_7
import MM33LC.LiarTwo9c_6_8
import MM33LC.LiarTwo9c_7_0
import MM33LC.LiarTwo9c_7_1
import MM33LC.LiarTwo9c_7_2
import MM33LC.LiarTwo9c_7_3
import MM33LC.LiarTwo9c_7_4
import MM33LC.LiarTwo9c_7_5
import MM33LC.LiarTwo9c_7_6
import MM33LC.LiarTwo9c_7_8
import MM33LC.LiarTwo9c_8_0
import MM33LC.LiarTwo9c_8_1
import MM33LC.LiarTwo9c_8_2
import MM33LC.LiarTwo9c_8_3
import MM33LC.LiarTwo9c_8_4
import MM33LC.LiarTwo9c_8_5
import MM33LC.LiarTwo9c_8_6
import MM33LC.LiarTwo9c_8_7
import MM33LC.SortCert

/-! Two lies, 9 players: liarNumber 9 2 = 2·9 + sortingNumber 9 = 37. The board policy
(`MM33LCEval/BoardExec.lean`) is run against every true order and every set of at most two lie
positions, in 72 compiled evaluations split by the ranks of players 0 and 1. -/
namespace MM33LC.LiarOne
open Exec

theorem liar_nine_two_upper : NoisyTournament.liarNumber 9 2 ≤ 37 := by
  apply liar_of_prefix2_checksE (n := 7) (t := boardStrategy 7 table9all 37)
  intro a ha b hb hab
  interval_cases a
  · interval_cases b
    · exact absurd rfl hab
    · exact checkTwo9_0_1
    · exact checkTwo9_0_2
    · exact checkTwo9_0_3
    · exact checkTwo9_0_4
    · exact checkTwo9_0_5
    · exact checkTwo9_0_6
    · exact checkTwo9_0_7
    · exact checkTwo9_0_8
  · interval_cases b
    · exact checkTwo9_1_0
    · exact absurd rfl hab
    · exact checkTwo9_1_2
    · exact checkTwo9_1_3
    · exact checkTwo9_1_4
    · exact checkTwo9_1_5
    · exact checkTwo9_1_6
    · exact checkTwo9_1_7
    · exact checkTwo9_1_8
  · interval_cases b
    · exact checkTwo9_2_0
    · exact checkTwo9_2_1
    · exact absurd rfl hab
    · exact checkTwo9_2_3
    · exact checkTwo9_2_4
    · exact checkTwo9_2_5
    · exact checkTwo9_2_6
    · exact checkTwo9_2_7
    · exact checkTwo9_2_8
  · interval_cases b
    · exact checkTwo9_3_0
    · exact checkTwo9_3_1
    · exact checkTwo9_3_2
    · exact absurd rfl hab
    · exact checkTwo9_3_4
    · exact checkTwo9_3_5
    · exact checkTwo9_3_6
    · exact checkTwo9_3_7
    · exact checkTwo9_3_8
  · interval_cases b
    · exact checkTwo9_4_0
    · exact checkTwo9_4_1
    · exact checkTwo9_4_2
    · exact checkTwo9_4_3
    · exact absurd rfl hab
    · exact checkTwo9_4_5
    · exact checkTwo9_4_6
    · exact checkTwo9_4_7
    · exact checkTwo9_4_8
  · interval_cases b
    · exact checkTwo9_5_0
    · exact checkTwo9_5_1
    · exact checkTwo9_5_2
    · exact checkTwo9_5_3
    · exact checkTwo9_5_4
    · exact absurd rfl hab
    · exact checkTwo9_5_6
    · exact checkTwo9_5_7
    · exact checkTwo9_5_8
  · interval_cases b
    · exact checkTwo9_6_0
    · exact checkTwo9_6_1
    · exact checkTwo9_6_2
    · exact checkTwo9_6_3
    · exact checkTwo9_6_4
    · exact checkTwo9_6_5
    · exact absurd rfl hab
    · exact checkTwo9_6_7
    · exact checkTwo9_6_8
  · interval_cases b
    · exact checkTwo9_7_0
    · exact checkTwo9_7_1
    · exact checkTwo9_7_2
    · exact checkTwo9_7_3
    · exact checkTwo9_7_4
    · exact checkTwo9_7_5
    · exact checkTwo9_7_6
    · exact absurd rfl hab
    · exact checkTwo9_7_8
  · interval_cases b
    · exact checkTwo9_8_0
    · exact checkTwo9_8_1
    · exact checkTwo9_8_2
    · exact checkTwo9_8_3
    · exact checkTwo9_8_4
    · exact checkTwo9_8_5
    · exact checkTwo9_8_6
    · exact checkTwo9_8_7
    · exact absurd rfl hab

/-- Exact two-lie liar number for 9 players. -/
theorem liar_nine_two : NoisyTournament.liarNumber 9 2 = 37 := by
  have hl := Bridge.liar_lower 9 2 (by decide)
  have hu := liar_nine_two_upper
  have hs : 18 < S 9 := depth_lt_S_of_factorial 9 18 (by decide)
  rw [Bridge.shared_sortingNumber_eq (by decide)] at hl
  omega

end MM33LC.LiarOne
