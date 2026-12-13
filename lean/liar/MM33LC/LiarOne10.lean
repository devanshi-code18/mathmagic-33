import MM33LC.LiarOne10c0
import MM33LC.LiarOne10c1
import MM33LC.LiarOne10c2
import MM33LC.LiarOne10c3
import MM33LC.LiarOne10c4
import MM33LC.LiarOne10c5
import MM33LC.LiarOne10c6
import MM33LC.LiarOne10c7
import MM33LC.LiarOne10c8
import MM33LC.LiarOne10c9
import MM33LC.SortCert

/-! One lie, 10 players: liarNumber 10 1 = 10 + sortingNumber 10 = 32. The check is split by
the rank of player 0 into ten compiled evaluations. -/
namespace MM33LC.LiarOne
open Exec

private theorem check10 : check 32 (strategy 8 table10) = true := by
  apply check_of_chunks (by decide)
  intro i hi
  interval_cases i
  · exact check10_chunk0
  · exact check10_chunk1
  · exact check10_chunk2
  · exact check10_chunk3
  · exact check10_chunk4
  · exact check10_chunk5
  · exact check10_chunk6
  · exact check10_chunk7
  · exact check10_chunk8
  · exact check10_chunk9

theorem liar_ten_one_upper : NoisyTournament.liarNumber 10 1 ≤ 32 := liar_one_of_check check10

/-- Exact one-lie liar number and noiseless sorting number for 10 players. -/
theorem liar_ten_one : NoisyTournament.liarNumber 10 1 = 32 ∧ NoisyTournament.sortingNumber 10 = 22 := by
  have hl := Bridge.liar_lower 10 1 (by decide)
  have hu := liar_ten_one_upper
  have hs : 21 < S 10 := depth_lt_S_of_factorial 10 21 (by decide)
  rw [Bridge.shared_sortingNumber_eq (by decide)] at hl ⊢
  omega

end MM33LC.LiarOne
