import MM33LC.LiarTwo10Data
import MM33LC.LiarMany

namespace MM33LC.LiarOne
open Exec

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkTwo10_4_6 : checkPrefixE 2 42 (boardStrategy 8 table10all 42) [4, 6] = true := by
  native_decide

end MM33LC.LiarOne
