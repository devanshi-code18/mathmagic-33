import MM33LC.LiarTwo9Data
import MM33LC.LiarMany

namespace MM33LC.LiarOne
open Exec

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkTwo9_7_6 : checkPrefixE 2 37 (boardStrategy 7 table9all 37) [7, 6] = true := by
  native_decide

end MM33LC.LiarOne
