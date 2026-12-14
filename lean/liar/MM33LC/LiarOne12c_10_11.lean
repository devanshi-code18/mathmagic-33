import MM33LC.LiarOne12Data
import MM33LC.LiarOneStream

namespace MM33LC.LiarOne
open Exec

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check12_10_11 : checkPrefix 42 (strategy 10 table12) [10, 11] = true := by
  native_decide

end MM33LC.LiarOne
