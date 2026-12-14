import MM33LC.LiarOne12Data
import MM33LC.LiarOneStream

namespace MM33LC.LiarOne
open Exec

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check12_11_10 : checkPrefix 42 (strategy 10 table12) [11, 10] = true := by
  native_decide

end MM33LC.LiarOne
