import MM33LC.LiarOne11Data
import MM33LC.LiarOneStream

namespace MM33LC.LiarOne
open Exec

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check11_4_10 : checkPrefix 37 (strategy 9 table11) [4, 10] = true := by native_decide

end MM33LC.LiarOne
