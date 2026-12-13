import MM33LC.LiarOne10Data

namespace MM33LC.LiarOne
open Exec

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check10_chunk0 : checkOn 32 (strategy 8 table10) (chunk 10 0) = true := by native_decide

end MM33LC.LiarOne
