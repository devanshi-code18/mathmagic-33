import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp14 : String := include_str "../../../certs/q2/g16h/part14.pos"

/-- Part 14: entries 801276 … 858509 (compiled evaluation). -/
theorem g16h_part_14 : pPartOK 16 tabG16h.look 1373610 certG16hp14 801276 57234 = true := by native_decide

end NoisyTournament.LB.GCert
