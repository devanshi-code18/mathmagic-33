import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp19 : String := include_str "../../../certs/q2/g16h/part19.pos"

/-- Part 19: entries 1087446 … 1144679 (compiled evaluation). -/
theorem g16h_part_19 : pPartOK 16 tabG16h.look 1373610 certG16hp19 1087446 57234 = true := by native_decide

end NoisyTournament.LB.GCert
