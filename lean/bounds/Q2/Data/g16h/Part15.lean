import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp15 : String := include_str "../../../certs/q2/g16h/part15.pos"

/-- Part 15: entries 858510 … 915743 (compiled evaluation). -/
theorem g16h_part_15 : pPartOK 16 tabG16h.look 1373610 certG16hp15 858510 57234 = true := by native_decide

end NoisyTournament.LB.GCert
