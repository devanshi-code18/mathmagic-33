import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp11 : String := include_str "../../../certs/q2/g16h/part11.pos"

/-- Part 11: entries 629574 … 686807 (compiled evaluation). -/
theorem g16h_part_11 : pPartOK 16 tabG16h.look 1373610 certG16hp11 629574 57234 = true := by native_decide

end NoisyTournament.LB.GCert
