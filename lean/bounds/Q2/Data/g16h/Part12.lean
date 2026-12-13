import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp12 : String := include_str "../../../certs/q2/g16h/part12.pos"

/-- Part 12: entries 686808 … 744041 (compiled evaluation). -/
theorem g16h_part_12 : pPartOK 16 tabG16h.look 1373610 certG16hp12 686808 57234 = true := by native_decide

end NoisyTournament.LB.GCert
