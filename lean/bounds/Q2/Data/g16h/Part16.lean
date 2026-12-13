import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp16 : String := include_str "../../../certs/q2/g16h/part16.pos"

/-- Part 16: entries 915744 … 972977 (compiled evaluation). -/
theorem g16h_part_16 : pPartOK 16 tabG16h.look 1373610 certG16hp16 915744 57234 = true := by native_decide

end NoisyTournament.LB.GCert
