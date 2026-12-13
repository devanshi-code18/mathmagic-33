import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp17 : String := include_str "../../../certs/q2/g16h/part17.pos"

/-- Part 17: entries 972978 … 1030211 (compiled evaluation). -/
theorem g16h_part_17 : pPartOK 16 tabG16h.look 1373610 certG16hp17 972978 57234 = true := by native_decide

end NoisyTournament.LB.GCert
