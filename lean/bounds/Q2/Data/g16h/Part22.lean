import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp22 : String := include_str "../../../certs/q2/g16h/part22.pos"

/-- Part 22: entries 1259148 … 1316381 (compiled evaluation). -/
theorem g16h_part_22 : pPartOK 16 tabG16h.look 1373610 certG16hp22 1259148 57234 = true := by native_decide

end NoisyTournament.LB.GCert
