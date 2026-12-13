import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp10 : String := include_str "../../../certs/q2/g16h/part10.pos"

/-- Part 10: entries 572340 … 629573 (compiled evaluation). -/
theorem g16h_part_10 : pPartOK 16 tabG16h.look 1373610 certG16hp10 572340 57234 = true := by native_decide

end NoisyTournament.LB.GCert
