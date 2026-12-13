import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp23 : String := include_str "../../../certs/q2/g16h/part23.pos"

/-- Part 23: entries 1316382 … 1373609 (compiled evaluation). -/
theorem g16h_part_23 : pPartOK 16 tabG16h.look 1373610 certG16hp23 1316382 57228 = true := by native_decide

end NoisyTournament.LB.GCert
