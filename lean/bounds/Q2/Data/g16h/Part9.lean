import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp9 : String := include_str "../../../certs/q2/g16h/part9.pos"

/-- Part 9: entries 515106 … 572339 (compiled evaluation). -/
theorem g16h_part_9 : pPartOK 16 tabG16h.look 1373610 certG16hp9 515106 57234 = true := by native_decide

end NoisyTournament.LB.GCert
