import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp7 : String := include_str "../../../certs/q2/g16h/part7.pos"

/-- Part 7: entries 400638 … 457871 (compiled evaluation). -/
theorem g16h_part_7 : pPartOK 16 tabG16h.look 1373610 certG16hp7 400638 57234 = true := by native_decide

end NoisyTournament.LB.GCert
