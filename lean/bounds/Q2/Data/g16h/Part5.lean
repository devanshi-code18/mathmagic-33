import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp5 : String := include_str "../../../certs/q2/g16h/part5.pos"

/-- Part 5: entries 286170 … 343403 (compiled evaluation). -/
theorem g16h_part_5 : pPartOK 16 tabG16h.look 1373610 certG16hp5 286170 57234 = true := by native_decide

end NoisyTournament.LB.GCert
