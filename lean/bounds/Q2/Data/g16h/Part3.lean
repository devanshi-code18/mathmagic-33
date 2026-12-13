import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp3 : String := include_str "../../../certs/q2/g16h/part3.pos"

/-- Part 3: entries 171702 … 228935 (compiled evaluation). -/
theorem g16h_part_3 : pPartOK 16 tabG16h.look 1373610 certG16hp3 171702 57234 = true := by native_decide

end NoisyTournament.LB.GCert
