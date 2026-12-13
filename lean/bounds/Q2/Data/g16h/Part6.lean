import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp6 : String := include_str "../../../certs/q2/g16h/part6.pos"

/-- Part 6: entries 343404 … 400637 (compiled evaluation). -/
theorem g16h_part_6 : pPartOK 16 tabG16h.look 1373610 certG16hp6 343404 57234 = true := by native_decide

end NoisyTournament.LB.GCert
