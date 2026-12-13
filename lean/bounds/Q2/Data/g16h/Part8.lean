import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp8 : String := include_str "../../../certs/q2/g16h/part8.pos"

/-- Part 8: entries 457872 … 515105 (compiled evaluation). -/
theorem g16h_part_8 : pPartOK 16 tabG16h.look 1373610 certG16hp8 457872 57234 = true := by native_decide

end NoisyTournament.LB.GCert
