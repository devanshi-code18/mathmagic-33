import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp4 : String := include_str "../../../certs/q2/g16h/part4.pos"

/-- Part 4: entries 228936 … 286169 (compiled evaluation). -/
theorem g16h_part_4 : pPartOK 16 tabG16h.look 1373610 certG16hp4 228936 57234 = true := by native_decide

end NoisyTournament.LB.GCert
