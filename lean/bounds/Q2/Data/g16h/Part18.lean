import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp18 : String := include_str "../../../certs/q2/g16h/part18.pos"

/-- Part 18: entries 1030212 … 1087445 (compiled evaluation). -/
theorem g16h_part_18 : pPartOK 16 tabG16h.look 1373610 certG16hp18 1030212 57234 = true := by native_decide

end NoisyTournament.LB.GCert
