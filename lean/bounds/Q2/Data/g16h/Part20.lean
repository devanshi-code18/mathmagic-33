import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp20 : String := include_str "../../../certs/q2/g16h/part20.pos"

/-- Part 20: entries 1144680 … 1201913 (compiled evaluation). -/
theorem g16h_part_20 : pPartOK 16 tabG16h.look 1373610 certG16hp20 1144680 57234 = true := by native_decide

end NoisyTournament.LB.GCert
