import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp0 : String := include_str "../../../certs/q2/g16h/part0.pos"

/-- Part 0: entries 0 … 57233 (compiled evaluation). -/
theorem g16h_part_0 : pPartOK 16 tabG16h.look 1373610 certG16hp0 0 57234 = true := by native_decide

end NoisyTournament.LB.GCert
