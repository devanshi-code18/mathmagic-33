import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp2 : String := include_str "../../../certs/q2/g16h/part2.pos"

/-- Part 2: entries 114468 … 171701 (compiled evaluation). -/
theorem g16h_part_2 : pPartOK 16 tabG16h.look 1373610 certG16hp2 114468 57234 = true := by native_decide

end NoisyTournament.LB.GCert
