import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp21 : String := include_str "../../../certs/q2/g16h/part21.pos"

/-- Part 21: entries 1201914 … 1259147 (compiled evaluation). -/
theorem g16h_part_21 : pPartOK 16 tabG16h.look 1373610 certG16hp21 1201914 57234 = true := by native_decide

end NoisyTournament.LB.GCert
