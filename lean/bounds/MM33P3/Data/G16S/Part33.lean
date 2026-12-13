import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 33 of 40: entries 7518000 … 7919999. -/
def certG16p33 : String := include_str "../../../certs/split/g16.part33.neg"

/-- Part 33 is accepted (compiled evaluation). -/
theorem g16_part_33 : partOK 16 tabG16.look 10934351 certG16p33 7518000 402000 = true := by native_decide

end NoisyTournament.LB.GCert
