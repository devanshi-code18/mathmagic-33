import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 15 of 40: entries 2312000 … 2527499. -/
def certG16p15 : String := include_str "../../../certs/split/g16.part15.neg"

/-- Part 15 is accepted (compiled evaluation). -/
theorem g16_part_15 : partOK 16 tabG16.look 10934351 certG16p15 2312000 215500 = true := by native_decide

end NoisyTournament.LB.GCert
