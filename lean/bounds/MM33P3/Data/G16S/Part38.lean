import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 38 of 40: entries 9702000 … 10245999. -/
def certG16p38 : String := include_str "../../../certs/split/g16.part38.neg"

/-- Part 38 is accepted (compiled evaluation). -/
theorem g16_part_38 : partOK 16 tabG16.look 10934351 certG16p38 9702000 544000 = true := by native_decide

end NoisyTournament.LB.GCert
