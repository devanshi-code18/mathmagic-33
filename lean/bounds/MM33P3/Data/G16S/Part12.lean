import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 12 of 40: entries 1670500 … 1880499. -/
def certG16p12 : String := include_str "../../../certs/split/g16.part12.neg"

/-- Part 12 is accepted (compiled evaluation). -/
theorem g16_part_12 : partOK 16 tabG16.look 10934351 certG16p12 1670500 210000 = true := by native_decide

end NoisyTournament.LB.GCert
