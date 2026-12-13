import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 18 of 40: entries 2984000 … 3238999. -/
def certG16p18 : String := include_str "../../../certs/split/g16.part18.neg"

/-- Part 18 is accepted (compiled evaluation). -/
theorem g16_part_18 : partOK 16 tabG16.look 10934351 certG16p18 2984000 255000 = true := by native_decide

end NoisyTournament.LB.GCert
