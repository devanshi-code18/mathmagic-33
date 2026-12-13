import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 28 of 40: entries 5750000 … 6095999. -/
def certG16p28 : String := include_str "../../../certs/split/g16.part28.neg"

/-- Part 28 is accepted (compiled evaluation). -/
theorem g16_part_28 : partOK 16 tabG16.look 10934351 certG16p28 5750000 346000 = true := by native_decide

end NoisyTournament.LB.GCert
