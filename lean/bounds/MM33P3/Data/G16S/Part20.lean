import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 20 of 40: entries 3492000 … 3745499. -/
def certG16p20 : String := include_str "../../../certs/split/g16.part20.neg"

/-- Part 20 is accepted (compiled evaluation). -/
theorem g16_part_20 : partOK 16 tabG16.look 10934351 certG16p20 3492000 253500 = true := by native_decide

end NoisyTournament.LB.GCert
