import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 34 of 40: entries 7920000 … 8320499. -/
def certG16p34 : String := include_str "../../../certs/split/g16.part34.neg"

/-- Part 34 is accepted (compiled evaluation). -/
theorem g16_part_34 : partOK 16 tabG16.look 10934351 certG16p34 7920000 400500 = true := by native_decide

end NoisyTournament.LB.GCert
