import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 7 of 40: entries 802500 … 953499. -/
def certG16p7 : String := include_str "../../../certs/split/g16.part7.neg"

/-- Part 7 is accepted (compiled evaluation). -/
theorem g16_part_7 : partOK 16 tabG16.look 10934351 certG16p7 802500 151000 = true := by native_decide

end NoisyTournament.LB.GCert
