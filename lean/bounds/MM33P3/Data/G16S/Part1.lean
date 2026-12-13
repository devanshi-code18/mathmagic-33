import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 1 of 40: entries 58500 … 147499. -/
def certG16p1 : String := include_str "../../../certs/split/g16.part1.neg"

/-- Part 1 is accepted (compiled evaluation). -/
theorem g16_part_1 : partOK 16 tabG16.look 10934351 certG16p1 58500 89000 = true := by native_decide

end NoisyTournament.LB.GCert
