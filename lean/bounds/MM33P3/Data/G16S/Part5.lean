import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 5 of 40: entries 501000 … 650999. -/
def certG16p5 : String := include_str "../../../certs/split/g16.part5.neg"

/-- Part 5 is accepted (compiled evaluation). -/
theorem g16_part_5 : partOK 16 tabG16.look 10934351 certG16p5 501000 150000 = true := by native_decide

end NoisyTournament.LB.GCert
