import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 26 of 40: entries 5153500 … 5449499. -/
def certG16p26 : String := include_str "../../../certs/split/g16.part26.neg"

/-- Part 26 is accepted (compiled evaluation). -/
theorem g16_part_26 : partOK 16 tabG16.look 10934351 certG16p26 5153500 296000 = true := by native_decide

end NoisyTournament.LB.GCert
