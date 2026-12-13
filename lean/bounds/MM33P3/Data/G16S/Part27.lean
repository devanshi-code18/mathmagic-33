import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 27 of 40: entries 5449500 … 5749999. -/
def certG16p27 : String := include_str "../../../certs/split/g16.part27.neg"

/-- Part 27 is accepted (compiled evaluation). -/
theorem g16_part_27 : partOK 16 tabG16.look 10934351 certG16p27 5449500 300500 = true := by native_decide

end NoisyTournament.LB.GCert
