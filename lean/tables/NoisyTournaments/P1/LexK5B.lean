import NoisyTournaments.P1.LexChecker

/-! Native evaluation: lexicographic optimum at the root, K = 5, N = 16, `p = 2/3` then `p = 9/10`. -/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.P1

/-- Lexicographic optimum at the root, K = 5, N = 16: maximise the value at `p = 2/3`
(over `5!·3^16`), then the value at `p = 9/10` (over `5!·10^16`). -/
theorem lexDP_K5_N16_23_910 :
    lexDP (K := 5) (2, 1) (9, 1) 16 (fun _ _ => 0) = toLex (666484736, 1046394152256275712) := by
  have h := lverify_sound (K := 5) (2, 1) (9, 1) (by norm_num) (base := 0) (canonFn_spec 5)
    (lleaf_spec (2, 1) (9, 1))
    (T := lbuild 5 2 9 0 (lleaf 2 1 9 1 (lexTable 5)) [(16, zeroSt 5)])
    (vals := [(16, zeroSt 5, (666484736, 1046394152256275712))]) (by native_decide)
  have := h _ (List.mem_singleton_self _) (by simp [zeroSt])
  rwa [toNet_zeroSt] at this

end NoisyTournament.P1.Results
