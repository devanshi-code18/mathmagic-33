import NoisyTournaments.P1.LexChecker

/-! Native evaluation: lexicographic optimum at the root, K = 5, N = 16, `p = 9/10` then `p = 2/3`. -/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.P1

/-- Lexicographic optimum at the root, K = 5, N = 16: maximise the value at `p = 9/10`
(over `5!·10^16`), then the value at `p = 2/3` (over `5!·3^16`). -/
theorem lexDP_K5_N16_910_23 :
    lexDP (K := 5) (9, 1) (2, 1) 16 (fun _ _ => 0) = toLex (1046466454217614848, 666386432) := by
  have h := lverify_sound (K := 5) (9, 1) (2, 1) (by norm_num) (base := 0) (canonFn_spec 5)
    (lleaf_spec (9, 1) (2, 1))
    (T := lbuild 5 9 2 0 (lleaf 9 1 2 1 (lexTable 5)) [(16, zeroSt 5)])
    (vals := [(16, zeroSt 5, (1046466454217614848, 666386432))]) (by native_decide)
  have := h _ (List.mem_singleton_self _) (by simp [zeroSt])
  rwa [toNet_zeroSt] at this

end NoisyTournament.P1.Results
