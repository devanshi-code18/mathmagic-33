import NoisyTournaments.P1.LexChecker

/-! Native evaluation: lexicographic optimum at the root, K = 4, N = 24, `p = 9/10` then `p = 2/3`. -/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.P1

/-- Lexicographic optimum at the root, K = 4, N = 24: maximise the value at `p = 9/10`, then at
`p = 2/3`. -/
theorem lexDP_K4_N24_910_23 :
    lexDP (K := 4) (9, 1) (2, 1) 24 (fun _ _ => 0) = toLex (23943340846864235774488320, 3027302088704) := by
  have h := lverify_sound (K := 4) (9, 1) (2, 1) (by norm_num) (base := 0) (canonFn_spec 4)
    (lleaf_spec (9, 1) (2, 1))
    (T := lbuild 4 9 2 0 (lleaf 9 1 2 1 (lexTable 4)) [(24, zeroSt 4)])
    (vals := [(24, zeroSt 4, (23943340846864235774488320, 3027302088704))]) (by native_decide)
  have := h _ (List.mem_singleton_self _) (by simp [zeroSt])
  rwa [toNet_zeroSt] at this

end NoisyTournament.P1.Results
