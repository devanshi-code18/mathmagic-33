# Runs whose files were lost with a container (platform preemption, 2026-12-13 10:03 UTC)
- K=7 N=19: value 183429190016/366112362105 (0.501018837390), computed by
  `wsolve_lm 7 19 160 results <work> 19 19 0` (3959 s, 26.7 GB) and its strategy file replayed exactly by
  tools/eval_strategy.cpp over all 5040 orders before the loss. The run log and strategy file did not survive;
  the value row is restored in results/values_lm_W_K7_N19.tsv. Rerun the command to regenerate the files.
- K=10 N=15 was not completed (lost twice to preemption; would need ~3 h on 170 threads).
