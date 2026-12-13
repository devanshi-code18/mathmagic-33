M5's `mm.c` (artifact 2694097087717100) plus a `DUMPMEMO=<file>` option in `bb` mode that writes every
memo state as `r d_0 .. d_(NP-1) value`. Untrusted certificate builder for `NoisyTournaments/P4/BB/*`:
  gcc -O3 -march=native -o mm mm.c
  DUMPMEMO=R_8_15.memo ./mm R 8 15 bb
  awk '$1>=2 {s=$1; for(i=2;i<NF;i++) s=s" "$i; print s}' R_8_15.memo > ../../data/bb/R_8_15.cert
