# T2 notes
The write-up is T2_REPORT.md (statements, proofs, commands). Data files:
- mainline_pieces_R36.txt: P_W(3,N) for N <= 36 as exact pieces in x = p/q.
- atlas_R36.txt: optimal games at every canonical state with M + r <= 36, on every x-interval (exact breakpoints).
- values_W_K3_p23_N300.tsv: exact P_W(3,N) at p = 2/3, N <= 300 (w3fast; w3hex agrees at N = 100..300 step 50).
- scan120/, fscan/: opening decisions at grid values of p (exact, N <= 120) and long-double runs (N <= 400, HEURISTIC).
- l2big/: leader-vs-runner-up checks for r <= 3 at 23 values of p, all labelled states with M <= 118.
Pickles (w3pw_R*.pkl) are not committed; regenerate with `python3 w3pw.py R`.
