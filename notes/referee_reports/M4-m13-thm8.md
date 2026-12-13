# Referee verdict: M4 Theorem 8, K=4 liar sorting 2026-12-13)

SOUND, computer-assisted. 4e+3 <= N_4(e) <= 4e+6 for every e; hence lim_{p->1} E_R(4,p)/log(1/q) = 1/4 (with Prop L liminf/limsup form).
- Fact (i) (all six net counts >= 0; S* - S_(2) = 2·min(a,b,c)): proved by hand.
- Fact (ii) (clipping gaps at 3 is exact): proved by hand (every decision uses only single-coordinate comparisons and zero tests; one step changes one value by ±1 then permutes; potential change 4·dS* - 6·dm fixed by those tests). Independent check: abstract graph built twice with "≥4" represented as 4 and as 7, identical edge sets; 30,000 random concrete states with gaps up to 2000 all map to abstract edges.
- Fact (iii) rebuilt with referee's own code: 247,262 states (matches), 659,222 edges; largest SCC 118,659 states, cycles exist but none positive (longest-path converges in 10 sweeps); potential 10 at start, >= 0 everywhere; edge inequality holds on every edge.
- Concrete check to depth 60 (71,223 states at depth 60): counts >= 0, runner-up gap = 2m, 3u_(2) + u* >= t - 5 everywhere with equality reached (tight for this policy); every concrete transition lies in the abstract graph.
- Lower bound 4e+3 via Ravikumar–Ganesan–Lakshmanan (max-finding). Exact N_4(e) = 4e+5 for e <= 3 (referee's search) lies inside the range.
Novelty: no K=4 liar-sorting result better than general O(n log n + en) bounds found; looks new.
