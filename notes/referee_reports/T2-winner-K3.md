# Referee verdict: T2 (3-player winner objective), 2026-12-13

All items SOUND, with two one-line wording gaps and one unproved remark.

| item | verdict |
|---|---|
| Independent-duel reduction (Lemma 1, Cor 1-2) | SOUND; (4/3)·max E[max of products] = P_W exactly for N <= 10 at p/q in {11/10, 3/2, 2, 3, 9} |
| Theorem 9 (nothing changes above p/q = 2^(r+1)) | SOUND; gap >= x^m - 2^(r+1) x^(m-1) > 0; optimal sets identical above 2^(r+1) for r <= 12, M+r <= 28 |
| Prop 6 (high-p piece liar-optimal) | SOUND; relies on max-of-3 against e lies = 3e+2 (Ravikumar-Ganesan-Lakshmanan); p->1 DP N <= 40 confirms a_j = 6C(N,j) for j <= floor((N-2)/3) |
| Theorem 4, theta_k increase to 2 | SOUND with one-line fix: h_k(x) = x^k - 2x^(k-1) + 1, h_k(theta_k) = 0 gives h_{k+1}(theta_k) = 1 - theta_k < 0 < h_{k+1}(2), so theta_k < theta_{k+1} < 2, limit 2 |
| Theorem 7 (every game counts) | SOUND with wording fix: lower the played duel if at k+1, raise it if at k; S closed, p·R2 > q·R1 on S (k <= 40); P_W(3,N+1) > P_W(3,N) for N <= 40 at 10 p values. (Lean-verified by LD: MM33K3.w3_strictMono) |
| Theorems 2, 8(a), 8(b) | SOUND (sanity; Lean-verified by LD) |
| Interchange identity (Lemma 5), Cor 5 first sentence | SOUND |
| Cor 5 "Hence..." sentence | GAP: needs e optimal in both children of f; no counterexample in M+r <= 13 (347 events); only CHECKED examples use it |

Exact P_W(3,N) at p = 2/3 equals M3 (N <= 62) and T2 (N <= 160).
Referee bundle: artifact 4133302373479581.
