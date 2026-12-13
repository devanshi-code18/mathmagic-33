# Math Magic #33: exact error exponent for ranking and winner

**PROVED (submitted for independent referee).** For fixed K >= 2 and 1/2 < p < 1, let q = 1-p and let R and W denote ranking and winner. The optimal error exponent for either is

    C_(1/K)(p) = -log(p^(1-1/K) q^(1/K) + q^(1-1/K) p^(1/K)).

A single explicit strategy, with no access to the true order, achieves the ranking bound below for every horizon. Using its first player as the winner guess gives the same bound for W. The converse is the all-K two-phase tilt in M4's Theorem 5; this note proves the missing achievability. The bound proved here holds conditionally on each true order, not just for the uniform prior. If p=1/2 the exponent is zero; if p=1 there is zero error after finitely many games, giving infinite exponent. For p<1/2 one may reverse every observed outcome to use bias 1-p; the formula is symmetric.

## Strategy

Start with an arbitrary permutation pi and all pairwise net records zero. When pi puts i before j, the oriented net record is wins of i over j minus wins of j over i. Compare a consecutive pair in pi whose oriented net record is smallest. Break ties by choosing the earliest such pair (the proof allows any tie rule). If its record was zero and the result contradicts pi, swap that consecutive pair in pi. Otherwise do not change pi. After N games output pi; for W output its first player.

Induction: pi agrees with every strictly positive net record. A nonzero queried record can fall to zero but cannot cross it in one step. If it starts at zero, swapping the two consecutive players changes only their mutual orientation. Thus all oriented records in pi are nonnegative. The strategy is defined for every N and p and uses only past results.

## Excursion lemma (deterministic)

Fix the hidden true order solely for analysis. For an unordered pair e, let x_e(t) denote its net record oriented toward the true better player. Write a=1/K, b=1-a, L=K(K-1)/2, and m_t for the smallest consecutive margin in pi at state-time t (after t games). On every result sequence on which pi_N is incorrect, there are at most L intervals, each of the form `(e,s,t)` with 0 <= s < t <= N, such that:

1. Intervals with the same e are disjoint as collections of game times `(s,t]`.
2. Define A_j=b when game j's pair e belongs to a specified interval at game time j, and A_j=a otherwise. If Z_j=+1 for a truthful result and -1 for an upset, then

       sum_j A_j Z_j <= a(L-1).

Proof. For each pair with h_e=x_e(N)>=2, let tau_e be the first time x_e attains h_e after its last zero. This exists and the record stays positive after that last zero. At time tau_e-1 the pair is consecutive in the current pi, is being queried, and has margin h_e-1. Therefore every consecutive margin at time tau_e-1 is at least h_e-1>0. Assign the mark e to the maximal block of consecutive state-times with m_t>0 that contains tau_e-1. The order, and hence the set of its K-1 consecutive pairs, is constant throughout such a block: swaps require a zero margin before the game. At most L blocks carry marks.

In each marked block pick one witness pair w. In a block ending at state-time v<N, use the pair whose margin falls to zero at v+1; it is consecutive throughout that block and no mark of w can belong to the block, since its record has this later zero. In a block reaching N, use a consecutive inversion of pi_N relative to the true order; one exists because pi_N is incorrect. It is consecutive throughout and its final true-oriented record is negative, so it has no mark. In either case a block has at most K-2 marks.

Let H be the largest h_e-1 among the block's marks, and pick its pre-game state time u=tau_e-1. The witness is consecutive and |x_w(u)|>=H. If x_w(u)>0, the block must close before N (the final block's witness is negative); assign the interval (w,u,v+1), with signed net increment -x_w(u)<=-H. If x_w(u)<0, let z be its last zero before u and assign (w,z,u), with signed net increment x_w(u)<=-H. These intervals use games within the witness's own nonzero sign excursion, including at most its first and last transition. For a closed block this excursion ends precisely at that block's zero v+1: the witness is consecutive and nonzero throughout the block. For an open terminal block the excursion has not closed by N. Distinct marked blocks with the same witness therefore use distinct excursions and disjoint game time intervals. This does not require the intervals of different witness pairs to be disjoint.

Each final positive pair contributes 1 and possibly h_e-1 to the sum of positive records, while nonpositive pairs only lower the total. On an error path there are at most L-1 positive records: if all L records were positive in the true orientation, the invariant would imply pi_N is true. Therefore, summing over marked blocks B,

    sum_e x_e(N) <= L-1 + sum_{e: h_e>=2} (h_e-1)
                 <= L-1 + (K-2) sum_B H_B.

Starting with weight a on all increments and increasing to b on the chosen intervals gives

    sum_j A_j Z_j <= a sum_e x_e(N) - (b-a) sum_B H_B <= a(L-1),

since b-a=a(K-2). This also covers no marked blocks, including K=2 on error. QED.

## Achievability

Write rho=p/q and F=p^(1-a)q^a + q^(1-a)p^a. For a fixed hidden order write F_j for the filtration generated by the first j games and the scheduler's tie-breaking coins (if any, sampled at time zero). Enumerate every set of at most L interval triples with disjoint same-edge game times. The pair e_j for game j is F_(j-1)-measurable. Once the interval set is fixed, A_j is a function of j and e_j alone, so it is also F_(j-1)-measurable. The set that witnesses a particular error path was chosen afterward, and is not itself used as a predictable process. By the game model and fixed true order, conditionally on F_(j-1), the signed result Z_j is +1 with probability p and -1 with probability q. For either weight c=a or c=b,

    E[rho^(-c Z_j) | past] = p rho^(-c) + q rho^c = F.

Each fixed interval set hence gives the *exact* identity `E[rho^(-sum_{j=1}^N A_j Z_j)] = F^N`: condition on F_(N-1) to pull out the factor F, and iterate back to game 1. Markov gives probability at most rho^(a(L-1)) F^N of the inequality in the lemma. There are at most `[1 + L N(N+1)/2]^L` sets (encode as an L-tuple of triples or a blank). The deterministic lemma and a union bound give, for each true order,

    P_R(error) <= [1 + L N(N+1)/2]^L rho^((L-1)/K) exp(-N C_(1/K)(p)).

W error is contained in R error for this decoder. Combine with the established converse to obtain the limit for both.

The intervals need not be computed by the strategy. They are proof witnesses union-bounded over fixed schedules; using an outcome-dependent choice directly inside the conditional moment without the union bound would not be valid.

## Converse (self-contained version of M4's tilted argument)

It suffices to lower-bound the Bayes error for W, since reporting the first player of any R output gives a W procedure. Fix any reference order s. For i=2,...,K let s_i be the order formed by promoting its i-th player to first. The pairs D_i on which s_i differs from s are exactly the pairs of that player with players earlier in s. The D_i partition all possible queries. On a transcript write X_i for the signed total of s-oriented results on D_i. For any fixed strategy the likelihood ratio of s_i to s is rho^(-X_i): the probability of choosing a pair at any history is independent of the unknown order and cancels. Since s and each s_i have different best players, the sum of the error likelihoods on every transcript is at least the smaller likelihood of s and s_i for every i. Averaging these K-1 inequalities and the uniform prior gives

    P_W(error) >= 1/[K!(K-1)] E_s[sum_i min(1,rho^(-X_i))].

Fix r in [1/2,1), set mu=2r-1 and I_+=D(Bern(r)||Bern(p)), I_-=D(Bern(1-r)||Bern(p)). Let n1=floor((K-1)N/K), n2=N-n1. Under a new law Q, make s-oriented results truthful with probability r for the first n1 games. Then select a least-queried class D_i* so far; its count n_i is at most n1/(K-1)<=n2. In the last n2 games use truth probability 1-r for D_i*, and p otherwise. Let n'<=n2 be the number of D_i* games in that segment. The choice i* and all probabilities under Q are predictable. Under Q the log-likelihood increment of P_s relative to Q has predictable mean -I_+, -I_-, or 0 respectively. Each is bounded in absolute value by a constant depending only on p,r. For every fixed i, the increment of X_i minus its predictable mean is also bounded; on the selected class the sum of its predictable means is mu(n_i-n'). By Azuma's inequality applied to the log-likelihood martingale and all K-1 score martingales, and a union bound, with Q-probability at least 1/2 both

    log(dP_s/dQ) >= -n1 I_+ - n' I_- - O_K,p,r(sqrt(N)),
    X_i* <= mu(n_i-n') + O_K,p,r(sqrt(N)).

Here the constants can make each exceptional probability <=1/(2K), independently of the strategy; the inequality for the random i* is valid on the event all fixed-i martingales satisfy the bounds. Since I_-=I_++mu log(rho)>=mu log(rho) and n_i,n'<=n2,

    n' I_- + mu log(rho)(n_i-n')^+ <= n2 I_-.

In the Bayes lower bound keep only term i* (chosen from the transcript, so the pointwise inequality still holds), change measure to Q, and restrict to the event above. This gives a positive K-dependent constant times exp(-n1 I_+-n2 I_- - O_K,p,r(sqrt(N))). With a=1/K, choose `r=p^(1-a)q^a / F` and `1-r=q^(1-a)p^a / F`. Then r>=1/2 and I_-=D(Bern(r)||Bern(q)). In the weighted sum (1-a)I_+ + a I_-, the coefficients of log(r) and log(1-r) combine with their normalized defining expressions to give exactly -log(F). Rounding in n1 changes the exponent by a constant. This proves the converse for both objectives, with a sublinear O_K,p(sqrt(N)) term.

## Liar-sorting corollary

On any error path with U upsets, the witness weighted signed sum is at least a(N-U)-bU=aN-U. The lemma yields K U >= N-L+1. Thus the same policy correctly sorts on every path with at most e upsets if N >= Ke+L. The universal adversary in LOWER_BOUND.md shows N_K(e)>=Ke+S(K), so the optimal lie fraction tends to 1/K for every K. The exact additive upper bound S(K) is certified through K=8 in LIAR_PROOF.md.

At K=3,4,5,6,7 the hard-first tie rule in LIAR_PROOF.md improves the upper additive constant to S(K), without changing the exponent: the proof here only uses (i) consistency with nonzero signs, (ii) an unchanged order and minimum adjacent query while m>0, and (iii) a zero-record query if m=0. The hard-first policy has all three properties.

The original leftmost adjacent policy's worst-case additive constant L is sharp, not just an artifact of its proof. Take the reverse of the starting order as the reference order and give truthful answers until total. The leftmost zero comparison inserts each new player into the already sorted prefix; in reverse input the player is better than every earlier one and bubbles left one slot at a time, making all L pairs appear exactly once. Now all consecutive margins are 1. For e>=1, give `(K−1)e−1` further confirming answers. The common min-margin rounds leave the first K−2 margins at e+1 and the last at e. Then give e contrary answers on that last edge, which is the unique minimum throughout until it is zero. At time `Ke+L−1`, both the current order and the order reversing that last pair have e upsets. At e=0, stop one comparison before reverse insertion finishes: the remaining unqueried consecutive pair permits two noiselessly consistent orders. Thus the fixed policy needs Ke+L in the worst case, though other policies can do better.

## Why a sublinear pilot cannot commit to one comparison set

Consider any strategy that uses o(N) pilot games, then commits to a proper subset of the unordered pairs and never leaves that subset, even if later pair selection and the decoder are adaptive. On any possible deterministic pilot path with length m=o(N), pick an omitted pair and two orders differing only by swapping those players in the top two positions. The probability of that pilot result path is at least q^m under either order. All subsequent comparisons have identical laws under the two orders, even conditionally on their outcomes. The sum of their conditional errors is at least one, for either objective. The uniform Bayes error is therefore at least q^m/K!. This also holds for randomized strategies by conditioning on their random tape and choosing the two orders per tape; the prior is uniform and independent of the tape. Thus no such pilot-and-commit scheme can give a positive exponent. The minimum-margin strategies above repair guesses online instead of committing.

## Optional shorter winner-only strategy

A second genuine strategy has an O_K(N) rather than O_K(N^(2L)) prefactor. Maintain a directed forest of nonzero net records, each component an out-tree. If disconnected, compare two roots and join by the winner-to-loser edge with margin 1. Such an edge has no nonzero record because all nonzero records are in the forest. If connected, compare an edge of smallest margin; increase/decrease its margin according to the result and delete it at zero. Deletion leaves two out-trees. At the end guess any root.

Let d=K-1, m_t=0 if disconnected and otherwise the smallest margin, M=max_t m_t, and u a time attaining M. Every active record is bounded in absolute value by M+1, since increases occur at the current minimum or on insertion at 1. If M>0, at u exactly d records have magnitudes in [M,M+1]. On a winner error there are at most d-1 positive final true-oriented records, since a connected out-tree with d correct edges has the true winner at its root. Hence some edge w active at u has final x_w(N)<=0. Define f(z)=min(a z,b z). For any pair, optimally choosing independently a or b on [1,u] and [u+1,N] gives a weighted sum f(x_e(u))+f(x_e(N)-x_e(u))<=f(x_e(N))<=a max(x_e(N),0); the first inequality follows because min over one common coefficient is at least the sum of the two independent minima. For w, write v=x_w(u), y=x_w(N)<=0. If v>=M the sum is a v+b(y-v)<=-(b-a)M; if v<=-M and y<=v it is b y<=-b M; if v<=-M and y>v it is b v+a(y-v) <= -(b-a)M. Thus the entire tilt score is at most -(b-a)M+a(d-1)(M+1)=a(d-1). For M=0 every record has absolute value at most 1, and weight a everywhere gives the same bound on error. There are N+1 possible switch times and four assignments of the two coefficients per pair, for exactly (N+1)4^L parameter choices (some induce identical schedules). Each such fixed choice is predictable under the filtration used above, so the exact conditional moment and Markov apply. Their union yields

    P_W(error) <= (N+1) 4^L rho^((K-2)/K) exp(-N C_(1/K)(p)).

The same deterministic forest witness recovers the known optimal budget for maximum finding with lies. If U upsets occur on an error path, `aN-U <= tilt score <= a(K-2)`, so N=Ke+K−1 guarantees correctness against e lies. Conversely, at N=Ke+K−2, feed truthful results from any order s for the first N−e games. Among the K−1 disjoint classes D_i of the converse, at least one has at most e queries in that prefix. Feed truthful results according to its promoted order s_i in the last e games. The common transcript has at most e lies relative to each of s and s_i, which have different winners. Thus the exact winner budget is Ke+K−1.

## Reproduction

`python3 exact_checks.py --m1 /tmp/mm33_m1 --m3 /tmp/mm33_m3 --depth 13 --liar-e 6 > CHECKS.txt` checks finite-horizon policy values and ranking tilt witness certificates. (The exact table is written to `RESULTS.tsv`.) To regenerate the independent labelled winner-forest witness check in `CHECKS_FOREST.txt`, run `python3 -c 'from exact_checks import Model,forest_certificate_checks; print(*(f"K={k}: {forest_certificate_checks(Model(k),13)}" for k in (3,4,5)),sep="\n")'`. Exact fractions, rational comparisons and integer arithmetic throughout; decimal columns are long division, not floating point. M1 and M3 are private artifacts 1918792225635153 and 2251546959041969. See RESULTS.tsv and CHECKS.txt for what was run. These checks are not used to prove the exponent.
