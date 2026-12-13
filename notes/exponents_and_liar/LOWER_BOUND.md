# Universal lower bound for sorting with comparison lies

**Theorem.** Let N_K(e) be the smallest worst-case number of adaptive player comparisons that guarantees the exact order of K>=2 players against at most e false answers. Let S(K) be the smallest worst-case number of comparisons to sort noiselessly. For every integer e>=0,

    N_K(e) >= K e + S(K).

**Proof.** Suppose the strategy has maximum budget N=K e + S(K)−1. Pad if necessary so that every transcript has exactly N comparisons. Put n=N−e=(K−1)e+S(K)−1. First, consider the possible transcripts of the first n comparisons when all answers are truthful. Some such transcript and compatible true order s have an adjacent pair of s that is queried at most e times:

1. If any such transcript leaves the order ambiguous, consider its partial order and choose any linear extension s. Some consecutive pair of s is incomparable in the partial order: if every consecutive pair were comparable, their relations would imply the entire chain, making s the unique extension. An incomparable pair was queried zero times.
2. Otherwise the strategy restricted to the first n comparisons is a noiseless sorting algorithm. Compress its comparison tree by skipping every comparison whose result is already implied by the transitive closure of earlier results; feed those results internally to the subsequent decisions. This preserves the noiseless sorting output. Consequently some branch of the compressed tree has at least S(K) actual comparisons. Those comparisons are distinct (a repeat would already be implied). At most K−1 of those distinct pairs are consecutive in the true order s on that branch, so the corresponding original prefix uses at least S(K)−(K−1) comparisons of nonconsecutive pairs. It uses at most

       n−(S(K)−(K−1))=(K−1)(e+1)−1

   comparisons of consecutive pairs, and one of the K−1 such pairs has at most e queries.

Take the prefix and pair from the claim, and let s' be s with just that consecutive pair swapped. They agree on every other possible comparison. For the remaining e queries answer truthfully according to s'. The complete transcript has at most e lies under s because only suffix games can lie and there are e of them. It also has at most e lies under s' because only prefix games on the selected pair can lie and there are at most e of those. The same transcript is therefore admissible under two different orders; the strategy fails in at least one case. QED.

The proof is for a deterministic worst-case guarantee. Randomizing cannot guarantee zero error against all admissible transcripts: for a fixed finite horizon there are finitely many deterministic strategies, so a random mixture with a positive-probability member that fails cannot provide such a guarantee.

Together with `LIAR_PROOF.md`, this gives exact equality for K<=8 (K=2 by majority; K=3..8 via finite-computer upper certificates). For general K the analytic upper in `PROOF.md` gives N_K(e)<=Ke+binom(K,2), and `LIAR_PROOF.md` improves it by ceil((K−3)/2) for K>=3.
