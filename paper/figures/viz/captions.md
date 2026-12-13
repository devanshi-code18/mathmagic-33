Set 3, Math Magic house style. Neutral wording: no optimality claim. A bracketed sentence marked [once verified] can be
added when the matching Lean theorem lands. "Chase-the-runner-up rule": before each game, find the two most likely
orders given the results so far and play the game that separates them; at the end, guess the most likely order.

Fig 0 (first page). A tournament of nine games between three players, played with the chase-the-runner-up rule (the
better player wins each game with probability 2/3). Each band is one order (colours as in Fig 1); its width is that
order's probability after each game. Two upsets push the wrong order ahead, and the next games recover the true order
C>A>B. [Drawn only when (K,N) = (3,9) is in the verified range: with 9 games this strategy names the right order with
probability 29792/59049.]

Fig 1a. (a) The six orders of three players (best first) form a hexagon; neighbours differ by one adjacent swap.
(b) A game between two players cuts the hexagon into two arcs of three orders; the result adds one upset to every order
on the losing arc. (c) A state after four games; disc area is the probability of each order (p = 2/3). The margin of a
game is how many more upsets the best order on the far side of that game has than the leading order (0 when the game
splits two co-leaders). The chase-the-runner-up rule plays a game of minimum margin (red cut).
This rule is optimal for every N and every p in (1/2, 1) (Lean-verified).

Fig 1b. The chase-the-runner-up rule as a 3-game strategy for three players. Disc area is the probability of each
order; the red cut is the next game. A leaf shows the guess and the chance that the games go that way and the guess is
right. The eight leaves sum to 28/81, below the ceiling (4/3)^3/3! = 32/81, because two leaves contain a cycle.

Fig 2. Success probability P(K, N) against the number of games N (p = 2/3), one colour per K, from the exact solvers.
(a) Guessing the full order, with the ceiling (4/3)^N/K! (dotted, same colour); ringed points mark N = g(K), the last N
on the ceiling. (b) Guessing the winner.

Fig 3. Results tables in the layout of Math Magic (February 2020): players across, games down, success probability in
each cell. White: entries of Friedman's 2020 tables. Light blue: new values checked two independent ways (two programs,
or a program and a formula). Lavender: new values computed one way. Grey: only bounds known.
[once verified: every entry of Friedman's tables is optimal.]

Fig 4. Staircase of upsets. Sorting K players when up to e results may be upsets takes at least K e + S(K) games: the
base step is noiseless sorting, S(K) games, and each upset allowed adds K more. Drawn for K = 3 and 4.
[once verified: K e + S(K) games also suffice for K = 3 and 4; set liar_claim to "exact".]

HTML (out/mm33_tables_snippet.html): the extended tables in the markup of 0220.html (same table attributes, FFFFDD
headers, red probabilities, coloured cells for new results), ready to paste; mm33_tables_preview.html wraps it in his
page header for viewing.
