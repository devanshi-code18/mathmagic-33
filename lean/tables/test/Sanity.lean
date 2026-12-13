import NoisyTournaments.Defs

open NoisyTournament

-- K = 2, N = 1: play 0 vs 1, guess the winner.
def t21W : Strategy 2 (Fin 2) 1 := .game 0 1 (by decide) (.leaf 0) (.leaf 1)
#eval (successW (2/3 : ℚ) t21W)
-- K = 3, N = 0: guess player 0.
#eval (successW (2/3 : ℚ) (Strategy.leaf (K := 3) (0 : Fin 3)))
-- K = 3, N = 2 winner: play 0-1, winner vs 2.
def t32W : Strategy 3 (Fin 3) 2 :=
  .game 0 1 (by decide) (.game 0 2 (by decide) (.leaf 0) (.leaf 2))
                        (.game 1 2 (by decide) (.leaf 1) (.leaf 2))
#eval (successW (2/3 : ℚ) t32W)
