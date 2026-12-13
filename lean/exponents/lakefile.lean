import Lake
open Lake DSL

package «mm33-le»

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib NoisyTournaments where
  roots := #[`NoisyTournaments.Defs]

@[default_target]
lean_lib MM33LE where
  roots := #[`LE]
