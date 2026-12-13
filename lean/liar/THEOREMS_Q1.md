# Q1 additions (agent Q1, Math Magic #33 phase 3)

## liarUpperAllK
- **Lean:** `MM33LC.General.liar_upper_quadratic`, `MM33LC/General.lean`.
- **Statement (as formalized):** `∀ K e : ℕ, 2 ≤ K → NoisyTournament.liarNumber K e ≤ K * e + K * (K - 1) / 2`
  (shared exact-horizon model, LA's Defs.lean; no probability parameter).
- **Backend:** kernel; no native_decide.
- **Audit:** `'MM33LC.General.liar_upper_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- **Proof:** `MaskStrategy.Rules d (card pairs)` with label = mask cardinality; zero moves swap a
  missing adjacent pair (`swap_keeps`, `swap_reverses`), `card_orient`, `card_pair`.
