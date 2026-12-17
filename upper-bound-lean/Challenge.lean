module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace C17aRamsey

/-- Asymptotic upper bound on diagonal Ramsey numbers: for all sufficiently large `k` and
    every `n ≥ (341783 / 100000)^k`, every simple graph `G` on `Fin n` or its complement `Gᶜ`
    contains a clique of size `k`. -/
theorem diagonal_ramsey_upper_bound :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ n : ℕ, ((341783 : ℝ) / 100000) ^ k ≤ (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  sorry

end C17aRamsey
