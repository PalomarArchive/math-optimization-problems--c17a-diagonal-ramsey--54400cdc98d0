module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic

/-!
# Diagonal Ramsey Upper Bound (`C_17 <= 341783 / 100000`)

Challenge specification for `teorth/optimizationproblems` constant `17a`
(exponential growth constant for diagonal Ramsey numbers).

States `C17aRamsey.diagonal_ramsey_upper_bound` using only standard Mathlib
definitions (`SimpleGraph.CliqueFree` and `ℝ`): there exists `N : ℕ` such that
for all `k ≥ N` and `n ≥ (341783 / 100000)^k`, no simple graph `G` on `Fin n`
satisfies both `G.CliqueFree k` and `Gᶜ.CliqueFree k`. In particular,
`R(k, k) ≤ ⌈(341783 / 100000)^k⌉` for all sufficiently large `k`, yielding
`limsup_{k → ∞} R(k, k)^(1/k) ≤ 341783 / 100000 = 3.41783` (existence of the
limit remains open; the threshold `N` is non-effective).
-/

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
