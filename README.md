# Diagonal Ramsey Upper Bound (`C_17 <= 341783 / 100000`)

This repository contains the Lean 4.36.0 + Mathlib formalization in
[`upper-bound-lean/`](upper-bound-lean/) proving:

```lean
theorem C17aRamsey.diagonal_ramsey_upper_bound :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ n : ℕ, ((341783 : ℝ) / 100000) ^ k ≤ (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)
```

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for the proof
architecture, scope and limitations, attribution to Gu (2026) and Chen–Fan–Wang
(2026), and build instructions (`lake exe cache get && lake build`).

## AI Assistance

Prepared with AI assistance.

## License

MIT License. Copyright (c) 2026 G. Du. See [`LICENSE`](LICENSE).
