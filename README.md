# Diagonal Ramsey Upper Bound (`C_17a`)

We prove the following asymptotic diagonal Ramsey bound in [`upper-bound-lean/`](upper-bound-lean/) (Lean 4.36.0):

```lean
theorem C17aRamsey.diagonal_ramsey_upper_bound :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ n : ℕ, ((341783 : ℝ) / 100000) ^ k ≤ (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)
```

In particular, $R(k, k) \le \lceil (341783 / 100000)^k \rceil$ for all sufficiently large $k$, yielding

$$\limsup_{k \to \infty} R(k, k)^{1/k} \le \frac{341783}{100000} = 3.41783$$

for constant `17a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/17a.html) (existence of $\lim_{k \to \infty} R(k, k)^{1/k}$ remains open). On `constants/17a.md` (snapshot `ee10951baedb`, 2026-12-17), this lowers the starred candidate `[NW2026-17a]` (`exp(1230936335241469 / 10^15) ≈ 3.42443445427833... < 3.424434455*`), `[Gu2026]` (`< 3.4270852*`), and the unstarred record `[GNNW2024]` (`4 e^{-0.14/e} ≈ 3.7992027396...`), adapting the score recursion of `[Gu2026]` (building on `[CFW2026]`).

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for the proof overview, baseline table, references, and verification details.

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake build
```

## Integrity

`SHA256SUMS.txt` at the repository root covers all tracked files across the repository outside itself. `upper-bound-lean/SHA256SUMS.txt` covers only files inside `upper-bound-lean/` outside itself.

## AI Assistance

Prepared with AI assistance.

## License

MIT License. Copyright (c) 2026 G. Du. See [`LICENSE`](LICENSE) and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) (retaining the verbatim upstream MIT notice `Copyright (c) 2026 FireflySentinel`).
