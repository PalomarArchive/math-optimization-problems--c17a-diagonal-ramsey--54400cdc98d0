# Diagonal Ramsey Upper Bound (`C_17 <= 341783 / 100000`)

This package proves the asymptotic diagonal Ramsey bound $R(k, k) \le \lceil (341783 / 100000)^k \rceil$ for all sufficiently large $k$, yielding

$$\limsup_{k \to \infty} R(k, k)^{1/k} \le \frac{341783}{100000} = 3.41783$$

for constant `17a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/17a.html) (existence of $\lim_{k \to \infty} R(k, k)^{1/k}$ is open; upper bounds on $C_{17}$ are interpreted as bounding the limit superior).

`Challenge.lean` states the target theorem using only standard Mathlib definitions (`SimpleGraph.CliqueFree` and `ℝ`):

```lean
theorem C17aRamsey.diagonal_ramsey_upper_bound :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ n : ℕ, ((341783 : ℝ) / 100000) ^ k ≤ (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)
```

`Solution.lean` proves the same statement without importing `Challenge.lean`.

## Prior Upper Bounds

Compared against `teorth/optimizationproblems` `constants/17a.md` (commit `ee10951baedb`, 2026-12-17):

| Upper Bound | Reference | Status on `constants/17a.md` | Margin above `3.41783` |
| :--- | :--- | :--- | :--- |
| $4 - 2^{-7} = 3.9921875$ | `[CGMS2023]` | Unstarred | `> 0.57435` |
| $4 e^{-0.14/e} \approx 3.7992027396\dots$ | `[GNNW2024]` | Unstarred (recorded unstarred bound) | `> 0.38137` |
| $3.4451$ | `[CFW2026]` | Not listed as a table row (cited in `[Gu2026]` note) | `> 0.02727` |
| $e^{615855045157931 / 500000000000000} \approx 3.42708515\dots < 3.4270852^*$ | `[Gu2026]` | Starred (`*`, independently replayed numerically by `[Kaw2026-17a]`) | `> 0.00925` |
| $e^{1230936335241469 / 10^{15}} \approx 3.42443445427833\dots < 3.424434455^*$ | `[NW2026-17a]` | Starred (`*`) | `> 0.00660` |
| $341783 / 100000 = 3.41783$ | This work | Unreviewed Lean 4.36.0 formalization | — |

Per the `teorth/optimizationproblems` `README.md`, an asterisk (`*`) marks bounds for which available verification is currently at minimal levels.

## Proof Architecture

This work adapts the two-set score potential and weight-increase recursion of `[Gu2026]` (building on `[CFW2026]`) to obtain the bound `341783 / 100000` (broader priority beyond the listed `constants/17a.md` entries is left open). Whereas `[NW2026-17a]` retains `[Gu2026]`'s original off-diagonal bounds, applies a 192-panel recursion for an updated coefficient tradeoff, and runs a 457-level diagonal recursion with 78,153 weight increases (per `constants/17a.md`), the formulation here closes two outer tables and a single extended diagonal table jointly with 16 split-derived inner tangents and their color-swapped transposes. The Lean 4 formalization and numerical certificate data were authored from scratch; the upstream companion repository (`diagonal-ramsey/paper`) contains only the paper and a Python checker, with no Lean files. Throughout the tables below, the coordinate is `x = 1 - p` (where `p` is the red-edge density), and all grid values are quantized to integer multiples of `2^{-50}` (`SC = 2^50`):

1. **Diagonal table (`D`)**: A single 566-row table over nominal endpoints `x ∈ [≈ 0.34, ≈ 0.585]` (501 rows on `[≈ 0.34, 0.5]` with exact `x = 1/2` at index `500`, plus 65 rows on `(0.5, ≈ 0.585]`) supplies the diagonal bound at `x = 1/2` and certifies 16 supporting off-diagonal tangents `I_0, ..., I_15` via 16 split covers totaling 943 closed interval segments (adjacent intervals share endpoints).
2. **Color-swapped transpose tangents**: Each tangent line `(a, b)` in `{I_0, ..., I_15, O_0, O_1}` is paired with `(b, a)` by exchanging the two colors (`makePool`).
3. **Outer tables (`O_0`, `O_1`)**: Two 501-row tables ending at nominal endpoints `x_bar ≈ 0.380` and `x_bar ≈ 0.352` yield `O_0` and `O_1` via blue-degree peeling, constructed offline using cubic initial-threshold and target-slope schedules on a power-clustered grid (`gamma = 1.3`, quantized to `2^{-50}`).
4. **Joint contraction**: Iteration with a common contraction factor `mu = 1125581978958941 / 2^50 ≈ 0.9997176 < 0.999718` across `O_0`, `O_1`, and `D` eliminates the additive error (`fixed_point_contraction`). At `x = 1/2` (`rows_D[500]`), `alpha + theta = 1383737149025125 / 2^50 < log(341783 / 100000)` (`exp(alpha + theta) ≈ 3.41782873 <= 3.4178288`).

### Module Layout

- `Challenge.lean` — Target statement (with the sole isolated Comparator placeholder `sorry`).
- `C17a/Local.lean` — Scalar divergence `Dp`, inequality `Efn`, and unit-interval reduction lemmas.
- `C17a/Score.lean` — Bilinear form `bilForm`, `scoreK`, `scorePhi`, and extremal-pair existence.
- `C17a/Weights.lean` — Optimality conditions (`maximal_pair_weights`) and dense column-subset extraction (`exists_dense_col_subset`).
- `C17a/Step.lean` — Graph-density helpers, without-replacement sampling (`exists_dense_subset_of_blue_cap`), and balanced bipartitions.
- `C17a/LocalStep.lean` — Asymptotic local step (`local_step_phi`).
- `C17a/Chain.lean` — Score induction (`ub_initial`, `ub_change`, `ub_density`), `ramsey_of_density_peel`, `ramsey_of_split`, `fixed_point_contraction`, and `diagonal_ramsey_of_density_half`.
- `C17a/LogArith.lean` — `Nat` interval logarithms at scale `SC = 2^50` using power-of-two reduction, 9 certified log constants (`ln 2` and `ln(1 + 2^-j)` for `j = 1..8`, checked via `decide +kernel` from an `atanh` series), and a 3-term `atanh` tail (`logLH_sound`, proved in this module using Mathlib).
- `C17a/Verifier.lean` — Integer checkers `divHi`, `initCheck`, `advStep` (with heuristic Padé-(4,4) `pickR`; each proposed update is checked by `advCond`), `runSlice`, `cutCheck`, and balanced binary-tree `allRange` (soundness lemmas proved in this module using Mathlib).
- `C17a/CertBridge.lean` — Row-range chaining (`TableRangeValid`, `shard_sound`), `checkOuter`, `checkSplits`, `checkFinal`, and `verify_diagonal_ramsey` (`allRange_join` combines two previously proved adjacent `allRange` subtrees).
- `C17a/Data.lean` — 1,568 precomputed rows (`501 + 501 + 566`), 2 outer tangents, 16 inner tangents, and 16 split covers (943 segments).
- `C17a/Cert_00.lean`–`C17a/Cert_11.lean` — 12 certificate shards (12,082 chunks) checking all 365,119 strict weight-increase steps via `decide +kernel`.
- `Solution.lean` — Chains the 12 shards, checks outer lines, splits, and the final diagonal inequality, and proves `C17aRamsey.diagonal_ramsey_upper_bound`.

## Scope & Limitations

- **Statement vs. catalog constant**: `Challenge.lean` proves the eventual finite-graph inequality without defining `R(k, k)`, `C_17`, or `limsup`; the corollary `limsup_{k -> infty} R(k, k)^{1/k} <= 3.41783` is immediate but outside Lean. The threshold `N` is non-effective.
- **Verification boundary**: The package contains 24 `.lean` files. `Solution.lean` and the 22 modules under `C17a/` contain zero `sorry`, `admit`, custom `axiom`, or `native_decide`; the sole `sorry` is the Comparator placeholder in `Challenge.lean`. Certificates are checked by `decide +kernel` on `Nat` at scale `2^50`; axioms: `[propext, Classical.choice, Quot.sound]`.
- **Offline data**: The grids, schedules, tangent lines, split covers, and step hints were generated offline (generation scripts are not included); all certificate conditions and their soundness proofs are checked inside Lean.
- **Review status**: This formalization has not undergone independent external human peer review (`review.status: "unreviewed"`).

## Building & Verification

Requires Lean `v4.36.0` and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lean-toolchain` and `lakefile.toml`). From this directory:

```bash
lake exe cache get
lake build
```

Default targets are `Challenge` and `Solution`. To inspect axiom dependencies directly:

```bash
printf 'import Solution\n#print axioms C17aRamsey.diagonal_ramsey_upper_bound\n' | lake env lean --stdin
```

External specification checking is not invoked by `lake build` and must be run separately against `comparator.json` with Comparator.

**Integrity**: `SHA256SUMS.txt` in this directory covers only files inside `upper-bound-lean/` outside itself; repository-root files (`README.md`, `LICENSE`, `THIRD_PARTY_NOTICES.md`, `.gitattributes`, `.gitignore`) are covered by `../SHA256SUMS.txt`.

## References

- **`[CGMS2023]`** M. Campos, S. Griffiths, R. Morris, and J. Sahasrabudhe, *An exponential improvement for diagonal Ramsey*, `arXiv:2303.09521` (2023).
- **`[GNNW2024]`** P. Gupta, N. Ndiaye, S. Norin, and L. Wei, *Optimizing the CGMS upper bound on Ramsey numbers*, `arXiv:2407.19026` (2024).
- **`[CFW2026]`** G. Chen, Q. Fan, and C. Wang, *A new upper bound for diagonal Ramsey numbers $R(n, n)$*, `arXiv:2612.04894v1` (2026).
- **`[Gu2026]`** Q. (Alex) Gu, *Diagonal Ramsey numbers: an upper bound of $3.4271^k$ and a logarithmic second-order term in the lower bound*, Zenodo v5 (2026), `doi:10.5281/zenodo.25218092` (companion repository `FireflySentinel`, commit `30cf991dcd247924f1c3b4f7d0eb8bae53999f50`, `diagonal-ramsey/paper`; full URL in `formalization.yaml` and `../THIRD_PARTY_NOTICES.md`).
- **`[Kaw2026-17a]`** R. R. Kawane, independent zero-float replay of the `[Gu2026]` diagonal Ramsey upper bound (`mrsoarer-rgb/optimization-constants-replays`, commit `06cf8e137608086f6bec1314662759cbb8b6d1f5`, `c17a-gu2026`).
- **`[NW2026-17a]`** D. Wright, *An off-diagonal refinement for the exponential growth of diagonal Ramsey numbers* (`d3lefts/d3lefts`, commit `92fdb3f0766bfac557cb583f8125dd9181d4cc04`, `research/optimization-constants/2026-12-16/17a`).

## AI Assistance

Prepared with AI assistance.

## License

MIT License. Copyright (c) 2026 G. Du. See [`../LICENSE`](../LICENSE) and [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md) (which preserves the verbatim upstream MIT notice `Copyright (c) 2026 FireflySentinel`). Retain both files if redistributing `upper-bound-lean/` separately.
