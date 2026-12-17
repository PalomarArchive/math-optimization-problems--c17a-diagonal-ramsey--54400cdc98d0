# Diagonal Ramsey Upper Bound: `C_17 <= 341783 / 100000`

Lean 4.36.0 + Mathlib formalization proving the asymptotic diagonal Ramsey bound
`R(k, k) <= ceil((341783 / 100000)^k)` for all sufficiently large `k`
(`341783 / 100000 = 3.41783`), corresponding to constant `17a` in
`teorth/optimizationproblems`.

The target theorem in `Challenge.lean` (proved without `sorry` in `Solution.lean`)
uses only standard Mathlib definitions (`SimpleGraph.CliqueFree` and `ℝ`):

```lean
theorem C17aRamsey.diagonal_ramsey_upper_bound :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ n : ℕ, ((341783 : ℝ) / 100000) ^ k ≤ (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)
```

Relative to `teorth/optimizationproblems` `constants/17a.md`, `3.41783` lowers the
previously recorded starred bound `exp(1230936335241469 / 10^15)` (approx. `3.42443445427833...`)
by more than `0.00660`, lowers Gu (2026) (`exp(615855045157931 / 500000000000000)`,
approx. `3.42708515...`) by more than `0.00925`, and lowers the recorded unstarred bound
`4 * exp(-0.14 / e) = 3.7992027396...` by more than `0.38137`. Here an asterisk
denotes limited independent verification under the registry's table convention;
this formalization is likewise currently `unreviewed`.

## Proof Architecture

This formalization adapts the two-set score potential and weight-increase recursion
of Gu (2026) (`doi:10.5281/zenodo.25218092`, building on Chen–Fan–Wang `arXiv:2612.04894v1`).
On top of the reused analytic lemmas (score potential, extremal-pair weights, local
scalar inequality, and weight-increase step), the recursion is modified as follows:

1. **Shared extended diagonal table**: A single 566-row density table on
   `x ∈ [0.34, 0.585]` (501 rows on `[0.34, 0.50]` plus 65 rows on
   `(0.50, 0.585]`) simultaneously produces the diagonal bound at `x = 1/2` and
   certifies all 16 supporting off-diagonal tangents `I_0, ..., I_15` via
   two-sided density-split covers (943 segments total).
2. **Color-swapped transpose tangents**: Each tangent `I_k = (a_k, b_k)` and outer
   tangent `O_j = (a_j, b_j)` enters the pool together with its transpose `(b, a)`,
   giving negative-slope lines used on the lower portion of the outer recursion.
3. **Two-tangent outer envelope and smooth schedules**: Two 501-row outer tables
   (`x_bar = 0.380` and `x_bar = 0.352`) yield `O_0` and `O_1` via blue-degree
   peeling, using cubic initial-threshold and target-slope schedules on a
   power-clustered grid (`gamma = 1.3`).
4. **Joint contraction**: A single contraction factor `mu < 1` (`mu <= 0.999718`)
   covers all three tables (`O_0`, `O_1`, `D`), closing `{I_0..I_15, O_0, O_1}` to
   zero excess by induction. Re-evaluating `D` at zero excess gives a density-`1/2`
   row with `alpha + theta <= 1383737149025125 / 2^50 < log(341783 / 100000)`
   (`exp(alpha + theta) <= 3.4178288`).

### Module Layout

- `Challenge.lean` — theorem statement (with `sorry` placeholder).
- `C17a/Local.lean` — scalar divergence `Dp`, inequality `Efn`, and unit-interval
  reduction lemmas.
- `C17a/Score.lean` — bilinear form `bilForm`, `scoreK`, `scorePhi`, and
  extremal-pair existence.
- `C17a/Weights.lean` — optimality conditions (`maximal_pair_weights`) and dense
  column-subset extraction (`exists_dense_col_subset`).
- `C17a/Step.lean` — graph-density helpers, without-replacement sampling
  (`exists_dense_subset_of_blue_cap`), and balanced bipartitions.
- `C17a/LocalStep.lean` — asymptotic local step (`local_step_phi`).
- `C17a/Chain.lean` — score induction, `ub_initial`, `ub_change`, `ub_density`,
  `ramsey_of_density_peel`, `ramsey_of_split`, `fixed_point_contraction`, and
  `diagonal_ramsey_of_density_half`.
- `C17a/LogArith.lean` — arbitrary-precision `Nat` interval logarithms at scale
  `SC = 2^50` via power-of-two reduction, 8 CORDIC factors `1 + 2^-j` (certified by
  `decide +kernel` from an `atanh` series), and a 3-term `atanh` tail (`logLH_sound`).
- `C17a/Verifier.lean` — integer checkers `divHi`, `initCheck`, `advStep`
  (with heuristic Padé-(4,4) `pickR` whose output is certified by exact `ok1`/`ok2`
  inequalities), `runSlice`, `cutCheck`, and balanced binary-tree `allRange`.
- `C17a/CertBridge.lean` — row-range chaining (`TableRangeValid`, `shard_sound`),
  `checkOuter`, `checkSplits`, `checkFinal`, and `verify_diagonal_ramsey`.
- `C17a/Data.lean` — 1,568 precomputed rows, 2 outer tangents, 16 inner tangents,
  and 16 split covers.
- `C17a/Cert_00.lean`–`C17a/Cert_11.lean` — 12 load-balanced certificate shards
  checking all 365,119 weight-increase steps via `decide +kernel`.
- `Solution.lean` — chains the 12 shards, verifies outer lines, splits, and the
  final diagonal inequality, and proves `C17aRamsey.diagonal_ramsey_upper_bound`.

## Scope & Limitations

- The threshold `N` in `C17aRamsey.diagonal_ramsey_upper_bound` is non-effective.
- The numerical certificate uses arbitrary-precision `Nat` arithmetic scaled
  by `2^50` (not fixed-width machine integers) and checks all steps via the Lean
  kernel (`decide +kernel`), relying only on the three standard axioms `propext`,
  `Classical.choice`, and `Quot.sound`.
- The split certificates are finite interval covers (not disjoint partitions) of
  `[0, cap]`.
- This formalization has not yet undergone external human peer review.

## Building & Verification

Requires Lean `v4.36.0` (see `lean-toolchain`). From this directory:

```bash
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

## License

MIT License. Copyright (c) 2026 G. Du. See the repository root `LICENSE` file,
which also retains the MIT attribution for Gu (2026).
