module

public import C17a.Weights

@[expose] public section

namespace C17a

open scoped BigOperators
open Finset Filter Topology

/-- Elementary bound `z * (log z)^2 ≤ 4` for `z ∈ [0, 1]`. -/
lemma mul_log_sq_le_four {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    z * (Real.log z) ^ 2 ≤ 4 := by
  rcases eq_or_lt_of_le hz0 with rfl | hzp
  · simp
  have hs : 0 < Real.sqrt z := Real.sqrt_pos.mpr hzp
  have h1 : Real.log (1 / Real.sqrt z) ≤ 1 / Real.sqrt z := by
    linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hs)]
  have h2 : Real.log (1 / Real.sqrt z) = -Real.log z / 2 := by
    rw [one_div, Real.log_inv, Real.log_sqrt hzp.le]; ring
  have h3 : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hzp.le hz1)
  have h4 : Real.sqrt z * (-Real.log z) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left (h2 ▸ h1) hs.le
    rw [mul_div_cancel₀ _ hs.ne'] at this; linarith
  have h5 := sq_le_sq' (by nlinarith) h4
  rw [mul_pow, Real.sq_sqrt hzp.le, neg_sq] at h5
  nlinarith

/-- Uniform quadratic Taylor bound for `z * exp((B - w * log z) / τ)` on `z ∈ [0, 1]`. -/
lemma z_exp_taylor {z w B τ M : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hw : 0 < w)
    (hB : |B| ≤ M) (hτ : max 2 (2 * M + 4 * w) ≤ τ) :
    z ^ (1 - w / τ) * Real.exp (B / τ) ≤
      z + z * (B - w * Real.log z) / τ +
        (Real.exp (w + 1) * (M ^ 2 + 4 * w ^ 2) + 8 * Real.exp 1 + 4 * (M + 2 * w)) / τ ^ 2 := by
  have hτ2 : 2 ≤ τ := le_trans (le_max_left _ _) hτ
  have hτ0 : 0 < τ := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg B).trans hB
  have hτMw : 2 * M + 4 * w ≤ τ := le_trans (le_max_right _ _) hτ
  have h1wt : 0 < 1 - w / τ := by
    rw [sub_pos, div_lt_one hτ0]; linarith
  rcases eq_or_lt_of_le hz0 with rfl | hzp
  · rw [Real.zero_rpow h1wt.ne']; simp; positivity
  by_cases hbig : Real.exp (-τ) ≤ z
  · have hlog_neg : -τ ≤ Real.log z := by
      have := Real.log_le_log (Real.exp_pos _) hbig; rwa [Real.log_exp] at this
    have hlog_le : Real.log z ≤ 0 := Real.log_nonpos hzp.le hz1
    let y := (B - w * Real.log z) / τ
    have hy : |y| ≤ w + 1 := by
      dsimp [y]; rw [abs_div, abs_of_pos hτ0, div_le_iff₀ hτ0]
      have htri := abs_sub B (w * Real.log z)
      have hwl : |w * Real.log z| = w * (-Real.log z) := by
        rw [abs_mul, abs_of_pos hw, abs_of_nonpos hlog_le]
      nlinarith
    have heq : z ^ (1 - w / τ) * Real.exp (B / τ) = z * Real.exp y := by
      rw [Real.rpow_def_of_pos hzp, ← Real.exp_add]
      conv_rhs => rw [← Real.exp_log hzp, ← Real.exp_add]
      congr 1; dsimp [y]; field_simp; ring
    rw [heq]
    have hexp := mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq hy) hzp.le
    have hsq : z * (B - w * Real.log z) ^ 2 ≤ 2 * (M ^ 2 + 4 * w ^ 2) := by
      have h1 : (B - w * Real.log z) ^ 2 ≤ 2 * B ^ 2 + 2 * w ^ 2 * (Real.log z) ^ 2 := by
        nlinarith [sq_nonneg (B + w * Real.log z)]
      have h2 := mul_le_mul_of_nonneg_left h1 hzp.le
      have h3 : z * B ^ 2 ≤ M ^ 2 := by
        have : B ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM0])
        nlinarith
      have h4 := mul_log_sq_le_four hzp.le hz1
      nlinarith
    have hrew : z * (1 + y + Real.exp (w + 1) * y ^ 2 / 2) =
        z + z * (B - w * Real.log z) / τ + Real.exp (w + 1) * (z * (B - w * Real.log z) ^ 2) / 2 / τ ^ 2 := by
      dsimp [y]; ring
    rw [hrew] at hexp
    have htail : Real.exp (w + 1) * (z * (B - w * Real.log z) ^ 2) / 2 / τ ^ 2 ≤
        Real.exp (w + 1) * (M ^ 2 + 4 * w ^ 2) / τ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg τ)
      nlinarith [Real.exp_pos (w + 1)]
    have hextra : 0 ≤ (8 * Real.exp 1 + 4 * (M + 2 * w)) / τ ^ 2 := by positivity
    linarith [show (Real.exp (w + 1) * (M ^ 2 + 4 * w ^ 2) + 8 * Real.exp 1 + 4 * (M + 2 * w)) / τ ^ 2 =
      Real.exp (w + 1) * (M ^ 2 + 4 * w ^ 2) / τ ^ 2 + (8 * Real.exp 1 + 4 * (M + 2 * w)) / τ ^ 2 by ring]
  · push Not at hbig
    have hhalf : (1 / 2 : ℝ) ≤ 1 - w / τ := by
      have : w / τ ≤ 1 / 2 := (div_le_div_iff₀ hτ0 two_pos).mpr (by linarith)
      linarith
    have hzr : z ^ (1 - w / τ) ≤ z ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hzp hz1 hhalf
    have hsz : z ^ (1 / 2 : ℝ) ≤ Real.exp (-(τ / 2)) := by
      have := Real.rpow_le_rpow hzp.le hbig.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.exp_mul, show -τ * (1 / 2) = -(τ / 2) by ring] at this
    have heinv : Real.exp (-(τ / 2)) ≤ 8 / τ ^ 2 := by
      have ht : 0 ≤ τ / 2 := by linarith
      have hge : 1 + (τ / 2) + (τ / 2) ^ 2 / 2 ≤ Real.exp (τ / 2) := by
        simpa [Finset.sum_range_succ, Nat.factorial, add_assoc] using Real.sum_le_exp_of_nonneg ht 3
      rw [Real.exp_neg, ← one_div]
      rw [div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hτ0)]
      nlinarith
    have hB1 : Real.exp (B / τ) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      rw [div_le_one hτ0]; linarith [(abs_le.mp hB).2]
    have h1 : z ^ (1 - w / τ) * Real.exp (B / τ) ≤ 8 * Real.exp 1 / τ ^ 2 := by
      calc z ^ (1 - w / τ) * Real.exp (B / τ)
          ≤ Real.exp (-(τ / 2)) * Real.exp 1 := mul_le_mul (hzr.trans hsz) hB1 (by positivity) (by positivity)
        _ ≤ (8 / τ ^ 2) * Real.exp 1 := mul_le_mul_of_nonneg_right heinv (by positivity)
        _ = 8 * Real.exp 1 / τ ^ 2 := by ring
    have h2 : |z * (B - w * Real.log z) / τ| ≤ 4 * (M + 2 * w) / τ ^ 2 := by
      rw [abs_div, abs_of_pos hτ0, abs_mul, abs_of_pos hzp]
      have hzlog : z * (-Real.log z) ≤ 2 * z ^ (1 / 2 : ℝ) := by
        have hs : 0 < Real.sqrt z := Real.sqrt_pos.mpr hzp
        have hl : Real.sqrt z * (-Real.log z) ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (div_pos one_pos hs)
          rw [one_div, Real.log_inv, Real.log_sqrt hzp.le, ← one_div] at this
          have hmul := mul_le_mul_of_nonneg_left (by linarith : -Real.log z / 2 ≤ 1 / Real.sqrt z) hs.le
          rw [mul_div_cancel₀ _ hs.ne'] at hmul; linarith
        have hmul := mul_le_mul_of_nonneg_left hl hs.le
        rw [← mul_assoc, Real.mul_self_sqrt hzp.le, Real.sqrt_eq_rpow] at hmul; linarith
      have htri : |B - w * Real.log z| ≤ M + w * (-Real.log z) := by
        have h := abs_sub B (w * Real.log z)
        have hwl : |w * Real.log z| = w * (-Real.log z) := by
          rw [abs_mul, abs_of_pos hw, abs_of_nonpos (Real.log_nonpos hzp.le hz1)]
        linarith
      have hnum : z * |B - w * Real.log z| ≤ (M + 2 * w) * z ^ (1 / 2 : ℝ) := by
        have hzle : z ≤ z ^ (1 / 2 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one z]
          exact Real.rpow_le_rpow_of_exponent_ge hzp hz1 (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left htri hzp.le]
      have hnum2 : z * |B - w * Real.log z| ≤ (M + 2 * w) * (8 / τ ^ 2) :=
        hnum.trans (mul_le_mul_of_nonneg_left (hsz.trans heinv) (by linarith))
      rw [div_le_div_iff₀ hτ0 (sq_pos_of_pos hτ0)]
      have hnum3 : z * |B - w * Real.log z| * τ ^ 2 ≤ 8 * (M + 2 * w) := by
        have := mul_le_mul_of_nonneg_right hnum2 (sq_nonneg τ)
        field_simp at this ⊢; linarith
      nlinarith
    have h2' := (abs_le.mp h2).1
    have hpos_e : 0 ≤ Real.exp (w + 1) * (M ^ 2 + 4 * w ^ 2) / τ ^ 2 := by positivity
    linarith [show (Real.exp (w + 1) * (M ^ 2 + 4 * w ^ 2) + 8 * Real.exp 1 + 4 * (M + 2 * w)) / τ ^ 2 =
      Real.exp (w + 1) * (M ^ 2 + 4 * w ^ 2) / τ ^ 2 + 8 * Real.exp 1 / τ ^ 2 + 4 * (M + 2 * w) / τ ^ 2 by ring]

/-- Uniform continuity of `Efn p w r A C` on `[0, 1]`. -/
lemma Efn_uniformContinuousOn (p w r A C : ℝ) :
    UniformContinuousOn (fun q => Efn p w r A C q) (Set.Icc 0 1) := by
  refine isCompact_Icc.uniformContinuousOn_of_continuous ?_
  have hcont : Continuous (fun q : ℝ => Efn p w r A C q) := by
    have hrew : (fun q : ℝ => Efn p w r A C q) = fun q =>
        r * (1 - q) * (Real.log (1 / p) - A) - r * w * ((1 - q) * Real.log (1 - q)) +
        q * (Dp p r - C) - w * (q * Real.log q) := by
      ext q; unfold Efn; ring
    rw [hrew]
    have hml1 : Continuous (fun q : ℝ => q * Real.log q) := Real.continuous_mul_log
    have hml2 : Continuous (fun q : ℝ => (1 - q) * Real.log (1 - q)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    fun_prop
  exact hcont.continuousOn

/-- Log moment bound for `S_L = (1 - m) (1 - r)^σ + m ((m + (1 - m) r)/m)^σ`. -/
lemma log_reweight_bound {m r a σ KL : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ha0 : 0 < a) (hσ : σ = 1 + a)
    (hKL1 : |Real.log (1 - r)| ≤ KL) (hKL2 : |Real.log ((m + (1 - m) * r) / m)| ≤ KL)
    (haKL : a * KL ≤ 1) :
    (1 / σ) * Real.log ((1 - m) * (1 - r) ^ σ + m * ((m + (1 - m) * r) / m) ^ σ) ≤
      (a / σ) * Dp m r + Real.exp 1 * a ^ 2 * KL ^ 2 / 2 := by
  let L1 := 1 - r
  let L2 := (m + (1 - m) * r) / m
  have hL1p : 0 < L1 := sub_pos.mpr hr1
  have hL2p : 0 < L2 := div_pos (by nlinarith) hm0
  have hσp : 0 < σ := by linarith
  have hσ1 : 1 ≤ σ := by linarith
  have hS_pos : 0 < (1 - m) * L1 ^ σ + m * L2 ^ σ := by positivity
  have he1 : L1 ^ σ ≤ L1 * (1 + a * Real.log L1 + Real.exp 1 * (a * Real.log L1) ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos hL1p, hσ, show Real.log L1 * (1 + a) = Real.log L1 + a * Real.log L1 by ring,
        Real.exp_add, Real.exp_log hL1p]
    refine mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq ?_) hL1p.le
    rw [abs_mul, abs_of_pos ha0]; exact (mul_le_mul_of_nonneg_left hKL1 ha0.le).trans haKL
  have he2 : L2 ^ σ ≤ L2 * (1 + a * Real.log L2 + Real.exp 1 * (a * Real.log L2) ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos hL2p, hσ, show Real.log L2 * (1 + a) = Real.log L2 + a * Real.log L2 by ring,
        Real.exp_add, Real.exp_log hL2p]
    refine mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq ?_) hL2p.le
    rw [abs_mul, abs_of_pos ha0]; exact (mul_le_mul_of_nonneg_left hKL2 ha0.le).trans haKL
  have hKL0 : 0 ≤ KL := (abs_nonneg _).trans hKL1
  have hsq1 : (a * Real.log L1) ^ 2 ≤ a ^ 2 * KL ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_nonneg hKL0])) (sq_nonneg a)
  have hsq2 : (a * Real.log L2) ^ 2 ≤ a ^ 2 * KL ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_nonneg hKL0])) (sq_nonneg a)
  have hsum1 : (1 - m) * L1 + m * L2 = 1 := by dsimp [L1, L2]; field_simp; ring
  have hsum2 : (1 - m) * (L1 * Real.log L1) + m * (L2 * Real.log L2) = Dp m r := by
    unfold Dp; dsimp [L1, L2]; rw [show m * ((m + (1 - m) * r) / m * Real.log ((m + (1 - m) * r) / m)) =
      (m + (1 - m) * r) * Real.log ((m + (1 - m) * r) / m) by field_simp]; ring
  have hcomb : (1 - m) * L1 ^ σ + m * L2 ^ σ ≤ 1 + a * Dp m r + Real.exp 1 * a ^ 2 * KL ^ 2 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left he1 (sub_nonneg.mpr hm1)
    have h2 := mul_le_mul_of_nonneg_left he2 hm0.le
    have h3 : (1 - m) * L1 * (Real.exp 1 * (a * Real.log L1) ^ 2 / 2) +
        m * L2 * (Real.exp 1 * (a * Real.log L2) ^ 2 / 2) ≤
        ((1 - m) * L1 + m * L2) * (Real.exp 1 * (a ^ 2 * KL ^ 2) / 2) := by
      have hp1 : 0 ≤ (1 - m) * L1 := mul_nonneg (sub_nonneg.mpr hm1) hL1p.le
      have hp2 : 0 ≤ m * L2 := mul_nonneg hm0.le hL2p.le
      have he1' : Real.exp 1 * (a * Real.log L1) ^ 2 / 2 ≤ Real.exp 1 * (a ^ 2 * KL ^ 2) / 2 := by
        nlinarith [Real.exp_pos 1]
      have he2' : Real.exp 1 * (a * Real.log L2) ^ 2 / 2 ≤ Real.exp 1 * (a ^ 2 * KL ^ 2) / 2 := by
        nlinarith [Real.exp_pos 1]
      have hm1' := mul_le_mul_of_nonneg_left he1' hp1
      have hm2' := mul_le_mul_of_nonneg_left he2' hp2
      linarith
    rw [hsum1, one_mul] at h3
    nlinarith
  have hlog := (Real.log_le_sub_one_of_pos hS_pos).trans (by linarith : (1 - m) * L1 ^ σ + m * L2 ^ σ - 1 ≤
    a * Dp m r + Real.exp 1 * a ^ 2 * KL ^ 2 / 2)
  have hdiv := mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_one hσp.le)
  have hinv1 : 1 / σ * (Real.exp 1 * a ^ 2 * KL ^ 2 / 2) ≤ Real.exp 1 * a ^ 2 * KL ^ 2 / 2 := by
    have : 1 / σ ≤ 1 := (div_le_one hσp).mpr hσ1
    nlinarith [show 0 ≤ Real.exp 1 * a ^ 2 * KL ^ 2 / 2 by positivity]
  have hrew : 1 / σ * (a * Dp m r + Real.exp 1 * a ^ 2 * KL ^ 2 / 2) =
      (a / σ) * Dp m r + 1 / σ * (Real.exp 1 * a ^ 2 * KL ^ 2 / 2) := by ring
  linarith

/-- Helper: `((N : ℝ) ^ (-c)) → 0` for `c > 0`. -/
lemma tendsto_nat_rpow_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-c)) atTop (nhds 0) := by
  exact (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop

universe u in
private lemma local_step_ineq1 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d w τ β ρ σ A ε : ℝ}
    (hτ0 : 0 < τ) (hwτ : w < τ) (hβ0 : 0 < β) (hβ1 : β < 1) (hβτ : 1 < β * τ)
    (hρ : ρ = τ / (τ - w)) (hσ : σ = β * τ / (β * τ - 1))
    {Y U V' : Finset V} (hY : Y.Nonempty) (hV'Y : V' ⊆ Y)
    {f g : V → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ y, 0 ≤ g y)
    {K Φ : ℝ} (hKpos : 0 < K)
    (hΦeq : Φ = (Y.card : ℝ) ^ (1 - 1 / β) * K ^ τ)
    {q : ℝ} (huq : ∑ i ∈ U, f i ^ ρ ≤ 1 - q)
    (hm0 : 0 < ∑ y ∈ V', g y ^ σ) (hV'ne : V'.Nonempty)
    (hUV_lt : scorePhi G d τ β ρ σ U V' < Real.exp (-(A + ε)) * Φ) :
    (∑ i ∈ U, ∑ y ∈ V', f i * g y * (edgeInd G i y - d) / K) / (∑ y ∈ V', g y ^ σ) ≤
      Real.exp (-(A + ε) / τ) * (1 - q) ^ (1 - w / τ) * (∑ y ∈ V', g y ^ σ) ^ (-(1 / (β * τ))) := by
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hτ0 (sub_pos.mpr hwτ)
  have hσ0 : 0 < σ := by rw [hσ]; exact div_pos (by linarith) (sub_pos.mpr hβτ)
  by_cases hUne : U.Nonempty
  · set u := ∑ i ∈ U, f i ^ ρ
    set m := ∑ y ∈ V', g y ^ σ
    have hu0 : 0 ≤ u := sum_nonneg fun i _ => Real.rpow_nonneg (hf0 i) ρ
    have hbil := bilForm_le_scoreK_mul G d hρ0 hσ0 (X := U) (Y := V') (fun i _ => hf0 i) (fun y _ => hg0 y)
    have hKUV : max (scoreK G d ρ σ U V') 0 ≤ Real.exp (-(A + ε) / τ) * K := by
      simp only [scorePhi, hUne, hV'ne, and_self, ↓reduceIte, hΦeq] at hUV_lt
      have hMp : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos
      have hVcard : (Y.card : ℝ) ^ (1 - 1 / β) ≤ (V'.card : ℝ) ^ (1 - 1 / β) :=
        Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hV'ne.card_pos) (Nat.cast_le.mpr (card_le_card hV'Y))
          (by rw [sub_nonpos, one_le_div hβ0]; exact hβ1.le)
      have hM1p : 0 < (Y.card : ℝ) ^ (1 - 1 / β) := Real.rpow_pos_of_pos hMp _
      have hpow_le : max (scoreK G d ρ σ U V') 0 ^ τ ≤ Real.exp (-(A + ε)) * K ^ τ :=
        le_of_mul_le_mul_left (le_trans (mul_le_mul_of_nonneg_right hVcard (by positivity))
          (by linarith only [hUV_lt])) hM1p
      have hrp := Real.rpow_le_rpow (by positivity) hpow_le (div_nonneg zero_le_one hτ0.le)
      rw [← Real.rpow_mul (le_max_right _ _), mul_one_div_cancel hτ0.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
          ← Real.rpow_mul hKpos.le, mul_one_div_cancel hτ0.ne', Real.rpow_one,
          show -(A + ε) * (1 / τ) = -(A + ε) / τ by ring] at hrp
      exact hrp
    have hW_eq : ∑ i ∈ U, ∑ y ∈ V', f i * g y * (edgeInd G i y - d) / K = bilForm G d U V' f g / K := by
      unfold bilForm; rw [sum_div]; exact sum_congr rfl fun i _ => (sum_div V' _ K).symm
    rw [hW_eq, div_le_iff₀ hm0]
    have h1ρ : 1 / ρ = 1 - w / τ := by rw [hρ]; field_simp
    have h1σ : 1 / σ = 1 - 1 / (β * τ) := by rw [hσ]; field_simp
    have hu_rpow : u ^ (1 / ρ) ≤ (1 - q) ^ (1 - w / τ) := by
      rw [h1ρ]; exact Real.rpow_le_rpow hu0 huq (by rw [sub_nonneg, div_le_one hτ0]; exact hwτ.le)
    have hm_rpow : m ^ (1 / σ) = m ^ (-(1 / (β * τ))) * m := by
      rw [h1σ, show m ^ (-(1 / (β * τ))) * m = m ^ (-(1 / (β * τ))) * m ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hm0, show -(1 / (β * τ)) + 1 = 1 - 1 / (β * τ) by ring]
    have hbil' : bilForm G d U V' f g / K ≤ Real.exp (-(A + ε) / τ) * u ^ (1 / ρ) * m ^ (1 / σ) := by
      rw [div_le_iff₀ hKpos]
      change bilForm G d U V' f g ≤ max (scoreK G d ρ σ U V') 0 * u ^ (1 / ρ) * m ^ (1 / σ) at hbil
      have hstep := mul_le_mul_of_nonneg_right hKUV (mul_nonneg (Real.rpow_nonneg hu0 (1 / ρ)) (Real.rpow_nonneg hm0.le (1 / σ)))
      rw [show max (scoreK G d ρ σ U V') 0 * u ^ (1 / ρ) * m ^ (1 / σ) =
        max (scoreK G d ρ σ U V') 0 * (u ^ (1 / ρ) * m ^ (1 / σ)) by ring] at hbil
      linarith only [hbil, hstep, show Real.exp (-(A + ε) / τ) * K * (u ^ (1 / ρ) * m ^ (1 / σ)) =
        Real.exp (-(A + ε) / τ) * u ^ (1 / ρ) * m ^ (1 / σ) * K by ring]
    calc bilForm G d U V' f g / K
        ≤ Real.exp (-(A + ε) / τ) * u ^ (1 / ρ) * m ^ (1 / σ) := hbil'
      _ ≤ Real.exp (-(A + ε) / τ) * (1 - q) ^ (1 - w / τ) * m ^ (1 / σ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_rpow (by positivity)) (by positivity)
      _ = _ := by rw [hm_rpow]; ring
  · rw [not_nonempty_iff_eq_empty] at hUne; simp [hUne]
    have h1q : 0 ≤ 1 - q := (sum_nonneg fun i _ => Real.rpow_nonneg (hf0 i) ρ).trans huq
    positivity

universe u in
private lemma local_step_ineq2 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d w τ β ρ σ r C ε : ℝ}
    (hτ0 : 0 < τ) (hwτ : w < τ) (hβτ : 1 < β * τ)
    (hρ : ρ = τ / (τ - w)) (hσ : σ = β * τ / (β * τ - 1))
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    {Y P V' : Finset V} (hY : Y.Nonempty) (hV'Y : V' ⊆ Y)
    {f g : V → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∑ y ∈ Y, g y ^ σ = 1)
    {K Φ : ℝ} (hKpos : 0 < K) (hΦeq : Φ = (Y.card : ℝ) ^ (1 - 1 / β) * K ^ τ)
    (hrowP : ∀ i ∈ P, ∑ y ∈ Y, f i * g y * (edgeInd G i y - d) / K = f i ^ ρ)
    (hm0 : 0 < ∑ y ∈ V', g y ^ σ)
    (hPY_lt : scorePhi G d τ β ρ σ P Y < Real.exp (-(C + ε)) * Φ) :
    let q := ∑ i ∈ P, f i ^ ρ
    let m := ∑ y ∈ V', g y ^ σ
    (1 - r) * q + r * ((∑ i ∈ P, ∑ y ∈ V', f i * g y * (edgeInd G i y - d) / K) / m) ≤
      Real.exp (-(C + ε) / τ) * q ^ (1 - w / τ) *
        ((1 - m) * (1 - r) ^ σ + m * ((m + (1 - m) * r) / m) ^ σ) ^ (1 / σ) := by
  dsimp only
  set q := ∑ i ∈ P, f i ^ ρ
  set m := ∑ y ∈ V', g y ^ σ
  set SL := (1 - m) * (1 - r) ^ σ + m * ((m + (1 - m) * r) / m) ^ σ
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hτ0 (sub_pos.mpr hwτ)
  have hσ0 : 0 < σ := by rw [hσ]; exact div_pos (by linarith) (sub_pos.mpr hβτ)
  have hq0 : 0 ≤ q := sum_nonneg fun i _ => Real.rpow_nonneg (hf0 i) ρ
  have hm1 : m ≤ 1 := hg1 ▸ sum_le_sum_of_subset_of_nonneg hV'Y (fun y _ _ => Real.rpow_nonneg (hg0 y) σ)
  have hSL_pos : 0 < SL := by
    have h1 : 0 < (m + (1 - m) * r) / m := div_pos (by nlinarith only [hm0, hm1, hr0]) hm0
    have h2 : 0 ≤ (1 - m) * (1 - r) ^ σ := mul_nonneg (sub_nonneg.mpr hm1) (Real.rpow_nonneg (by linarith only [hr1]) σ)
    linarith only [h2, mul_pos hm0 (Real.rpow_pos_of_pos h1 σ)]
  by_cases hPne : P.Nonempty
  · let L : V → ℝ := fun y => 1 - r + if y ∈ V' then r / m else 0
    have hL0 : ∀ y, 0 ≤ L y := fun y => by dsimp [L]; split_ifs <;> positivity
    have hbil := bilForm_le_scoreK_mul G d hρ0 hσ0 (X := P) (Y := Y) (fun i _ => hf0 i)
      (fun y _ => mul_nonneg (hL0 y) (hg0 y))
    have hKPY : max (scoreK G d ρ σ P Y) 0 ≤ Real.exp (-(C + ε) / τ) * K := by
      simp only [scorePhi, hPne, hY, and_self, ↓reduceIte, hΦeq] at hPY_lt
      have hM1p : 0 < (Y.card : ℝ) ^ (1 - 1 / β) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hY.card_pos) _
      have hpow_le : max (scoreK G d ρ σ P Y) 0 ^ τ ≤ Real.exp (-(C + ε)) * K ^ τ :=
        le_of_mul_le_mul_left (by linarith only [hPY_lt]) hM1p
      have hrp := Real.rpow_le_rpow (by positivity) hpow_le (div_nonneg zero_le_one hτ0.le)
      rw [← Real.rpow_mul (le_max_right _ _), mul_one_div_cancel hτ0.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
          ← Real.rpow_mul hKpos.le, mul_one_div_cancel hτ0.ne', Real.rpow_one,
          show -(C + ε) * (1 / τ) = -(C + ε) / τ by ring] at hrp
      exact hrp
    have hLg_sum : ∑ y ∈ Y, (L y * g y) ^ σ = SL := by
      have hrew : ∑ y ∈ Y, (L y * g y) ^ σ = ∑ y ∈ Y, g y ^ σ * L y ^ σ :=
        sum_congr rfl fun y _ => by rw [Real.mul_rpow (hL0 y) (hg0 y)]; ring
      rw [hrew, ← sum_sdiff hV'Y]
      have h1 : ∑ y ∈ V', g y ^ σ * L y ^ σ = m * ((m + (1 - m) * r) / m) ^ σ := by
        rw [show m = ∑ y ∈ V', g y ^ σ from rfl, sum_mul]
        refine sum_congr rfl fun y hy => ?_
        rw [show L y = (m + (1 - m) * r) / m by simp only [L, hy, ↓reduceIte]; field_simp; ring]
      have h2 : ∑ y ∈ Y \ V', g y ^ σ * L y ^ σ = (1 - m) * (1 - r) ^ σ := by
        have hms : ∑ y ∈ Y \ V', g y ^ σ = 1 - m := by rw [sum_sdiff_eq_sub hV'Y, hg1]
        rw [← hms, sum_mul]; refine sum_congr rfl fun y hy => by simp [L, (mem_sdiff.mp hy).2]
      rw [h1, h2]
    have hbil_lhs : bilForm G d P Y f (fun y => L y * g y) / K =
        (1 - r) * q + r * ((∑ i ∈ P, ∑ y ∈ V', f i * g y * (edgeInd G i y - d) / K) / m) := by
      have hWPY : ∑ i ∈ P, ∑ y ∈ Y, f i * g y * (edgeInd G i y - d) / K = q := sum_congr rfl hrowP
      have hV'f : ∀ i ∈ P, ∑ y ∈ V', f i * g y * (edgeInd G i y - d) / K =
          ∑ y ∈ Y, if y ∈ V' then f i * g y * (edgeInd G i y - d) / K else 0 := fun i _ => by
        rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
        ext y; simp only [mem_filter]; exact ⟨fun hy => ⟨hV'Y hy, hy⟩, fun h => h.2⟩
      rw [← hWPY, sum_congr rfl hV'f, mul_sum, sum_div, mul_sum, ← sum_add_distrib]
      unfold bilForm; rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div, sum_div, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => by dsimp [L]; split_ifs <;> ring
    rw [← hbil_lhs, div_le_iff₀ hKpos]
    rw [hLg_sum, show 1 / ρ = 1 - w / τ by rw [hρ]; field_simp] at hbil
    have hstep := mul_le_mul_of_nonneg_right hKPY (mul_nonneg (Real.rpow_nonneg hq0 (1 - w / τ)) (Real.rpow_nonneg hSL_pos.le (1 / σ)))
    rw [show max (scoreK G d ρ σ P Y) 0 * q ^ (1 - w / τ) * SL ^ (1 / σ) =
      max (scoreK G d ρ σ P Y) 0 * (q ^ (1 - w / τ) * SL ^ (1 / σ)) by ring] at hbil
    linarith only [hbil, hstep, show Real.exp (-(C + ε) / τ) * K * (q ^ (1 - w / τ) * SL ^ (1 / σ)) =
      Real.exp (-(C + ε) / τ) * q ^ (1 - w / τ) * SL ^ (1 / σ) * K by ring]
  · rw [not_nonempty_iff_eq_empty] at hPne; dsimp [q]; rw [hPne]; simp; positivity

private lemma local_step_combine {p w x r A C ε τ β σ q m δ p0 c_err γ0 KL MB CT ψv : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hw : 0 < w)
    (hx0 : 0 ≤ x) (hr0 : 0 ≤ r) (hr1 : r < 1) (hxr : 0 < x + r)
    (hγ0 : γ0 = min (1 / 2) ((x + r) / 4)) (hc : c_err = ε * γ0 / 8) (hc_pos : 0 < c_err)
    (hKL : KL = max |Real.log (1 - r)| (Real.log (2 / p)))
    (hMB : MB = |A + ε| + |C + ε| + 2 * (|Real.log (p / 2)| + |Dp (p / 2) r|) + 4 * c_err + 4)
    (hCT : CT = Real.exp (w + 1) * (MB ^ 2 + 4 * w ^ 2) + 8 * Real.exp 1 + 4 * (MB + 2 * w))
    (hτ4 : 4 ≤ τ) (hτMw : 2 * MB + 4 * w ≤ τ) (hτKL : 4 * KL + 4 ≤ τ)
    (hτCT : 4 * CT / c_err + 1 ≤ τ) (hτRew : 8 * Real.exp 1 * KL ^ 2 / c_err + 1 ≤ τ)
    (hβh : 1 / 2 < β) (hβ1 : β < 1) (hσ : σ = β * τ / (β * τ - 1))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0_ge : p / 2 ≤ p0) (hp0_m : p0 < m) (hm1 : m ≤ 1)
    (hδ0 : 0 ≤ δ) (hδτ : δ * τ < p0 * c_err)
    (hD_le : Dp m r ≤ Dp p r + c_err) (hL_le : -Real.log m ≤ -Real.log p + c_err)
    (hβl : (1 / β - 1) * |Real.log p| < c_err) (hβd : (1 / β - 1) * |Dp p r| < c_err)
    (hEq : Efn p w r A C q ≤ c_err) (hq_ge : x - ψv ≤ q) (hψr : ψv < (x + r) / 4)
    (hcomb : r * (1 - q) + q - r * δ / m ≤
      r * (Real.exp (-(A + ε) / τ) * (1 - q) ^ (1 - w / τ) * m ^ (-(1 / (β * τ)))) +
      Real.exp (-(C + ε) / τ) * q ^ (1 - w / τ) *
        ((1 - m) * (1 - r) ^ σ + m * ((m + (1 - m) * r) / m) ^ σ) ^ (1 / σ)) : False := by
  have hτ0 : 0 < τ := by linarith only [hτ4]
  have hβ0 : 0 < β := by linarith only [hβh]
  have hβτ : 1 < β * τ := by nlinarith only [hβh, hτ4]
  have hp0_pos : 0 < p0 := by linarith only [hp0, hp0_ge]
  have hm0 : 0 < m := by linarith only [hp0_pos, hp0_m]
  have hKL0 : 0 ≤ KL := hKL ▸ le_max_of_le_left (abs_nonneg _)
  have hMB0 : 0 ≤ MB := by rw [hMB]; positivity
  have hCT0 : 0 ≤ CT := by rw [hCT]; positivity
  set SL := (1 - m) * (1 - r) ^ σ + m * ((m + (1 - m) * r) / m) ^ σ
  have hSL_pos : 0 < SL := by
    have h1 : 0 < (m + (1 - m) * r) / m := div_pos (by nlinarith only [hm0, hm1, hr0]) hm0
    have h2 : 0 ≤ (1 - m) * (1 - r) ^ σ := mul_nonneg (sub_nonneg.mpr hm1) (Real.rpow_nonneg (by linarith only [hr1]) σ)
    linarith only [h2, mul_pos hm0 (Real.rpow_pos_of_pos h1 σ)]
  let a := 1 / (β * τ - 1)
  have ha0 : 0 < a := div_pos one_pos (sub_pos.mpr hβτ)
  have ha_le : a ≤ 4 / τ := by dsimp [a]; rw [div_le_div_iff₀ (sub_pos.mpr hβτ) hτ0]; nlinarith only [hβh, hτ4]
  have hσ_eq : σ = 1 + a := by dsimp [a]; rw [hσ]; field_simp; ring
  have hKL2 : |Real.log ((m + (1 - m) * r) / m)| ≤ KL := by
    have hge1 : 1 ≤ (m + (1 - m) * r) / m := (one_le_div hm0).mpr (by nlinarith only [hm1, hr0])
    have hle : (m + (1 - m) * r) / m ≤ 2 / p := by
      calc (m + (1 - m) * r) / m ≤ 1 / m := div_le_div_of_nonneg_right (by nlinarith only [hm1, hr1]) hm0.le
        _ ≤ 1 / (p / 2) := div_le_div_of_nonneg_left zero_le_one (by linarith only [hp0]) (by linarith only [hp0_ge, hp0_m])
        _ = 2 / p := by ring
    rw [abs_of_nonneg (Real.log_nonneg hge1), hKL]
    exact (Real.log_le_log (by linarith only [hge1]) hle).trans (le_max_right _ _)
  have hSL_log := log_reweight_bound (σ := σ) hm0 hm1 hr0 hr1 ha0 hσ_eq
    (hKL ▸ le_max_left _ _) hKL2 (by
      calc a * KL ≤ (4 / τ) * KL := mul_le_mul_of_nonneg_right ha_le hKL0
        _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hτ0]; linarith only [hτKL, hKL0])
  rw [show a / σ = 1 / (β * τ) by dsimp [a]; rw [hσ]; field_simp] at hSL_log
  have hrew_sm : τ * (Real.exp 1 * a ^ 2 * KL ^ 2 / 2) ≤ c_err := by
    have ha2 : a ^ 2 ≤ 16 / τ ^ 2 := by
      have hsq := sq_le_sq' (by linarith only [ha0, div_pos (by norm_num : (0 : ℝ) < 4) hτ0]) ha_le
      calc a ^ 2 ≤ (4 / τ) ^ 2 := hsq
        _ = 16 / τ ^ 2 := by ring
    calc τ * (Real.exp 1 * a ^ 2 * KL ^ 2 / 2)
        ≤ τ * (Real.exp 1 * (16 / τ ^ 2) * KL ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hτ0.le
          have := mul_le_mul_of_nonneg_left ha2 (Real.exp_pos 1).le
          have := mul_le_mul_of_nonneg_right this (sq_nonneg KL); linarith only [this]
      _ = 8 * Real.exp 1 * KL ^ 2 / τ := by field_simp; ring
      _ ≤ c_err := by
          rw [div_le_iff₀ hτ0]
          have := (div_le_iff₀ hc_pos).mp (by linarith only [hτRew] : 8 * Real.exp 1 * KL ^ 2 / c_err ≤ τ)
          linarith only [this]
  have hinv_ge : 1 ≤ 1 / β := (one_le_div hβ0).mpr hβ1.le
  have hinv_le : 1 / β ≤ 2 := (div_le_iff₀ hβ0).mpr (by linarith only [hβh])
  let B1 : ℝ := -(A + ε) + Real.log (1 / p) + 3 * c_err
  let B2 : ℝ := -(C + ε) + Dp p r + 4 * c_err
  have hB1_ge : -(A + ε) / τ + -(1 / (β * τ)) * Real.log m ≤ B1 / τ := by
    have h1 := mul_le_mul_of_nonneg_left hL_le (by linarith only [hinv_ge] : 0 ≤ 1 / β)
    have h2 : (1 / β - 1) * (-Real.log p) ≤ c_err := by
      rw [← abs_of_nonpos (Real.log_nonpos hp0.le hp1.le)]; exact hβl.le
    rw [show -(A + ε) / τ + -(1 / (β * τ)) * Real.log m = (-(A + ε) + (1 / β) * (-Real.log m)) / τ by ring]
    apply div_le_div_of_nonneg_right _ hτ0.le
    dsimp [B1]; rw [show Real.log (1 / p) = -Real.log p by rw [one_div, Real.log_inv]]
    nlinarith only [h1, h2, hinv_le, hc_pos]
  have hB2_ge : -(C + ε) / τ + (1 / σ) * Real.log SL ≤ B2 / τ := by
    have h1 := mul_le_mul_of_nonneg_left hD_le (by linarith only [hinv_ge] : 0 ≤ 1 / β)
    have h2 : (1 / β - 1) * Dp p r ≤ c_err :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith only [hinv_ge])).trans hβd.le
    have h3 : (1 / β) * Dp m r ≤ Dp p r + 3 * c_err := by nlinarith only [h1, h2, hinv_le, hc_pos]
    have h4 : Real.exp 1 * a ^ 2 * KL ^ 2 / 2 ≤ c_err / τ := (le_div_iff₀ hτ0).mpr (by linarith only [hrew_sm])
    have h5 : (1 / β) * Dp m r / τ ≤ (Dp p r + 3 * c_err) / τ := div_le_div_of_nonneg_right h3 hτ0.le
    rw [show 1 / (β * τ) * Dp m r = (1 / β) * Dp m r / τ by ring] at hSL_log
    dsimp [B2]
    linarith only [hSL_log, h4, h5, show (-(C + ε) + Dp p r + 4 * c_err) / τ = -(C + ε) / τ + (Dp p r + 3 * c_err) / τ + c_err / τ by ring]
  have hB1_abs : |B1| ≤ MB := by
    have hl : |Real.log (1 / p)| ≤ |Real.log (p / 2)| := by
      rw [one_div, Real.log_inv, abs_neg, abs_of_nonpos (Real.log_nonpos hp0.le hp1.le),
          abs_of_nonpos (Real.log_nonpos (by linarith only [hp0]) (by linarith only [hp1]))]
      linarith only [Real.log_le_log (by linarith only [hp0] : 0 < p / 2) (by linarith only [hp0] : p / 2 ≤ p)]
    calc |B1| ≤ |-(A + ε) + Real.log (1 / p)| + |3 * c_err| := abs_add_le _ _
      _ ≤ |-(A + ε)| + |Real.log (1 / p)| + |3 * c_err| := by linarith only [abs_add_le (-(A + ε)) (Real.log (1 / p))]
      _ = |A + ε| + |Real.log (1 / p)| + 3 * c_err := by
          rw [abs_neg, abs_of_pos (show 0 < 3 * c_err by linarith only [hc_pos])]
      _ ≤ MB := by rw [hMB]; linarith only [hl, hc_pos, abs_nonneg (C + ε), abs_nonneg (Real.log (p / 2)), abs_nonneg (Dp (p / 2) r)]
  have hB2_abs : |B2| ≤ MB := by
    have hd_nn : 0 ≤ Dp p r := by simpa [Dp] using Dp_antitone_p hp0 hp1.le hr0 hr1
    have hd_le : Dp p r ≤ Dp (p / 2) r := Dp_antitone_p (by linarith only [hp0]) (by linarith only [hp0]) hr0 hr1
    calc |B2| ≤ |-(C + ε) + Dp p r| + |4 * c_err| := abs_add_le _ _
      _ ≤ |-(C + ε)| + |Dp p r| + |4 * c_err| := by linarith only [abs_add_le (-(C + ε)) (Dp p r)]
      _ = |C + ε| + Dp p r + 4 * c_err := by
          rw [abs_neg, abs_of_nonneg hd_nn, abs_of_pos (show 0 < 4 * c_err by linarith only [hc_pos])]
      _ ≤ MB := by
          rw [hMB, abs_of_nonneg (hd_nn.trans hd_le)]
          linarith only [hd_nn, hd_le, abs_nonneg (A + ε), abs_nonneg (Real.log (p / 2))]
  have ht1 := z_exp_taylor (sub_nonneg.mpr hq1) (by linarith only [hq0]) hw hB1_abs (max_le (by linarith only [hτ4]) hτMw)
  have ht2 := z_exp_taylor hq0 hq1 hw hB2_abs (max_le (by linarith only [hτ4]) hτMw)
  rw [← hCT] at ht1 ht2
  have hrhs1 : Real.exp (-(A + ε) / τ) * (1 - q) ^ (1 - w / τ) * m ^ (-(1 / (β * τ))) ≤
      (1 - q) ^ (1 - w / τ) * Real.exp (B1 / τ) := by
    rw [Real.rpow_def_of_pos hm0, show Real.exp (-(A + ε) / τ) * (1 - q) ^ (1 - w / τ) * Real.exp (Real.log m * -(1 / (β * τ))) =
      (1 - q) ^ (1 - w / τ) * Real.exp (-(A + ε) / τ + -(1 / (β * τ)) * Real.log m) by rw [Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB1_ge) (Real.rpow_nonneg (sub_nonneg.mpr hq1) _)
  have hrhs2 : Real.exp (-(C + ε) / τ) * q ^ (1 - w / τ) * SL ^ (1 / σ) ≤
      q ^ (1 - w / τ) * Real.exp (B2 / τ) := by
    rw [Real.rpow_def_of_pos hSL_pos, show Real.exp (-(C + ε) / τ) * q ^ (1 - w / τ) * Real.exp (Real.log SL * (1 / σ)) =
      q ^ (1 - w / τ) * Real.exp (-(C + ε) / τ + (1 / σ) * Real.log SL) by rw [Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB2_ge) (Real.rpow_nonneg hq0 _)
  have h1m := mul_le_mul_of_nonneg_left (hrhs1.trans ht1) hr0
  have h2m := hrhs2.trans ht2
  have hsub : -(r * δ / m) ≤ (r * (1 - q) * (B1 - w * Real.log (1 - q)) + q * (B2 - w * Real.log q)) / τ + 2 * CT / τ ^ 2 := by
    have : r * (CT / τ ^ 2) + CT / τ ^ 2 ≤ 2 * CT / τ ^ 2 := by
      rw [show 2 * CT / τ ^ 2 = 2 * (CT / τ ^ 2) by ring]
      nlinarith only [hr1, show 0 ≤ CT / τ ^ 2 by positivity]
    linarith only [hcomb, h1m, h2m, this, show r * ((1 - q) + (1 - q) * (B1 - w * Real.log (1 - q)) / τ + CT / τ ^ 2) +
      (q + q * (B2 - w * Real.log q) / τ + CT / τ ^ 2) =
      r * (1 - q) + q + (r * (1 - q) * (B1 - w * Real.log (1 - q)) + q * (B2 - w * Real.log q)) / τ +
      (r * (CT / τ ^ 2) + CT / τ ^ 2) by ring]
  have hm := mul_le_mul_of_nonneg_right hsub hτ0.le
  have hid : r * (1 - q) * (B1 - w * Real.log (1 - q)) + q * (B2 - w * Real.log q) ≤
      Efn p w r A C q - (ε - 4 * c_err) * (r * (1 - q) + q) := by
    unfold Efn; dsimp [B1, B2]; nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hq1), hc_pos]
  have h1 : -(r * δ / m) * τ = -(r * (δ * τ) / m) := by ring
  have h2 : ((r * (1 - q) * (B1 - w * Real.log (1 - q)) + q * (B2 - w * Real.log q)) / τ + 2 * CT / τ ^ 2) * τ =
      r * (1 - q) * (B1 - w * Real.log (1 - q)) + q * (B2 - w * Real.log q) + 2 * CT / τ := by field_simp
  have hδterm : r * (δ * τ) / m ≤ c_err := by
    rw [div_le_iff₀ hm0]
    have hmul := mul_le_mul_of_nonneg_right hr1.le (mul_nonneg hδ0 hτ0.le)
    nlinarith only [hmul, hδτ, hp0_m, hc_pos]
  have hCT_lt : 2 * CT / τ < c_err := by
    rw [div_lt_iff₀ hτ0]
    have := (div_le_iff₀ hc_pos).mp (by linarith only [hτCT] : 4 * CT / c_err ≤ τ - 1)
    nlinarith only [this, hCT0, hc_pos]
  have hwt_ge : γ0 ≤ r * (1 - q) + q := by
    rw [hγ0]
    by_cases hqh : 1 / 2 ≤ q
    · exact (min_le_left _ _).trans (by nlinarith only [hr0, hq1, hqh])
    · exact (min_le_right _ _).trans (by nlinarith only [hx0, hr0, hq_ge, hψr, hqh])
  have hγ_le1 : γ0 ≤ 1 := hγ0 ▸ (min_le_left _ _).trans (by norm_num)
  have hγ_pos : 0 < γ0 := hγ0 ▸ lt_min (by norm_num) (by linarith only [hxr])
  have hε_pos : 0 < ε - 4 * c_err := by rw [hc] at *; nlinarith only [hγ_le1, hc_pos, hγ_pos]
  have hmain : (ε - 4 * c_err) * (r * (1 - q) + q) < 4 * c_err := by linarith only [hm, hid, h1, h2, hEq, hδterm, hCT_lt, hc_pos]
  have hmain2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwt_ge hε_pos.le) hmain
  rw [hc] at *; nlinarith only [hmain2, hγ_le1, hγ_pos, hc_pos]

universe u in
/-- Lemma `ub-local`: one deterministic vertex-removal step preserving score up to `exp(-A-ε)` or `exp(-C-ε)`. -/
lemma local_step_phi {p w x r A C κ ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hw : 0 < w)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hxr : 0 < x + r)
    (hE : ∀ q ∈ Set.Icc x 1, Efn p w r A C q ≤ 0)
    (hκ : 0 < κ) (hε : 0 < ε)
    {ξ ψ : ℕ → ℝ} (hξ : Tendsto ξ atTop (nhds 0)) (hψ : Tendsto ψ atTop (nhds 0)) :
    ∀ᶠ N : ℕ in atTop,
      let τ : ℝ := (N : ℝ) ^ (1 / 2 : ℝ)
      let β : ℝ := 1 - (N : ℝ) ^ (-(1 / 8 : ℝ))
      let d : ℝ := p - ξ N - (N : ℝ) ^ (-(1 / 8 : ℝ))
      let ρ : ℝ := τ / (τ - w)
      let σ : ℝ := β * τ / (β * τ - 1)
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {X Y : Finset V}, X.Nonempty → Y.Nonempty →
        IsMaxPair G d τ β ρ σ X Y →
        ∀ {f g : V → ℝ}, f ∈ LpSphere X ρ → g ∈ LpSphere Y σ →
          bilForm G d X Y f g = scoreK G d ρ σ X Y →
          0 < scoreK G d ρ σ X Y →
          (∀ i ∈ X, 0 < f i) → (∀ y ∈ Y, 0 < g y) →
          ((Y.card : ℝ) / scorePhi G d τ β ρ σ X Y) ^ (1 / w) ≤ Real.exp (-κ * (N : ℝ)) →
          ∀ v ∈ X, x - ψ N ≤ ∑ i ∈ (X.erase v).filter (fun j => ¬ G.Adj v j), f i ^ ρ →
            Real.exp (-(A + ε)) * scorePhi G d τ β ρ σ X Y ≤
              scorePhi G d τ β ρ σ (X.filter (G.Adj v)) (Y.filter (G.Adj v)) ∨
            Real.exp (-(C + ε)) * scorePhi G d τ β ρ σ X Y ≤
              scorePhi G d τ β ρ σ ((X.erase v).filter (fun j => ¬ G.Adj v j)) Y := by
  let γ0 : ℝ := min (1 / 2) ((x + r) / 4)
  have hγ0 : 0 < γ0 := lt_min (by norm_num) (by linarith)
  let c_err : ℝ := ε * γ0 / 8
  have hc_err : 0 < c_err := by positivity
  -- Uniform continuity margin for Efn on [0, 1]
  have huc := Metric.uniformContinuousOn_iff.mp (Efn_uniformContinuousOn p w r A C) c_err hc_err
  obtain ⟨δE, hδE, hE_mod⟩ := huc
  -- Lower margin for Dp(m, r) and log(1/m)
  have hDp_cont : ContinuousAt (fun t => Dp t r) p := by
    unfold Dp
    have hc1 : ContinuousAt (fun t => t + (1 - t) * r) p :=
      continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
    have hdiv : ContinuousAt (fun t => (t + (1 - t) * r) / t) p := hc1.div continuousAt_id hp0.ne'
    have hlog : ContinuousAt (fun t => Real.log ((t + (1 - t) * r) / t)) p :=
      hdiv.log (div_pos (by nlinarith) hp0).ne'
    have hc2 : ContinuousAt (fun t => (1 - t) * (1 - r) * Real.log (1 - r)) p :=
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).mul continuousAt_const
    exact (hc1.mul hlog).add hc2
  obtain ⟨δD, hδD, hD_mod⟩ := Metric.continuousAt_iff.mp hDp_cont c_err hc_err
  have hlog_cont : ContinuousAt (fun t => -Real.log t) p :=
    (Real.continuousAt_log hp0.ne').neg
  obtain ⟨δL, hδL, hL_mod⟩ := Metric.continuousAt_iff.mp hlog_cont c_err hc_err
  let δp : ℝ := min (p / 2) (min δD δL)
  have hδp : 0 < δp := lt_min (by linarith) (lt_min hδD hδL)
  let p0 : ℝ := p - δp
  have hp0_ge : p / 2 ≤ p0 := by dsimp [p0, δp]; linarith [min_le_left (p / 2) (min δD δL)]
  have hp0_pos : 0 < p0 := by linarith
  have hp0_lt : p0 < p := by dsimp [p0]; linarith
  -- Asymptotic parameters
  let τf : ℕ → ℝ := fun N => (N : ℝ) ^ (1 / 2 : ℝ)
  let ef : ℕ → ℝ := fun N => (N : ℝ) ^ (-(1 / 8 : ℝ))
  let βf : ℕ → ℝ := fun N => 1 - ef N
  let df : ℕ → ℝ := fun N => p - ξ N - ef N
  have hτ_top : Tendsto τf atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have he_0 : Tendsto ef atTop (nhds 0) := tendsto_nat_rpow_neg (by norm_num)
  have hβ_1 : Tendsto βf atTop (nhds 1) := by simpa [βf] using tendsto_const_nhds.sub he_0
  have hd_p : Tendsto df atTop (nhds p) := by
    simpa [df] using (tendsto_const_nhds.sub hξ).sub he_0
  have hη_0 : Tendsto (fun N => 1 / (βf N * τf N)) atTop (nhds 0) := by
    have : Tendsto (fun N => βf N * τf N) atTop atTop :=
      Tendsto.pos_mul_atTop one_pos hβ_1 hτ_top
    exact tendsto_const_nhds.div_atTop this
  have hη_over_e : Tendsto (fun N => 1 / (βf N * τf N) / (1 - Real.exp (-ef N))) atTop (nhds 0) := by
    have h1 : Tendsto (fun N => (2 : ℝ) / (βf N * (N : ℝ) ^ (3 / 8 : ℝ))) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop (Tendsto.pos_mul_atTop one_pos hβ_1 ?_)
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop
    have hle : ∀ᶠ N : ℕ in atTop,
        0 ≤ 1 / (βf N * τf N) / (1 - Real.exp (-ef N)) ∧
        1 / (βf N * τf N) / (1 - Real.exp (-ef N)) ≤ 2 / (βf N * (N : ℝ) ^ (3 / 8 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 256, hβ_1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN hβ
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hep : 0 < ef N := Real.rpow_pos_of_pos hNp _
      have he1 : ef N ≤ 1 / 2 := by
        dsimp [ef]; rw [Real.rpow_neg hNp.le, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hNp _) two_pos]
        have : (2 : ℝ) ^ (8 : ℝ) ≤ (N : ℝ) := by norm_num; exact_mod_cast hN
        have h8 := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.rpow_mul (by norm_num), show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h8
        linarith only [h8]
      have hexp_ge : ef N / 2 ≤ 1 - Real.exp (-ef N) := by
        have h0 : 1 + ef N + (ef N) ^ 2 / 2 ≤ Real.exp (ef N) := by
          simpa [Finset.sum_range_succ, Nat.factorial, add_assoc] using Real.sum_le_exp_of_nonneg hep.le 3
        have : Real.exp (-ef N) ≤ 1 - ef N / 2 := by
          rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
          nlinarith [sq_nonneg (ef N)]
        linarith
      have hdenp : 0 < 1 - Real.exp (-ef N) := by linarith
      have hτp : 0 < τf N := Real.rpow_pos_of_pos hNp _
      refine ⟨by positivity, ?_⟩
      have hprod : τf N * ef N = (N : ℝ) ^ (3 / 8 : ℝ) := by
        dsimp [τf, ef]; rw [← Real.rpow_add hNp]; norm_num
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : βf N * τf N * (ef N / 2) = βf N * (N : ℝ) ^ (3 / 8 : ℝ) / 2 := by rw [← hprod]; ring
      nlinarith [show 0 < βf N * τf N by positivity]
    exact squeeze_zero' (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2) h1
  let tbar_f : ℕ → ℝ := fun N => df N * (1 - 1 / (βf N * τf N) / (1 - Real.exp (-ef N)))
  have htbar_p : Tendsto tbar_f atTop (nhds p) := by
    simpa [tbar_f] using hd_p.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hη_over_e)
  have htbar_pow : Tendsto (fun N => tbar_f N ^ (1 / (1 - 1 / (βf N * τf N)))) atTop (nhds p) := by
    have hexp : Tendsto (fun N => 1 / (1 - 1 / (βf N * τf N))) atTop (nhds 1) := by
      have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).sub hη_0).inv₀ (by norm_num)
      simp only [sub_zero, inv_one] at hinv
      simpa [one_div] using hinv
    simpa using htbar_p.rpow hexp (Or.inl hp0.ne')
  -- Constants for Taylor & reweight bounds
  let KL : ℝ := max |Real.log (1 - r)| (Real.log (2 / p))
  have hKL0 : 0 ≤ KL := le_max_of_le_left (abs_nonneg _)
  let MB : ℝ := |A + ε| + |C + ε| + 2 * (|Real.log (p / 2)| + |Dp (p / 2) r|) + 4 * c_err + 4
  have hMB0 : 0 ≤ MB := by positivity
  let CT : ℝ := Real.exp (w + 1) * (MB ^ 2 + 4 * w ^ 2) + 8 * Real.exp 1 + 4 * (MB + 2 * w)
  have hCT0 : 0 ≤ CT := by positivity
  have hδτ_0 : Tendsto (fun N : ℕ => Real.exp (-κ * (N : ℝ)) * τf N) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => 2 / (κ ^ 2 * (N : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (sq_pos_of_pos hκ))
    refine squeeze_zero (fun N => by positivity) ?_ h1
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp [τf]
    have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hτle : τf N ≤ N := by
      dsimp [τf]; conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hge : 1 + κ * N + (κ * N) ^ 2 / 2 ≤ Real.exp (κ * N) := by
      simpa [Finset.sum_range_succ, Nat.factorial, add_assoc] using Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ κ * (N : ℝ)) 3
    rw [show -κ * (N : ℝ) = -(κ * N) by ring, Real.exp_neg, ← div_eq_inv_mul, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hsq : κ ^ 2 * (N : ℝ) ^ 2 ≤ 2 * Real.exp (κ * N) := by nlinarith only [hge, hκ, hNp]
    have hmul := mul_le_mul_of_nonneg_right hτle (by positivity : 0 ≤ κ ^ 2 * (N : ℝ))
    linarith only [hsq, hmul, show (N : ℝ) * (κ ^ 2 * (N : ℝ)) = κ ^ 2 * (N : ℝ) ^ 2 by ring]
  have h1β_tend : Tendsto (fun N => 1 / βf N - 1) atTop (nhds 0) := by
    simp_rw [one_div]; simpa using (hβ_1.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hβ_inv_log : Tendsto (fun N => (1 / βf N - 1) * |Real.log p|) atTop (nhds 0) := by
    simpa using h1β_tend.mul_const |Real.log p|
  have hβ_inv_Dp : Tendsto (fun N => (1 / βf N - 1) * |Dp p r|) atTop (nhds 0) := by
    simpa using h1β_tend.mul_const |Dp p r|
  filter_upwards [
    eventually_ge_atTop 2,
    hτ_top.eventually_ge_atTop (max (max 4 (2 * MB + 4 * w)) (max (2 * w + 2) (max (4 * KL + 4) (max (4 * CT / c_err + 1) (8 * Real.exp 1 * KL ^ 2 / c_err + 1))))),
    hβ_1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hd_p.eventually (Ioi_mem_nhds (by linarith : p / 2 < p)),
    hd_p.eventually (Iio_mem_nhds (show p < (p + 1) / 2 by linarith)),
    hη_over_e.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    htbar_pow.eventually (Ioi_mem_nhds hp0_lt),
    hψ.eventually (Metric.ball_mem_nhds 0 (lt_min hδE (by linarith : 0 < (x + r) / 4))),
    hδτ_0.eventually (Iio_mem_nhds (by positivity : 0 < p0 * c_err)),
    hβ_inv_log.eventually (Iio_mem_nhds hc_err),
    hβ_inv_Dp.eventually (Iio_mem_nhds hc_err)
  ] with N hN2 hτ_big hβ_half hd_lo hd_hi hηe_half htp hψ_sm hδτ_sm hβl hβd
  dsimp only
  set τ := τf N
  set β := βf N
  set d := df N
  set ρ := τ / (τ - w)
  set σ := β * τ / (β * τ - 1)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ4 : 4 ≤ τ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hτ_big)
  have hτ0 : 0 < τ := by linarith only [hτ4]
  have hτMw : 2 * MB + 4 * w ≤ τ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hτ_big)
  have hwτ : w < τ := by linarith only [le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hτ_big), hw]
  have hτKL : 4 * KL + 4 ≤ τ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hτ_big))
  have hτCT : 4 * CT / c_err + 1 ≤ τ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hτ_big)))
  have hτRew : 8 * Real.exp 1 * KL ^ 2 / c_err + 1 ≤ τ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hτ_big)))
  have hβ0 : 0 < β := by linarith only [hβ_half]
  have hβ1 : β < 1 := by dsimp [β, βf, ef]; linarith only [Real.rpow_pos_of_pos hNp (-(1 / 8 : ℝ))]
  have hβτ : 1 < β * τ := by nlinarith only [hβ_half, hτ4]
  have hd0 : 0 < d := by linarith only [hd_lo, hp0]
  have hd1 : d ≤ 1 := by linarith only [hd_hi, hp1]
  have hρ1 : 1 < ρ := by dsimp [ρ]; rw [one_lt_div (sub_pos.mpr hwτ)]; linarith only [hw]
  have hσ1 : 1 < σ := by dsimp [σ]; rw [one_lt_div (sub_pos.mpr hβτ)]; norm_num
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have hσ0 : 0 < σ := by linarith only [hσ1]
  have hgap : 0 < 1 - 1 / (β * τ) * (1 / (1 - Real.exp (-(1 - β)))) := by
    have h1 : 1 - β = ef N := by dsimp [β, βf]; ring
    rw [h1, mul_one_div]; linarith only [hηe_half]
  clear hτ_top he_0 hβ_1 hd_p hη_0 hη_over_e htbar_p htbar_pow hδτ_0 h1β_tend hβ_inv_log hβ_inv_Dp hDp_cont hlog_cont hξ hψ hτ_big
  intro V _ _ G _ X Y hX hY hmax f g hf hg hKeq hKpos hfpos hgpos hδ_le v hv hq_ge
  obtain ⟨hrow, hcol, h_i, _, h_iii⟩ :=
    maximal_pair_weights G hd0 hd1 hw hτ0 hwτ hβ0 hβ1 hβτ rfl rfl hgap hX hY hmax hf hg hKeq hKpos hfpos hgpos
  set K := scoreK G d ρ σ X Y
  set Φ := scorePhi G d τ β ρ σ X Y
  set M : ℝ := (Y.card : ℝ)
  set δ := (M / Φ) ^ (1 / w)
  let α : V → ℝ := fun i => f i ^ ρ
  let ν : V → ℝ := fun y => g y ^ σ
  let W : V → V → ℝ := fun i y => f i * g y * (edgeInd G i y - d) / K
  let U := X.filter (G.Adj v)
  let V' := Y.filter (G.Adj v)
  let P := (X.erase v).filter (fun j => ¬ G.Adj v j)
  set u := ∑ i ∈ U, α i
  set q := ∑ i ∈ P, α i
  set m := ∑ y ∈ V', ν y
  have hMp : 0 < M := Nat.cast_pos.mpr hY.card_pos
  have hΦeq : Φ = M ^ (1 - 1 / β) * K ^ τ := by
    simp [Φ, scorePhi, hX, hY, K, M, max_eq_left hKpos.le]
  have hΦp : 0 < Φ := by rw [hΦeq]; positivity
  have hm_ge_p0 : p0 ≤ m := by
    have h1 := h_iii v hv
    have h1β : 1 - β = ef N := by dsimp [β, βf]; ring
    dsimp only at h1; rw [h1β] at h1
    have htp' : p0 < tbar_f N ^ (1 / (1 - 1 / (β * τ))) := htp
    exact htp'.le.trans (by simpa [tbar_f] using h1)
  have hm0 : 0 < m := lt_of_lt_of_le hp0_pos hm_ge_p0
  have hm1 : m ≤ 1 := hg.2.2 ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => Real.rpow_nonneg (hg.1 y) σ)
  have hV'ne : V'.Nonempty := by
    by_contra he; rw [not_nonempty_iff_eq_empty] at he; simp [m, he] at hm0
  have hu0 : 0 ≤ u := sum_nonneg fun i _ => Real.rpow_nonneg (hf.1 i) ρ
  have hq0 : 0 ≤ q := sum_nonneg fun i _ => Real.rpow_nonneg (hf.1 i) ρ
  have hdisj_UP : Disjoint U P := disjoint_left.mpr fun i hiU hiP =>
    (mem_filter.mp hiP).2 (mem_filter.mp hiU).2
  have hv_notU : v ∉ U := fun h => G.ne_of_adj (mem_filter.mp h).2 rfl
  have hv_notP : v ∉ P := fun h => notMem_erase v X (mem_of_mem_filter v h)
  have hX_part : U ∪ P ∪ {v} = X := by
    ext i; simp only [U, P, mem_union, mem_filter, mem_erase, mem_singleton]
    constructor
    · rintro ((⟨hi, _⟩ | ⟨⟨_, hi⟩, _⟩) | rfl); exact hi; exact hi; exact hv
    · intro hi; by_cases hiv : i = v
      · exact Or.inr hiv
      · by_cases ha : G.Adj v i
        · exact Or.inl (Or.inl ⟨hi, ha⟩)
        · exact Or.inl (Or.inr ⟨⟨hiv, hi⟩, ha⟩)
  have huq_le : u + q ≤ 1 := by
    have h1 : u + q = ∑ i ∈ U ∪ P, α i := (sum_union hdisj_UP).symm
    have hsub : U ∪ P ⊆ X := by rw [← hX_part]; exact subset_union_left
    exact h1 ▸ hf.2.2 ▸ sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Real.rpow_nonneg (hf.1 i) ρ)
  have hq1 : q ≤ 1 := by linarith
  by_contra hboth; push Not at hboth
  obtain ⟨hUV_lt, hPY_lt⟩ := hboth
  have hm_lt : p0 < m := htp.trans_le (by
    have h1 := h_iii v hv; have h1β : 1 - β = ef N := by dsimp [β, βf]; ring
    dsimp only at h1; rw [h1β] at h1; simpa [tbar_f] using h1)
  have hineq1 := local_step_ineq1 G hτ0 hwτ hβ0 hβ1 hβτ rfl rfl hY (filter_subset _ _)
    hf.1 hg.1 hKpos hΦeq (q := q) (by linarith only [huq_le]) hm0 hV'ne hUV_lt
  have hineq2 := local_step_ineq2 G hτ0 hwτ hβτ rfl rfl hr0 hr1 hY (filter_subset _ _)
    hf.1 hg.1 hg.2.2 hKpos hΦeq (fun i hi => hrow i (mem_of_mem_erase (mem_of_mem_filter i hi))) hm0 hPY_lt
  have hW_sum : m - δ ≤ ∑ i ∈ U, ∑ y ∈ V', W i y + ∑ i ∈ P, ∑ y ∈ V', W i y := by
    have hall : ∑ i ∈ X, ∑ y ∈ V', W i y = m := by
      rw [sum_comm]; exact sum_congr rfl fun y hy => hcol y (mem_of_mem_filter y hy)
    have hsplit : ∑ i ∈ X, ∑ y ∈ V', W i y =
        (∑ i ∈ U, ∑ y ∈ V', W i y) + (∑ i ∈ P, ∑ y ∈ V', W i y) + ∑ y ∈ V', W v y := by
      rw [← hX_part, sum_union (disjoint_singleton_right.mpr (by simp [hv_notU, hv_notP])),
          sum_union hdisj_UP, sum_singleton]
    have hv_abs : |∑ y ∈ V', W v y| ≤ δ :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans (h_i v hv).2)
    linarith only [hall, hsplit, (abs_le.mp hv_abs).2]
  have hcomb : r * (1 - q) + q - r * δ / m ≤
      r * (Real.exp (-(A + ε) / τ) * (1 - q) ^ (1 - w / τ) * m ^ (-(1 / (β * τ)))) +
      Real.exp (-(C + ε) / τ) * q ^ (1 - w / τ) *
        ((1 - m) * (1 - r) ^ σ + m * ((m + (1 - m) * r) / m) ^ σ) ^ (1 / σ) := by
    change (∑ i ∈ U, ∑ y ∈ V', W i y) / m ≤
      Real.exp (-(A + ε) / τ) * (1 - q) ^ (1 - w / τ) * m ^ (-(1 / (β * τ))) at hineq1
    change (1 - r) * q + r * ((∑ i ∈ P, ∑ y ∈ V', W i y) / m) ≤
      Real.exp (-(C + ε) / τ) * q ^ (1 - w / τ) *
        ((1 - m) * (1 - r) ^ σ + m * ((m + (1 - m) * r) / m) ^ σ) ^ (1 / σ) at hineq2
    have h1 := mul_le_mul_of_nonneg_left hineq1 hr0
    have hsum_div : r * (1 - δ / m) ≤ r * ((∑ i ∈ U, ∑ y ∈ V', W i y) / m) + r * ((∑ i ∈ P, ∑ y ∈ V', W i y) / m) := by
      rw [← mul_add, ← add_div, show 1 - δ / m = (m - δ) / m by field_simp]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hW_sum hm0.le) hr0
    linarith only [h1, hineq2, hsum_div, show r * (1 - q) + q - r * δ / m = r * (1 - δ / m) + (1 - r) * q by ring]
  let m' := min m p
  have hm'_pos : 0 < m' := lt_min hm0 hp0
  have hm'_dist : dist m' p < δp := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith only [min_le_right m p])]
    have : p0 < m' := lt_min hm_lt hp0_lt; dsimp [p0] at this; linarith only [this]
  have hD_le : Dp m r ≤ Dp p r + c_err := by
    have h1 := Dp_antitone_p hm'_pos (min_le_left m p) hr0 hr1
    have h2 := hD_mod (lt_of_lt_of_le hm'_dist ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq] at h2; linarith only [h1, (abs_le.mp h2.le).2]
  have hL_le : -Real.log m ≤ -Real.log p + c_err := by
    have h1 := Real.log_le_log hm'_pos (min_le_left m p)
    have h2 := hL_mod (lt_of_lt_of_le hm'_dist ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at h2; linarith only [h1, (abs_le.mp h2.le).2]
  have hψ_abs : |ψ N| < min δE ((x + r) / 4) := by simpa [Metric.mem_ball, Real.dist_eq] using hψ_sm
  have hEq : Efn p w r A C q ≤ c_err := by
    by_cases hqx : x ≤ q
    · exact (hE q ⟨hqx, hq1⟩).trans hc_err.le
    · push Not at hqx
      have hdqx : dist q x < δE := by
        rw [Real.dist_eq, abs_of_neg (by linarith only [hqx])]
        linarith only [hq_ge, (abs_lt.mp (lt_of_lt_of_le hψ_abs (min_le_left _ _))).2]
      have hmod := hE_mod q ⟨hq0, hq1⟩ x ⟨hx0, hx1.le⟩ hdqx
      rw [Real.dist_eq] at hmod; linarith only [(abs_le.mp hmod.le).2, hE x ⟨le_rfl, hx1.le⟩]
  exact local_step_combine hp0 hp1 hw hx0 hr0 hr1 hxr rfl rfl hc_err rfl rfl rfl
    hτ4 hτMw hτKL hτCT hτRew hβ_half hβ1 rfl hq0 hq1 hp0_ge hm_lt hm1
    (Real.rpow_nonneg (div_nonneg hMp.le hΦp.le) _)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδ_le hτ0.le) hδτ_sm)
    hD_le hL_le hβl hβd hEq hq_ge (abs_lt.mp (lt_of_lt_of_le hψ_abs (min_le_right _ _))).2 hcomb

end C17a
