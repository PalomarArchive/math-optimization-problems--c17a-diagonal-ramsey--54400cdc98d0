module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace C17a

/-- KL-like divergence term `D_p(r)` appearing in the column-reweighted step. -/
noncomputable def Dp (p r : ℝ) : ℝ :=
  (p + (1 - p) * r) * Real.log ((p + (1 - p) * r) / p) +
    (1 - p) * (1 - r) * Real.log (1 - r)

/-- Continuous local balance function `E(q)` on `[0, 1]`. -/
noncomputable def Efn (p w r A C q : ℝ) : ℝ :=
  r * (1 - q) * (Real.log (1 / p) - A - w * Real.log (1 - q)) +
    q * (Dp p r - C - w * Real.log q)

lemma Dp_zero (p : ℝ) (hp : 0 < p) : Dp p 0 = 0 := by
  simp [Dp, div_self hp.ne']

lemma Dp_antitone_p {p m r : ℝ} (hp : 0 < p) (hpm : p ≤ m) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Dp m r ≤ Dp p r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  -- Show f(t) = Dp t r has f'(t) ≤ 0 on [p, m]
  have hderiv : ∀ t ∈ Set.Icc p m,
      HasDerivAt (fun t => Dp t r)
        ((1 - r) * Real.log ((t + (1 - t) * r) / t) - r / t * (1 - r) -
          (1 - r) * Real.log (1 - r) +
          (t + (1 - t) * r) * (-r / (t * (t + (1 - t) * r))) + r / t * (1 - r)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hp ht.1
    have hv0 : 0 < t + (1 - t) * r := by nlinarith
    have hnum : HasDerivAt (fun x => x + (1 - x) * r) (1 - r) t := by
      have h := (hasDerivAt_id t).add (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const r)
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp) |>.congr_deriv ?_
      ring
    have hdiv : HasDerivAt (fun x => (x + (1 - x) * r) / x) (-r / t ^ 2) t := by
      have h := hnum.div (hasDerivAt_id t) ht0.ne'
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by rfl) |>.congr_deriv ?_
      change ((1 - r) * t - (t + (1 - t) * r) * 1) / t ^ 2 = -r / t ^ 2
      ring
    have hlog : HasDerivAt (fun x => Real.log ((x + (1 - x) * r) / x))
        ((-r / t ^ 2) / ((t + (1 - t) * r) / t)) t :=
      hdiv.log (div_pos hv0 ht0).ne'
    have h1 := hnum.mul hlog
    have h2 : HasDerivAt (fun x => (1 - x) * (1 - r) * Real.log (1 - r))
        (-(1 - r) * Real.log (1 - r)) t := by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (1 - r)).mul_const (Real.log (1 - r))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp) |>.congr_deriv ?_
      ring
    refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [Dp]) |>.congr_deriv ?_
    field_simp; ring
  have hanti : AntitoneOn (fun t => Dp t r) (Set.Icc p m) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc p m)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htI : t ∈ Set.Icc p m := ⟨ht.1.le, ht.2.le⟩
      have ht0 : 0 < t := lt_of_lt_of_le hp htI.1
      have hv0 : 0 < t + (1 - t) * r := by nlinarith
      rw [(hderiv t htI).deriv]
      have hsimp : (1 - r) * Real.log ((t + (1 - t) * r) / t) - r / t * (1 - r) -
          (1 - r) * Real.log (1 - r) +
          (t + (1 - t) * r) * (-r / (t * (t + (1 - t) * r))) + r / t * (1 - r) =
          (1 - r) * Real.log ((t + (1 - t) * r) / (t * (1 - r))) - r / t := by
        rw [show (t + (1 - t) * r) / (t * (1 - r)) = ((t + (1 - t) * r) / t) / (1 - r) by rw [div_div]]
        rw [Real.log_div (div_pos hv0 ht0).ne' h1r.ne']
        have hmul : (t + (1 - t) * r) * (-r / (t * (t + (1 - t) * r))) = -r / t := by
          field_simp
        rw [hmul]; ring
      rw [hsimp]
      have harg : (t + (1 - t) * r) / (t * (1 - r)) = 1 + r / (t * (1 - r)) := by
        field_simp; ring
      rw [harg]
      have hpos : 0 < 1 + r / (t * (1 - r)) := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      have : (1 - r) * (r / (t * (1 - r))) = r / t := by field_simp
      nlinarith
  exact hanti ⟨le_rfl, hpm⟩ ⟨hpm, le_rfl⟩ hpm

/-- Helper: strict log upper bound `log (1 + u) ≤ u - u^2 / 2 + u^3 / 3` for `u ≥ 0`. -/
lemma log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let g : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have hd : ∀ x ∈ Set.Icc 0 u, HasDerivAt g (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3) (1 - x + x ^ 2) x := by
      have a := hasDerivAt_id x
      have b := (hasDerivAt_pow 2 x).div_const 2
      have c := (hasDerivAt_pow 3 x).div_const 3
      refine ((a.sub b).add c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by dsimp) |>.congr_deriv ?_
      norm_num
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have h := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hx1.ne'
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by rfl) |>.congr_deriv ?_
      change (0 + 1) / (1 + x) = 1 / (1 + x)
      ring
    refine (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [g]) |>.congr_deriv ?_
    field_simp; ring
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hx0 : 0 ≤ x := hx.1.le
      have : 0 < 1 + x := by linarith
      positivity
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  simp [g] at h0
  linarith

/-- Helper: log lower bound `u - u^2 / 2 + u^3 / 3 - u^4 / 4 ≤ log (1 + u)` for `u ≥ 0`. -/
lemma log_one_add_ge_quartic {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
  have hd : ∀ x ∈ Set.Icc 0 u, HasDerivAt g (x ^ 4 / (1 + x)) x := by
    intro x hx
    have hx1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
        (1 - x + x ^ 2 - x ^ 3) x := by
      have a := hasDerivAt_id x
      have b := (hasDerivAt_pow 2 x).div_const 2
      have c := (hasDerivAt_pow 3 x).div_const 3
      have d := (hasDerivAt_pow 4 x).div_const 4
      refine (((a.sub b).add c).sub d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by dsimp) |>.congr_deriv ?_
      norm_num
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have h := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hx1.ne'
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by rfl) |>.congr_deriv ?_
      change (0 + 1) / (1 + x) = 1 / (1 + x)
      ring
    refine (h2.sub h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [g]) |>.congr_deriv ?_
    field_simp; ring
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv]
      have : 0 < 1 + x := by linarith [hx.1]
      positivity
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  simp [g] at h0
  linarith

/-- Scalar sufficiency for `Efn ≤ 0` on `[s, 1]` (or `[0, 1]` when `r*z = w*(1-s)*(1-r)`). -/
lemma Efn_nonpos_of_scalar {p w r A C s z q : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr0 : 0 ≤ r) (hw : 0 < w)
    (hA : Real.log (1 / p) + w * Real.log (1 / (1 - s)) + s / (1 - s) * z ≤ A)
    (hC : Dp p r + w * Real.log (1 / s) - r * z ≤ C)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hslope : (q - s) * (r * z / (1 - s) - w * (1 - r)) ≤ 0) :
    Efn p w r A C q ≤ 0 := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  let At := Real.log (1 / p) + w * Real.log (1 / (1 - s)) + s / (1 - s) * z
  let Ct := Dp p r + w * Real.log (1 / s) - r * z
  have hmono : Efn p w r A C q ≤ Efn p w r At Ct q := by
    simp only [Efn]
    have h1 : 0 ≤ r * (1 - q) := mul_nonneg hr0 (sub_nonneg.mpr hq1)
    nlinarith
  refine hmono.trans ?_
  -- Using elementary log inequality: -x * log(x / s) ≤ s - x (since log(s/x) ≤ s/x - 1)
  have hlog1 : ∀ x : ℝ, 0 ≤ x → -x * Real.log x ≤ -x * Real.log s + (s - x) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx0
    · simp; linarith
    · have h := Real.log_le_sub_one_of_pos (div_pos hs0 hx0)
      rw [Real.log_div hs0.ne' hx0.ne'] at h
      have := mul_le_mul_of_nonneg_left h hx0.le
      have hxmul : x * (s / x - 1) = s - x := by field_simp
      linarith
  have hlog2 : ∀ x : ℝ, 0 ≤ x → -x * Real.log x ≤ -x * Real.log (1 - s) + ((1 - s) - x) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx0
    · simp; linarith
    · have h := Real.log_le_sub_one_of_pos (div_pos h1s hx0)
      rw [Real.log_div h1s.ne' hx0.ne'] at h
      have := mul_le_mul_of_nonneg_left h hx0.le
      have hxmul : x * ((1 - s) / x - 1) = (1 - s) - x := by field_simp
      linarith
  have e1 := hlog1 q hq0
  have e2 := hlog2 (1 - q) (sub_nonneg.mpr hq1)
  simp only [Efn, At, Ct, one_div, Real.log_inv]
  have hid :
      r * (1 - q) * (-Real.log p - (-Real.log p + w * -Real.log (1 - s) + s / (1 - s) * z)) +
        q * (Dp p r - (Dp p r + w * -Real.log s - r * z)) +
        r * w * (-(1 - q) * Real.log (1 - s) + ((1 - s) - (1 - q))) +
        w * (-q * Real.log s + (s - q)) =
      (q - s) * (r * z / (1 - s) - w * (1 - r)) := by
    field_simp; ring
  have hrew :
      r * (1 - q) * (-Real.log p - (-Real.log p + w * -Real.log (1 - s) + s / (1 - s) * z) - w * Real.log (1 - q)) +
        q * (Dp p r - (Dp p r + w * -Real.log s - r * z) - w * Real.log q) =
      r * (1 - q) * (-Real.log p - (-Real.log p + w * -Real.log (1 - s) + s / (1 - s) * z)) +
        q * (Dp p r - (Dp p r + w * -Real.log s - r * z)) +
        r * w * (-(1 - q) * Real.log (1 - q)) +
        w * (-q * Real.log q) := by ring
  rw [hrew]
  have hrw : 0 ≤ r * w := mul_nonneg hr0 hw.le
  nlinarith

lemma Efn_nonpos_Icc {p w r A C s z q : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr0 : 0 ≤ r) (hw : 0 < w)
    (hA : Real.log (1 / p) + w * Real.log (1 / (1 - s)) + s / (1 - s) * z ≤ A)
    (hC : Dp p r + w * Real.log (1 / s) - r * z ≤ C)
    (hsq : s ≤ q) (hq1 : q ≤ 1) (hrz : r * z ≤ w * (1 - s) * (1 - r)) :
    Efn p w r A C q ≤ 0 := by
  apply Efn_nonpos_of_scalar hs0 hs1 hr0 hw hA hC (hs0.le.trans hsq) hq1
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsq)
  rw [sub_nonpos, div_le_iff₀ h1s]
  linarith

lemma Efn_nonpos_unit {p w r A C s z q : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr0 : 0 ≤ r) (hw : 0 < w)
    (hA : Real.log (1 / p) + w * Real.log (1 / (1 - s)) + s / (1 - s) * z ≤ A)
    (hC : Dp p r + w * Real.log (1 / s) - r * z ≤ C)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hrz : r * z = w * (1 - s) * (1 - r)) :
    Efn p w r A C q ≤ 0 := by
  apply Efn_nonpos_of_scalar hs0 hs1 hr0 hw hA hC hq0 hq1
  have h1s : (1 - s) ≠ 0 := (sub_pos.mpr hs1).ne'
  rw [hrz]
  have : w * (1 - s) * (1 - r) / (1 - s) - w * (1 - r) = 0 := by field_simp; ring
  rw [this, mul_zero]

/-- Explicit `exp` quadratic bound for `x ∈ [-M, M]`: `exp x ≤ 1 + x + exp M * x^2 / 2`. -/
lemma exp_le_one_add_add_sq {x M : ℝ} (hx : |x| ≤ M) :
    Real.exp x ≤ 1 + x + Real.exp M * x ^ 2 / 2 := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  let g : ℝ → ℝ := fun t => 1 + t + Real.exp M * t ^ 2 / 2 - Real.exp t
  have hg' : ∀ t : ℝ, HasDerivAt g (1 + Real.exp M * t - Real.exp t) t := by
    intro t
    have a := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    have b := ((hasDerivAt_pow 2 t).const_mul (Real.exp M)).div_const 2
    refine ((a.add b).sub (Real.hasDerivAt_exp t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [g]) |>.congr_deriv ?_
    norm_num; ring
  have hg'' : ∀ t : ℝ, HasDerivAt (fun u => 1 + Real.exp M * u - Real.exp u)
      (Real.exp M - Real.exp t) t := by
    intro t
    have a := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (Real.exp M))
    refine (a.sub (Real.hasDerivAt_exp t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp) |>.congr_deriv ?_
    ring
  have hconv : MonotoneOn (fun u => 1 + Real.exp M * u - Real.exp u) (Set.Icc (-M) M) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-M) M)
    · exact fun t _ => (hg'' t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg'' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg'' t).deriv, sub_nonneg]
      exact Real.exp_le_exp.mpr ht.2.le
  rcases le_total 0 x with hx0 | hx0
  · have hmono : MonotoneOn g (Set.Icc 0 M) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 M)
      · exact fun t _ => (hg' t).continuousAt.continuousWithinAt
      · exact fun t _ => (hg' t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg' t).deriv]
        have := hconv ⟨by linarith, hM⟩ ⟨by linarith [ht.1], ht.2.le⟩ ht.1.le
        simpa using this
    have := hmono ⟨le_rfl, hM⟩ ⟨hx0, (abs_le.mp hx).2⟩ hx0
    simp [g] at this; linarith
  · have hanti : AntitoneOn g (Set.Icc (-M) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-M) 0)
      · exact fun t _ => (hg' t).continuousAt.continuousWithinAt
      · exact fun t _ => (hg' t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg' t).deriv]
        have := hconv ⟨ht.1.le, by linarith [ht.2]⟩ ⟨by linarith, hM⟩ ht.2.le
        simpa using this
    have := hanti ⟨(abs_le.mp hx).1, hx0⟩ ⟨by linarith, le_rfl⟩ hx0
    simp [g] at this; linarith

end C17a
