module

public import C17a.Score
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace C17a

open scoped BigOperators
open Finset

section Weights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximality of `(X, Y)` among all subpairs `U ⊆ X, W ⊆ Y`. -/
def IsMaxPair (G : SimpleGraph V) [DecidableRel G.Adj] (d τ β ρ σ : ℝ) (X Y : Finset V) : Prop :=
  ∀ U ⊆ X, ∀ W ⊆ Y, scorePhi G d τ β ρ σ U W ≤ scorePhi G d τ β ρ σ X Y

omit [Fintype V] [DecidableEq V] in
/-- Generalized Hölder bound for nonnegative `f` with `q > 1`. -/
lemma sum_le_card_mul_lp {T : Finset V} {q : ℝ} (hq : 1 < q) {f : V → ℝ}
    (hf0 : ∀ x ∈ T, 0 ≤ f x) :
    ∑ x ∈ T, f x ≤ (T.card : ℝ) ^ (1 - 1 / q) * (∑ x ∈ T, f x ^ q) ^ (1 / q) := by
  let q' : ℝ := q / (q - 1)
  have hconj : Real.HolderConjugate q q' :=
    ⟨by dsimp [q']; field_simp; ring, by linarith, by dsimp [q']; exact div_pos (by linarith) (by linarith)⟩
  have h := Real.inner_le_Lp_mul_Lq T f (fun _ => (1 : ℝ)) hconj
  have hf_abs : ∑ x ∈ T, |f x| ^ q = ∑ x ∈ T, f x ^ q :=
    sum_congr rfl fun x hx => by rw [abs_of_nonneg (hf0 x hx)]
  have h1_abs : ∑ _x ∈ T, |(1 : ℝ)| ^ q' = (T.card : ℝ) := by simp
  rw [hf_abs, h1_abs, show 1 / q' = 1 - 1 / q by dsimp [q']; field_simp] at h
  simpa [mul_comm] using h

omit [Fintype V] [DecidableEq V] in
lemma sum_le_card_rpow_of_lp {S : Finset V} {q : ℝ} (hq : 1 < q) {f : V → ℝ}
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hsum : ∑ x ∈ S, f x ^ q = 1) :
    ∑ x ∈ S, f x ≤ (S.card : ℝ) ^ (1 - 1 / q) := by
  simpa [hsum] using sum_le_card_mul_lp hq hf0

lemma scoreK_mono (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) {X Y U W : Finset V} (hU : U ⊆ X) (hW : W ⊆ Y)
    (hUne : U.Nonempty) (hWne : W.Nonempty) :
    scoreK G d ρ σ U W ≤ scoreK G d ρ σ X Y := by
  obtain ⟨f, hf, g, hg, hK⟩ := exists_scoreK_max G d hρ hσ hUne hWne
  rw [← hK]
  have hfX : f ∈ LpSphere X ρ := ⟨hf.1, fun i hi => hf.2.1 i (fun h => hi (hU h)), by
    rw [← hf.2.2]; exact (sum_subset hU fun i _ hi => by rw [hf.2.1 i hi, Real.zero_rpow hρ.ne']).symm⟩
  have hgY : g ∈ LpSphere Y σ := ⟨hg.1, fun y hy => hg.2.1 y (fun h => hy (hW h)), by
    rw [← hg.2.2]; exact (sum_subset hW fun y _ hy => by rw [hg.2.1 y hy, Real.zero_rpow hσ.ne']).symm⟩
  have heq : bilForm G d U W f g = bilForm G d X Y f g := by
    unfold bilForm
    rw [← sum_subset hU fun i _ hi => by simp [hf.2.1 i hi]]
    exact sum_congr rfl fun i _ => sum_subset hW fun y _ hy => by simp [hg.2.1 y hy]
  rw [heq]
  exact bilForm_le_scoreK G d hρ hσ hfX hgY

/-- Passing to a maximal subpair with strictly positive maximizing weights. -/
lemma exists_maximal_pos_weights (G : SimpleGraph V) [DecidableRel G.Adj] {d τ β ρ σ : ℝ}
    (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hσ : 0 < σ)
    {X₀ Y₀ : Finset V} (hpos : 0 < scorePhi G d τ β ρ σ X₀ Y₀) :
    ∃ X ⊆ X₀, ∃ Y ⊆ Y₀, X.Nonempty ∧ Y.Nonempty ∧
      scorePhi G d τ β ρ σ X₀ Y₀ ≤ scorePhi G d τ β ρ σ X Y ∧
      IsMaxPair G d τ β ρ σ X Y ∧
      ∃ f ∈ LpSphere X ρ, ∃ g ∈ LpSphere Y σ,
        bilForm G d X Y f g = scoreK G d ρ σ X Y ∧
        (∀ i ∈ X, 0 < f i) ∧ (∀ y ∈ Y, 0 < g y) := by
  let S : Finset (Finset V × Finset V) := X₀.powerset ×ˢ Y₀.powerset
  have hSmem : (X₀, Y₀) ∈ S := mem_product.mpr ⟨mem_powerset_self X₀, mem_powerset_self Y₀⟩
  obtain ⟨⟨X₁, Y⟩, hmem, hmax⟩ := S.exists_max_image (fun p => scorePhi G d τ β ρ σ p.1 p.2) ⟨(X₀, Y₀), hSmem⟩
  obtain ⟨hX₁, hY⟩ := by simpa [S, mem_product, mem_powerset] using hmem
  have hphi_ge : scorePhi G d τ β ρ σ X₀ Y₀ ≤ scorePhi G d τ β ρ σ X₁ Y := hmax (X₀, Y₀) hSmem
  have hphi_pos : 0 < scorePhi G d τ β ρ σ X₁ Y := lt_of_lt_of_le hpos hphi_ge
  have hne : X₁.Nonempty ∧ Y.Nonempty := by
    by_contra h; simp [scorePhi, h] at hphi_pos
  obtain ⟨hX₁ne, hYne⟩ := hne
  obtain ⟨f, hf, g, hg, hK⟩ := exists_scoreK_max G d hρ hσ hX₁ne hYne
  have hKpos : 0 < scoreK G d ρ σ X₁ Y := by
    by_contra hle; push Not at hle
    simp [scorePhi, hX₁ne, hYne, max_eq_right hle, Real.zero_rpow hτ.ne'] at hphi_pos
  let X := X₁.filter fun i => 0 < f i
  have hXX₁ : X ⊆ X₁ := filter_subset _ _
  have hXne : X.Nonempty := by
    by_contra he; rw [not_nonempty_iff_eq_empty] at he
    have h0 : ∑ i ∈ X₁, f i ^ ρ = 0 := sum_eq_zero fun i hi => by
      have : f i = 0 := le_antisymm (not_lt.mp fun h => by
        have : i ∈ X := mem_filter.mpr ⟨hi, h⟩; simp [he] at this) (hf.1 i)
      rw [this, Real.zero_rpow hρ.ne']
    linarith [hf.2.2]
  have hfX : f ∈ LpSphere X ρ := ⟨hf.1, fun i hi => by
    by_cases hi1 : i ∈ X₁
    · exact le_antisymm (not_lt.mp fun h => hi (mem_filter.mpr ⟨hi1, h⟩)) (hf.1 i)
    · exact hf.2.1 i hi1, by
    rw [← hf.2.2]
    exact sum_subset hXX₁ fun i hi1 hi => by
      have : f i = 0 := le_antisymm (not_lt.mp fun h => hi (mem_filter.mpr ⟨hi1, h⟩)) (hf.1 i)
      rw [this, Real.zero_rpow hρ.ne']⟩
  have hKeq : scoreK G d ρ σ X Y = scoreK G d ρ σ X₁ Y := by
    apply le_antisymm (scoreK_mono G d hρ hσ hXX₁ Subset.rfl hXne hYne)
    rw [← hK]
    have : bilForm G d X₁ Y f g = bilForm G d X Y f g := by
      unfold bilForm
      exact (sum_subset hXX₁ fun i _ hi => by simp [hfX.2.1 i hi]).symm
    rw [this]; exact bilForm_le_scoreK G d hρ hσ hfX hg
  have hPhieq : scorePhi G d τ β ρ σ X Y = scorePhi G d τ β ρ σ X₁ Y := by
    simp [scorePhi, hXne, hX₁ne, hYne, hKeq]
  have hmaxX : IsMaxPair G d τ β ρ σ X Y := by
    intro U hU W hW
    rw [hPhieq]
    exact hmax (U, W) (mem_product.mpr ⟨mem_powerset.mpr (hU.trans (hXX₁.trans hX₁)),
      mem_powerset.mpr (hW.trans hY)⟩)
  have hgpos : ∀ y ∈ Y, 0 < g y := by
    intro y hy
    by_contra hle
    have hgy : g y = 0 := le_antisymm (not_lt.mp hle) (hg.1 y)
    let Y' := Y.erase y
    have hY'ne : Y'.Nonempty := by
      by_contra he; rw [not_nonempty_iff_eq_empty] at he
      have h0 : ∑ z ∈ Y, g z ^ σ = 0 := sum_eq_zero fun z hz => by
        rcases eq_or_ne z y with rfl | hne
        · rw [hgy, Real.zero_rpow hσ.ne']
        · exfalso; have : z ∈ Y' := mem_erase.mpr ⟨hne, hz⟩; simp [he] at this
      linarith [hg.2.2]
    have hgY' : g ∈ LpSphere Y' σ := ⟨hg.1, fun z hz => by
      rcases eq_or_ne z y with rfl | hne
      · exact hgy
      · exact hg.2.1 z (fun h => hz (mem_erase.mpr ⟨hne, h⟩)), by
      rw [← hg.2.2]
      exact sum_subset (erase_subset _ _) fun z hz0 hz => by
        have : z = y := by_contra fun hne => hz (mem_erase.mpr ⟨hne, hz0⟩)
        rw [this, hgy, Real.zero_rpow hσ.ne']⟩
    have hKY' : scoreK G d ρ σ X Y ≤ scoreK G d ρ σ X Y' := by
      rw [hKeq, ← hK]
      have : bilForm G d X₁ Y f g = bilForm G d X Y' f g := by
        unfold bilForm
        rw [← sum_subset hXX₁ fun i _ hi => by simp [hfX.2.1 i hi]]
        refine sum_congr rfl fun i _ => (sum_subset (erase_subset _ _) fun z hz hzn => by
          have : z = y := by_contra fun hne => hzn (mem_erase.mpr ⟨hne, hz⟩)
          simp [this, hgy]).symm
      rw [this]; exact bilForm_le_scoreK G d hρ hσ hfX hgY'
    have hcard_lt : (Y'.card : ℝ) < (Y.card : ℝ) := Nat.cast_lt.mpr (card_erase_lt_of_mem hy)
    have hexp_neg : 1 - 1 / β < 0 := by rw [sub_neg, one_lt_div hβ0]; exact hβ1
    have hpow_gt : (Y.card : ℝ) ^ (1 - 1 / β) < (Y'.card : ℝ) ^ (1 - 1 / β) :=
      Real.rpow_lt_rpow_of_neg (Nat.cast_pos.mpr hY'ne.card_pos) hcard_lt hexp_neg
    have hKpos' : 0 < scoreK G d ρ σ X Y := hKeq ▸ hKpos
    have hphi_lt : scorePhi G d τ β ρ σ X Y < scorePhi G d τ β ρ σ X Y' := by
      simp only [scorePhi, hXne, hYne, hY'ne, and_self, ↓reduceIte]
      have h1 : 0 < (max (scoreK G d ρ σ X Y) 0) ^ τ := Real.rpow_pos_of_pos (lt_max_of_lt_left hKpos') τ
      have h2 : (max (scoreK G d ρ σ X Y) 0) ^ τ ≤ (max (scoreK G d ρ σ X Y') 0) ^ τ :=
        Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 hKY') hτ.le
      nlinarith [Real.rpow_pos_of_pos (Nat.cast_pos.mpr hY'ne.card_pos) (1 - 1 / β)]
    linarith [hmaxX X Subset.rfl Y' (erase_subset _ _)]
  have hbilX : bilForm G d X Y f g = scoreK G d ρ σ X Y := by
    rw [hKeq, ← hK]
    unfold bilForm
    exact sum_subset hXX₁ fun i _ hi => by simp [hfX.2.1 i hi]
  exact ⟨X, hXX₁.trans hX₁, Y, hY, hXne, hYne, hPhieq ▸ hphi_ge, hmaxX, f, hfX, g, hg,
    hbilX, fun i hi => (mem_filter.mp hi).2, hgpos⟩

/-- Score upper bound `Φ(X, Y) ≤ |X|^w * |Y|` (when `d ≥ 0`). -/
lemma scorePhi_le_card (G : SimpleGraph V) [DecidableRel G.Adj] {d w τ β ρ σ : ℝ}
    (hd0 : 0 ≤ d) (hw : 0 < w) (hτ : 0 < τ) (hwτ : w < τ) (hβ0 : 0 < β) (hβτ : 1 < β * τ)
    (hρ : ρ = τ / (τ - w)) (hσ : σ = β * τ / (β * τ - 1))
    (X Y : Finset V) :
    scorePhi G d τ β ρ σ X Y ≤ (X.card : ℝ) ^ w * (Y.card : ℝ) := by
  by_cases hne : X.Nonempty ∧ Y.Nonempty
  · obtain ⟨hX, hY⟩ := hne
    have hρ1 : 1 < ρ := by rw [hρ, one_lt_div (sub_pos.mpr hwτ)]; linarith
    have hσ1 : 1 < σ := by rw [hσ, one_lt_div (sub_pos.mpr hβτ)]; linarith
    have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
    have hYc : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos
    obtain ⟨f, hf, g, hg, hK⟩ := exists_scoreK_max G d (show 0 < ρ by linarith) (show 0 < σ by linarith) hX hY
    have hKle : scoreK G d ρ σ X Y ≤ (X.card : ℝ) ^ (w / τ) * (Y.card : ℝ) ^ (1 / (β * τ)) := by
      rw [← hK]
      have h1 : bilForm G d X Y f g ≤ (∑ i ∈ X, f i) * (∑ y ∈ Y, g y) := by
        unfold bilForm
        rw [sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun y _ => ?_
        have hfg : 0 ≤ f i * g y := mul_nonneg (hf.1 i) (hg.1 y)
        have hed : edgeInd G i y - d ≤ 1 := by unfold edgeInd; split_ifs <;> linarith
        nlinarith
      have hfx := sum_le_card_rpow_of_lp hρ1 (fun i _ => hf.1 i) hf.2.2
      have hgy := sum_le_card_rpow_of_lp hσ1 (fun y _ => hg.1 y) hg.2.2
      rw [show 1 - 1 / ρ = w / τ by rw [hρ]; field_simp; ring] at hfx
      rw [show 1 - 1 / σ = 1 / (β * τ) by rw [hσ]; field_simp; ring] at hgy
      exact h1.trans (mul_le_mul hfx hgy (sum_nonneg fun y _ => hg.1 y) (by positivity))
    simp only [scorePhi, hX, hY, and_self, ↓reduceIte]
    have hmax : max (scoreK G d ρ σ X Y) 0 ≤ (X.card : ℝ) ^ (w / τ) * (Y.card : ℝ) ^ (1 / (β * τ)) :=
      max_le hKle (by positivity)
    have hrpow := Real.rpow_le_rpow (le_max_right _ _) hmax hτ.le
    rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hXc.le, div_mul_cancel₀ w hτ.ne',
        ← Real.rpow_mul hYc.le, show 1 / (β * τ) * τ = 1 / β by field_simp] at hrpow
    have hYpow : (Y.card : ℝ) ^ (1 - 1 / β) * (Y.card : ℝ) ^ (1 / β) = (Y.card : ℝ) := by
      rw [← Real.rpow_add hYc, sub_add_cancel, Real.rpow_one]
    calc (Y.card : ℝ) ^ (1 - 1 / β) * max (scoreK G d ρ σ X Y) 0 ^ τ
        ≤ (Y.card : ℝ) ^ (1 - 1 / β) * ((X.card : ℝ) ^ w * (Y.card : ℝ) ^ (1 / β)) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (X.card : ℝ) ^ w * ((Y.card : ℝ) ^ (1 - 1 / β) * (Y.card : ℝ) ^ (1 / β)) := by ring
      _ = (X.card : ℝ) ^ w * (Y.card : ℝ) := by rw [hYpow]
  · simp only [scorePhi, hne, ↓reduceIte]; positivity

/-- Score lower bound `Φ(X, Y) ≥ |X|^w * |Y| * (p - d)^τ` when cross red density `≥ p`. -/
lemma scorePhi_ge_of_density (G : SimpleGraph V) [DecidableRel G.Adj] {p d w τ β ρ σ : ℝ}
    (hτ : 0 < τ) (hwτ : w < τ) (hβ0 : 0 < β) (hβτ : 1 < β * τ)
    (hρ : ρ = τ / (τ - w)) (hσ : σ = β * τ / (β * τ - 1))
    (hpd : d ≤ p) {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hdens : p * (X.card : ℝ) * (Y.card : ℝ) ≤ ∑ i ∈ X, ∑ y ∈ Y, edgeInd G i y) :
    (X.card : ℝ) ^ w * (Y.card : ℝ) * (p - d) ^ τ ≤ scorePhi G d τ β ρ σ X Y := by
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hτ (sub_pos.mpr hwτ)
  have hσ0 : 0 < σ := by rw [hσ]; exact div_pos (by linarith) (sub_pos.mpr hβτ)
  have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hYc : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos
  let fx := (X.card : ℝ) ^ (-(1 / ρ))
  let gy := (Y.card : ℝ) ^ (-(1 / σ))
  let f : V → ℝ := fun i => if i ∈ X then fx else 0
  let g : V → ℝ := fun y => if y ∈ Y then gy else 0
  have hf : f ∈ LpSphere X ρ := by
    refine ⟨fun i => by dsimp [f]; split_ifs <;> positivity, fun i hi => by simp [f, hi], ?_⟩
    have hsq : ∑ i ∈ X, f i ^ ρ = ∑ _i ∈ X, fx ^ ρ := sum_congr rfl fun i hi => by simp [f, hi]
    rw [hsq, sum_const, nsmul_eq_mul, ← Real.rpow_mul hXc.le, show -(1 / ρ) * ρ = -1 by field_simp,
      Real.rpow_neg_one, mul_inv_cancel₀ hXc.ne']
  have hg : g ∈ LpSphere Y σ := by
    refine ⟨fun y => by dsimp [g]; split_ifs <;> positivity, fun y hy => by simp [g, hy], ?_⟩
    have hsq : ∑ y ∈ Y, g y ^ σ = ∑ _y ∈ Y, gy ^ σ := sum_congr rfl fun y hy => by simp [g, hy]
    rw [hsq, sum_const, nsmul_eq_mul, ← Real.rpow_mul hYc.le, show -(1 / σ) * σ = -1 by field_simp,
      Real.rpow_neg_one, mul_inv_cancel₀ hYc.ne']
  have hbil : bilForm G d X Y f g = fx * gy * ∑ i ∈ X, ∑ y ∈ Y, (edgeInd G i y - d) := by
    unfold bilForm; rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]; refine sum_congr rfl fun y hy => by simp [f, g, hi, hy]
  have hsum_ge : (p - d) * (X.card : ℝ) * (Y.card : ℝ) ≤ ∑ i ∈ X, ∑ y ∈ Y, (edgeInd G i y - d) := by
    have : ∑ i ∈ X, ∑ y ∈ Y, (edgeInd G i y - d) =
        (∑ i ∈ X, ∑ y ∈ Y, edgeInd G i y) - d * (X.card : ℝ) * (Y.card : ℝ) := by
      simp [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
    linarith
  have hKle := bilForm_le_scoreK G d hρ0 hσ0 hf hg
  have hKge : fx * gy * ((p - d) * (X.card : ℝ) * (Y.card : ℝ)) ≤ scoreK G d ρ σ X Y := by
    have := mul_le_mul_of_nonneg_left hsum_ge (by dsimp [fx, gy]; positivity : 0 ≤ fx * gy)
    linarith
  have hfx_simp : fx * (X.card : ℝ) = (X.card : ℝ) ^ (w / τ) := by
    dsimp [fx]
    rw [show (X.card : ℝ) ^ (-(1 / ρ)) * (X.card : ℝ) = (X.card : ℝ) ^ (-(1 / ρ)) * (X.card : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hXc]; congr 1; rw [hρ]; field_simp; ring
  have hgy_simp : gy * (Y.card : ℝ) = (Y.card : ℝ) ^ (1 / (β * τ)) := by
    dsimp [gy]
    rw [show (Y.card : ℝ) ^ (-(1 / σ)) * (Y.card : ℝ) = (Y.card : ℝ) ^ (-(1 / σ)) * (Y.card : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hYc]; congr 1; rw [hσ]; field_simp; ring
  have hKge' : (X.card : ℝ) ^ (w / τ) * (Y.card : ℝ) ^ (1 / (β * τ)) * (p - d) ≤
      max (scoreK G d ρ σ X Y) 0 := by
    refine le_trans ?_ (hKge.trans (le_max_left _ _))
    rw [← hfx_simp, ← hgy_simp]; ring_nf; exact le_rfl
  simp only [scorePhi, hX, hY, and_self, ↓reduceIte]
  have hrpow := Real.rpow_le_rpow (by positivity) hKge' hτ.le
  rw [Real.mul_rpow (by positivity) (sub_nonneg.mpr hpd),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hXc.le, div_mul_cancel₀ w hτ.ne',
      ← Real.rpow_mul hYc.le, show 1 / (β * τ) * τ = 1 / β by field_simp] at hrpow
  have hYpow : (Y.card : ℝ) ^ (1 - 1 / β) * (Y.card : ℝ) ^ (1 / β) = (Y.card : ℝ) := by
    rw [← Real.rpow_add hYc, sub_add_cancel, Real.rpow_one]
  calc (X.card : ℝ) ^ w * (Y.card : ℝ) * (p - d) ^ τ
      = (X.card : ℝ) ^ w * ((Y.card : ℝ) ^ (1 - 1 / β) * (Y.card : ℝ) ^ (1 / β)) * (p - d) ^ τ := by rw [hYpow]
    _ = (Y.card : ℝ) ^ (1 - 1 / β) * ((X.card : ℝ) ^ w * (Y.card : ℝ) ^ (1 / β) * (p - d) ^ τ) := by ring
    _ ≤ (Y.card : ℝ) ^ (1 - 1 / β) * max (scoreK G d ρ σ X Y) 0 ^ τ :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)

omit [Fintype V] in
/-- Discrete tail bound `∑_{y ∈ Y} ν_y * log(M * ν_y)_+ ≤ 1 / (1 - exp(-(1-β)))`. -/
lemma weighted_log_tail_bound {Y : Finset V} {β : ℝ} (hβ1 : β < 1) {ν : V → ℝ}
    (hν0 : ∀ y ∈ Y, 0 ≤ ν y) (hνsum : ∑ y ∈ Y, ν y = 1)
    (htail : ∀ T ⊆ Y, T.Nonempty → ∑ y ∈ T, ν y ≤ ((T.card : ℝ) / (Y.card : ℝ)) ^ (1 - β)) :
    ∑ y ∈ Y, ν y * max (Real.log ((Y.card : ℝ) * ν y)) 0 ≤
      1 / (1 - Real.exp (-(1 - β))) := by
  let M : ℝ := Y.card
  let r : ℝ := Real.exp (-(1 - β))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  by_cases hY : Y = ∅
  · simp [hY] at hνsum
  have hYne : Y.Nonempty := nonempty_iff_ne_empty.mpr hY
  have hMp : 0 < M := Nat.cast_pos.mpr hYne.card_pos
  let K : ℕ := Y.card
  have hstep : ∀ y ∈ Y, max (Real.log (M * ν y)) 0 ≤
      ∑ k ∈ range K, if Real.exp (k : ℝ) ≤ M * ν y then (1 : ℝ) else 0 := by
    intro y hy
    rcases le_or_gt (M * ν y) 1 with h1 | h1
    · rw [max_eq_right (Real.log_nonpos (mul_nonneg hMp.le (hν0 y hy)) h1)]
      exact sum_nonneg fun k _ => by split_ifs <;> norm_num
    · have hν_le1 : ν y ≤ 1 := hνsum ▸ single_le_sum hν0 hy
      have hMν_le : M * ν y ≤ M := by nlinarith
      let m := Nat.floor (Real.log (M * ν y))
      have hm_lt : m + 1 ≤ K := by
        have hlm : Real.log (M * ν y) < (K : ℝ) := by
          have := Real.log_le_sub_one_of_pos hMp
          have := Real.log_le_log (by linarith) hMν_le
          dsimp [M, K] at *; linarith
        exact Nat.succ_le_of_lt ((Nat.floor_lt (Real.log_nonneg h1.le)).mpr hlm)
      have hlog_le : Real.log (M * ν y) ≤ ((m + 1 : ℕ) : ℝ) := by
        push_cast; exact (Nat.lt_floor_add_one (Real.log (M * ν y))).le
      rw [max_eq_left (Real.log_nonneg h1.le)]
      calc Real.log (M * ν y) ≤ ((range (m + 1)).card : ℝ) := by simpa using hlog_le
        _ = ∑ _k ∈ range (m + 1), (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ range K, if Real.exp (k : ℝ) ≤ M * ν y then (1 : ℝ) else 0 := by
          refine (le_of_eq ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono hm_lt) (fun k _ _ => by split_ifs <;> norm_num))
          refine sum_congr rfl fun k hk => ?_
          rw [mem_range] at hk
          have hkl : (k : ℝ) ≤ Real.log (M * ν y) :=
            (Nat.cast_le.mpr (Nat.le_of_lt_succ hk)).trans (Nat.floor_le (Real.log_nonneg h1.le))
          have hle_e := (Real.exp_le_exp.mpr hkl).trans_eq (Real.exp_log (by linarith))
          simp [hle_e]
  have hswap : ∑ y ∈ Y, ν y * (∑ k ∈ range K, if Real.exp (k : ℝ) ≤ M * ν y then (1 : ℝ) else 0) =
      ∑ k ∈ range K, ∑ y ∈ Y.filter (fun y => Real.exp (k : ℝ) ≤ M * ν y), ν y := by
    simp_rw [mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => by split_ifs <;> ring
  have htail_k : ∀ k ∈ range K,
      ∑ y ∈ Y.filter (fun y => Real.exp (k : ℝ) ≤ M * ν y), ν y ≤ r ^ k := by
    intro k _
    let T := Y.filter (fun y => Real.exp (k : ℝ) ≤ M * ν y)
    by_cases hT : T.Nonempty
    · have hcard : (T.card : ℝ) * Real.exp (k : ℝ) ≤ M := by
        have h1 : ∑ _y ∈ T, Real.exp (k : ℝ) ≤ ∑ y ∈ T, M * ν y :=
          sum_le_sum fun y hy => (mem_filter.mp hy).2
        rw [sum_const, nsmul_eq_mul, ← mul_sum] at h1
        have h2 : ∑ y ∈ T, ν y ≤ 1 := hνsum ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y hy _ => hν0 y hy)
        nlinarith
      have hrat : (T.card : ℝ) / M ≤ Real.exp (-(k : ℝ)) := by
        rw [div_le_iff₀ hMp]
        have := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-(k : ℝ))).le
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
        linarith
      refine (htail T (filter_subset _ _) hT).trans ?_
      have hpow := Real.rpow_le_rpow (by positivity) hrat (sub_nonneg.mpr hβ1.le)
      refine hpow.trans (le_of_eq ?_)
      rw [← Real.exp_mul, ← Real.exp_nat_mul]
      congr 1; ring
    · change ∑ y ∈ T, ν y ≤ r ^ k
      rw [not_nonempty_iff_eq_empty] at hT; rw [hT, sum_empty]; exact pow_nonneg hr0.le k
  have hgeom : ∑ k ∈ range K, r ^ k ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le K]) (by linarith)
  calc ∑ y ∈ Y, ν y * max (Real.log (M * ν y)) 0
      ≤ ∑ y ∈ Y, ν y * (∑ k ∈ range K, if Real.exp (k : ℝ) ≤ M * ν y then (1 : ℝ) else 0) :=
        sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hstep y hy) (hν0 y hy)
    _ = ∑ k ∈ range K, ∑ y ∈ Y.filter (fun y => Real.exp (k : ℝ) ≤ M * ν y), ν y := hswap
    _ ≤ ∑ k ∈ range K, r ^ k := sum_le_sum htail_k
    _ ≤ 1 / (1 - r) := hgeom

/-- Lemma `ub-weights` (i)-(iv): structural properties of a maximal positive-score pair. -/
lemma maximal_pair_weights (G : SimpleGraph V) [DecidableRel G.Adj]
    {d w τ β ρ σ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hw : 0 < w) (hτ : 0 < τ) (hwτ : w < τ) (hβ0 : 0 < β) (hβ1 : β < 1) (hβτ : 1 < β * τ)
    (hρ : ρ = τ / (τ - w)) (hσ : σ = β * τ / (β * τ - 1))
    (hgap : 0 < 1 - 1 / (β * τ) * (1 / (1 - Real.exp (-(1 - β)))))
    {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hmax : IsMaxPair G d τ β ρ σ X Y)
    {f g : V → ℝ} (hf : f ∈ LpSphere X ρ) (hg : g ∈ LpSphere Y σ)
    (hKeq : bilForm G d X Y f g = scoreK G d ρ σ X Y)
    (hKpos : 0 < scoreK G d ρ σ X Y)
    (hfpos : ∀ i ∈ X, 0 < f i) (hgpos : ∀ y ∈ Y, 0 < g y) :
    let K := scoreK G d ρ σ X Y
    let Φ := scorePhi G d τ β ρ σ X Y
    let M : ℝ := Y.card
    let δ := (M / Φ) ^ (1 / w)
    let α : V → ℝ := fun i => f i ^ ρ
    let ν : V → ℝ := fun y => g y ^ σ
    let W : V → V → ℝ := fun i y => f i * g y * (edgeInd G i y - d) / K
    let η := 1 / (β * τ)
    let tbar := d * (1 - η / (1 - Real.exp (-(1 - β))))
    -- Row/col sums
    (∀ i ∈ X, ∑ y ∈ Y, W i y = α i) ∧
    (∀ y ∈ Y, ∑ i ∈ X, W i y = ν y) ∧
    -- (i) max row L1 norm ≤ δ
    (∀ i ∈ X, α i ≤ ∑ y ∈ Y, |W i y| ∧ ∑ y ∈ Y, |W i y| ≤ δ) ∧
    -- (ii) ν(T) ≤ (|T|/M)^(1-β)
    (∀ T ⊆ Y, T.Nonempty → ∑ y ∈ T, ν y ≤ ((T.card : ℝ) / M) ^ (1 - β)) ∧
    -- (iii) ν(Y ∩ N_R(i)) ≥ tbar^(1/(1-η))
    (∀ i ∈ X, tbar ^ (1 / (1 - η)) ≤ ∑ y ∈ Y.filter (G.Adj i), ν y) := by
  intro K Φ M δ α ν W η tbar
  have hρ1 : 1 < ρ := by rw [hρ, one_lt_div (sub_pos.mpr hwτ)]; linarith
  have hσ1 : 1 < σ := by rw [hσ, one_lt_div (sub_pos.mpr hβτ)]; linarith
  have hMp : 0 < M := Nat.cast_pos.mpr hY.card_pos
  have hΦeq : Φ = M ^ (1 - 1 / β) * K ^ τ := by
    simp [Φ, scorePhi, hX, hY, K, M, max_eq_left hKpos.le]
  have hΦp : 0 < Φ := by rw [hΦeq]; positivity
  have hδp : 0 < δ := Real.rpow_pos_of_pos (div_pos hMp hΦp) _
  have hrow : ∀ i ∈ X, ∑ y ∈ Y, W i y = α i := by
    intro i hi
    have hKpos' : 0 < ∑ j ∈ X, f j * ∑ y ∈ Y, g y * (edgeInd G j y - d) := by
      have : ∑ j ∈ X, f j * ∑ y ∈ Y, g y * (edgeInd G j y - d) = bilForm G d X Y f g := by
        unfold bilForm; refine sum_congr rfl fun j _ => by rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
      linarith
    have hfoc := lp_sphere_foc hρ1 hf (s := fun j => ∑ y ∈ Y, g y * (edgeInd G j y - d))
      (fun u hu => by
        have := bilForm_le_scoreK G d (show 0 < ρ by linarith) (show 0 < σ by linarith) hu hg
        rw [← hKeq] at this
        simpa [bilForm, mul_sum, mul_assoc] using this)
      hKpos' i hi
    have hK' : ∑ j ∈ X, f j * ∑ y ∈ Y, g y * (edgeInd G j y - d) = K := by
      simpa [bilForm, mul_sum, mul_assoc] using hKeq
    rw [hK'] at hfoc
    simp only [W, ← sum_div, mul_assoc, ← mul_sum, hfoc, α]
    exact mul_div_cancel_left₀ _ hKpos.ne'
  have hcol : ∀ y ∈ Y, ∑ i ∈ X, W i y = ν y := by
    intro y hy
    have hfoc := lp_sphere_foc hσ1 hg (s := fun z => ∑ i ∈ X, f i * (edgeInd G i z - d))
      (fun u hu => by
        have := bilForm_le_scoreK G d (show 0 < ρ by linarith) (show 0 < σ by linarith) hf hu
        rw [← hKeq] at this
        have hswap1 : bilForm G d X Y f u = ∑ z ∈ Y, u z * ∑ i ∈ X, f i * (edgeInd G i z - d) := by
          unfold bilForm; rw [sum_comm]; simp_rw [mul_sum]; refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => by ring
        have hswap2 : bilForm G d X Y f g = ∑ z ∈ Y, g z * ∑ i ∈ X, f i * (edgeInd G i z - d) := by
          unfold bilForm; rw [sum_comm]; simp_rw [mul_sum]; refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => by ring
        linarith)
      (by
        have hswap2 : bilForm G d X Y f g = ∑ z ∈ Y, g z * ∑ i ∈ X, f i * (edgeInd G i z - d) := by
          unfold bilForm; rw [sum_comm]; simp_rw [mul_sum]; refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => by ring
        linarith) y hy
    have hK' : ∑ z ∈ Y, g z * ∑ i ∈ X, f i * (edgeInd G i z - d) = K := by
      have hswap2 : bilForm G d X Y f g = ∑ z ∈ Y, g z * ∑ i ∈ X, f i * (edgeInd G i z - d) := by
        unfold bilForm; rw [sum_comm]; simp_rw [mul_sum]; refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => by ring
      linarith
    rw [hK'] at hfoc
    simp only [W, ← sum_div]
    rw [show ∑ i ∈ X, f i * g y * (edgeInd G i y - d) = g y * ∑ i ∈ X, f i * (edgeInd G i y - d) by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring]
    rw [hfoc, mul_div_cancel_left₀ _ hKpos.ne']
  have hMηK : M ^ η / K = δ ^ (w / τ) := by
    have h1 : (M / Φ) ^ (1 / τ) = M ^ η / K := by
      rw [hΦeq, ← div_div, show M / M ^ (1 - 1 / β) = M ^ (1 / β) by
        rw [show M / M ^ (1 - 1 / β) = M ^ (1 : ℝ) / M ^ (1 - 1 / β) by rw [Real.rpow_one],
            ← Real.rpow_sub hMp]; ring_nf]
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hMp.le,
          ← Real.rpow_mul hKpos.le, mul_one_div_cancel hτ.ne', Real.rpow_one]
      congr 2; dsimp [η]; field_simp
    rw [← h1]; dsimp [δ]; rw [← Real.rpow_mul (by positivity), show 1 / w * (w / τ) = 1 / τ by field_simp]
  have hgi_sum : ∑ y ∈ Y, g y ≤ M ^ η := by
    have := sum_le_card_rpow_of_lp hσ1 (fun y _ => hg.1 y) hg.2.2
    have hexp : 1 - 1 / σ = η := by dsimp [η]; rw [hσ]; field_simp; ring
    rwa [hexp] at this
  have h_i : ∀ i ∈ X, α i ≤ ∑ y ∈ Y, |W i y| ∧ ∑ y ∈ Y, |W i y| ≤ δ := by
    intro i hi
    have hα_le : α i ≤ ∑ y ∈ Y, |W i y| := by
      rw [← hrow i hi]; exact (le_abs_self _).trans (abs_sum_le_sum_abs _ _)
    have hW_le : ∑ y ∈ Y, |W i y| ≤ α i ^ (1 - w / τ) * δ ^ (w / τ) := by
      have habs : ∀ y ∈ Y, |W i y| ≤ f i * g y / K := fun y _ => by
        dsimp [W]
        rw [abs_div, abs_of_pos hKpos, abs_mul, abs_of_nonneg (mul_nonneg (hf.1 i) (hg.1 y))]
        have hed : |edgeInd G i y - d| ≤ 1 := by
          unfold edgeInd; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (hf.1 i) (hg.1 y)]) hKpos.le
      have h1 : ∑ y ∈ Y, |W i y| ≤ f i * (∑ y ∈ Y, g y) / K := by
        rw [mul_sum, sum_div]; exact sum_le_sum habs
      have hfi_eq : f i = α i ^ (1 - w / τ) := by
        dsimp [α]; rw [← Real.rpow_mul (hf.1 i), show ρ * (1 - w / τ) = 1 by rw [hρ]; field_simp, Real.rpow_one]
      have h2 := h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgi_sum (hf.1 i)) hKpos.le)
      rw [mul_div_assoc, hMηK, hfi_eq] at h2; exact h2
    have hα_δ : α i ≤ δ := by
      have hαp : 0 < α i := Real.rpow_pos_of_pos (hfpos i hi) ρ
      have hcomb := hα_le.trans hW_le
      have hratio : (α i / δ) ^ (w / τ) ≤ 1 := by
        rw [Real.div_rpow hαp.le hδp.le, div_le_one (Real.rpow_pos_of_pos hδp _)]
        have hmul : α i ^ (1 - w / τ) * α i ^ (w / τ) = α i := by
          rw [← Real.rpow_add hαp, sub_add_cancel, Real.rpow_one]
        nlinarith [Real.rpow_pos_of_pos hαp (1 - w / τ)]
      by_contra hgt; push Not at hgt
      have : 1 < (α i / δ) ^ (w / τ) := Real.one_lt_rpow ((one_lt_div hδp).mpr hgt) (div_pos hw hτ)
      linarith
    have hW_δ : ∑ y ∈ Y, |W i y| ≤ δ := by
      have hexp0 : 0 ≤ 1 - w / τ := sub_nonneg.mpr ((div_le_one hτ).mpr hwτ.le)
      have hpow : α i ^ (1 - w / τ) ≤ δ ^ (1 - w / τ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hf.1 i) ρ) hα_δ hexp0
      calc ∑ y ∈ Y, |W i y| ≤ α i ^ (1 - w / τ) * δ ^ (w / τ) := hW_le
        _ ≤ δ ^ (1 - w / τ) * δ ^ (w / τ) := mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = δ := by rw [← Real.rpow_add hδp, sub_add_cancel, Real.rpow_one]
    exact ⟨hα_le, hW_δ⟩
  have h_ii : ∀ T ⊆ Y, T.Nonempty → ∑ y ∈ T, ν y ≤ ((T.card : ℝ) / M) ^ (1 - β) := by
    intro T hTY hTne
    have hTp : (0 : ℝ) < T.card := Nat.cast_pos.mpr hTne.card_pos
    have hνT_eq : ∑ y ∈ T, ν y = bilForm G d X T f g / K := by
      rw [sum_congr rfl fun y hy => (hcol y (hTY hy)).symm]
      unfold W bilForm; rw [sum_comm, sum_div]; exact sum_congr rfl fun i _ => (sum_div T _ K).symm
    have hνTp : 0 < ∑ y ∈ T, ν y := sum_pos (fun y hy => Real.rpow_pos_of_pos (hgpos y (hTY hy)) σ) hTne
    have hbil := bilForm_le_scoreK_mul G d (show 0 < ρ by linarith) (show 0 < σ by linarith) (X := X) (Y := T)
      (fun i _ => hf.1 i) (fun y _ => hg.1 y)
    rw [hf.2.2, Real.one_rpow, mul_one] at hbil
    have hKT : K * (∑ y ∈ T, ν y) ≤ max (scoreK G d ρ σ X T) 0 * (∑ y ∈ T, ν y) ^ (1 / σ) := by
      calc K * (∑ y ∈ T, ν y) = bilForm G d X T f g := by rw [hνT_eq, mul_div_cancel₀ _ hKpos.ne']
        _ ≤ max (scoreK G d ρ σ X T) 0 * (∑ y ∈ T, ν y) ^ (1 / σ) := hbil
    have hKT' : K * (∑ y ∈ T, ν y) ^ (1 - 1 / σ) ≤ max (scoreK G d ρ σ X T) 0 := by
      have hsp : 0 < (∑ y ∈ T, ν y) ^ (1 / σ) := Real.rpow_pos_of_pos hνTp _
      have hmul : (∑ y ∈ T, ν y) ^ (1 - 1 / σ) * (∑ y ∈ T, ν y) ^ (1 / σ) = ∑ y ∈ T, ν y := by
        rw [← Real.rpow_add hνTp, sub_add_cancel, Real.rpow_one]
      nlinarith
    have hphi_le := hmax X Subset.rfl T hTY
    simp only [scorePhi, hX, hY, hTne, and_self, ↓reduceIte] at hphi_le
    have hpow := Real.rpow_le_rpow (by positivity) hKT' hτ.le
    rw [Real.mul_rpow hKpos.le (by positivity), ← Real.rpow_mul hνTp.le,
        show (1 - 1 / σ) * τ = 1 / β by rw [hσ]; field_simp; ring] at hpow
    have hphi_le' : (T.card : ℝ) ^ (1 - 1 / β) * max (scoreK G d ρ σ X T) 0 ^ τ ≤ M ^ (1 - 1 / β) * K ^ τ :=
      hphi_le.trans_eq (by simp [M, K, max_eq_left hKpos.le])
    have h1 : (T.card : ℝ) ^ (1 - 1 / β) * (K ^ τ * (∑ y ∈ T, ν y) ^ (1 / β)) ≤ M ^ (1 - 1 / β) * K ^ τ :=
      (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hphi_le'
    have h2 : ((T.card : ℝ) / M) ^ (1 - 1 / β) * (∑ y ∈ T, ν y) ^ (1 / β) ≤ 1 := by
      rw [Real.div_rpow hTp.le hMp.le]
      have hM1 : 0 < M ^ (1 - 1 / β) := Real.rpow_pos_of_pos hMp _
      have hKτ : 0 < K ^ τ := Real.rpow_pos_of_pos hKpos τ
      rw [div_mul_eq_mul_div, div_le_one hM1]
      nlinarith
    have h3 : (∑ y ∈ T, ν y) ^ (1 / β) ≤ ((T.card : ℝ) / M) ^ (1 / β - 1) := by
      have hpos : 0 < ((T.card : ℝ) / M) ^ (1 - 1 / β) := Real.rpow_pos_of_pos (div_pos hTp hMp) _
      rw [show (1 / β - 1 : ℝ) = -(1 - 1 / β) by ring, Real.rpow_neg (by positivity)]
      exact (le_inv_mul_iff₀ hpos).mpr h2 |> fun _ => by
        rw [← one_div, le_div_iff₀ hpos]; linarith
    have h4 := Real.rpow_le_rpow (by positivity) h3 hβ0.le
    rw [← Real.rpow_mul hνTp.le, one_div_mul_cancel hβ0.ne', Real.rpow_one,
        ← Real.rpow_mul (by positivity), show (1 / β - 1) * β = 1 - β by field_simp] at h4
    exact h4
  have h_iii : ∀ i ∈ X, tbar ^ (1 / (1 - η)) ≤ ∑ y ∈ Y.filter (G.Adj i), ν y := by
    intro i hi
    have hηp : 0 < η := by dsimp [η]; positivity
    have hη1 : η < 1 := by dsimp [η]; exact (div_lt_one (by linarith)).mpr hβτ
    -- Lower bound ∑_{y ∈ Y} g y ≥ M^η * (1 - η / (1 - exp(-(1-β))))
    have hg_low : M ^ η * (1 - η / (1 - Real.exp (-(1 - β)))) ≤ ∑ y ∈ Y, g y := by
      have hsum_eq : ∑ y ∈ Y, g y = M ^ η * ∑ y ∈ Y, ν y * Real.exp (-η * Real.log (M * ν y)) := by
        rw [mul_sum]; refine sum_congr rfl fun y hy => ?_
        have hgy := hgpos y hy
        have hνy : 0 < ν y := Real.rpow_pos_of_pos hgy σ
        rw [mul_comm (-η), Real.exp_mul, Real.exp_log (mul_pos hMp hνy),
            Real.mul_rpow hMp.le hνy.le, Real.rpow_neg hMp.le, Real.rpow_neg hνy.le]
        have hinv : M ^ η * (ν y * ((M ^ η)⁻¹ * (ν y ^ η)⁻¹)) = ν y ^ (1 - η) := by
          rw [show M ^ η * (ν y * ((M ^ η)⁻¹ * (ν y ^ η)⁻¹)) = (M ^ η * (M ^ η)⁻¹) * (ν y * (ν y ^ η)⁻¹) by ring,
              mul_inv_cancel₀ (Real.rpow_pos_of_pos hMp η).ne', one_mul, ← Real.rpow_neg hνy.le]
          rw [show ν y * ν y ^ (-η) = ν y ^ (1 : ℝ) * ν y ^ (-η) by rw [Real.rpow_one],
              ← Real.rpow_add hνy, sub_eq_add_neg]
        rw [hinv]; dsimp [ν, η]; rw [← Real.rpow_mul hgy.le, hσ]
        have : β * τ / (β * τ - 1) * (1 - 1 / (β * τ)) = 1 := by field_simp
        rw [this, Real.rpow_one]
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hterm : ∑ y ∈ Y, ν y * (1 - η * max (Real.log (M * ν y)) 0) ≤
          ∑ y ∈ Y, ν y * Real.exp (-η * Real.log (M * ν y)) := by
        refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hg.1 y) σ)
        have h1 := Real.add_one_le_exp (-η * Real.log (M * ν y))
        have h2 : Real.log (M * ν y) ≤ max (Real.log (M * ν y)) 0 := le_max_left _ _
        nlinarith
      have hsplit : ∑ y ∈ Y, ν y * (1 - η * max (Real.log (M * ν y)) 0) =
          1 - η * ∑ y ∈ Y, ν y * max (Real.log (M * ν y)) 0 := by
        calc ∑ y ∈ Y, ν y * (1 - η * max (Real.log (M * ν y)) 0)
            = ∑ y ∈ Y, ν y - ∑ y ∈ Y, η * (ν y * max (Real.log (M * ν y)) 0) := by
              rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
          _ = 1 - η * ∑ y ∈ Y, ν y * max (Real.log (M * ν y)) 0 := by
              rw [← mul_sum]; dsimp [ν]; rw [hg.2.2]
      have htail := weighted_log_tail_bound hβ1 (fun y _ => Real.rpow_nonneg (hg.1 y) σ) hg.2.2 h_ii
      rw [hsplit] at hterm
      have : η * ∑ y ∈ Y, ν y * max (Real.log (M * ν y)) 0 ≤ η / (1 - Real.exp (-(1 - β))) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htail hηp.le
      linarith
    -- Upper bound ∑_{y ∈ V_i} g y ≤ M^η * ν(V_i)^(1-η) ≤ M^η * ν(V_i)^(1-η)
    let Vi := Y.filter (G.Adj i)
    have hpos_row : d * ∑ y ∈ Y, g y ≤ ∑ y ∈ Vi, g y := by
      have hr := hrow i hi
      have hαp : 0 < α i := Real.rpow_pos_of_pos (hfpos i hi) ρ
      have hsum : 0 < ∑ y ∈ Y, g y * (edgeInd G i y - d) := by
        have h1 : f i * (∑ y ∈ Y, g y * (edgeInd G i y - d)) / K = α i := by
          rw [← hr, mul_sum, sum_div]; refine sum_congr rfl fun y _ => by simp [W, mul_assoc]
        have h2 : 0 < f i * ∑ y ∈ Y, g y * (edgeInd G i y - d) := by
          have := mul_pos hαp hKpos; rw [← h1, div_mul_cancel₀ _ hKpos.ne'] at this; exact this
        exact pos_of_mul_pos_right h2 (hf.1 i)
      have hsplit : ∑ y ∈ Y, g y * (edgeInd G i y - d) = ∑ y ∈ Vi, g y - d * ∑ y ∈ Y, g y := by
        calc ∑ y ∈ Y, g y * (edgeInd G i y - d)
            = ∑ y ∈ Y, g y * edgeInd G i y - ∑ y ∈ Y, d * g y := by
              rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
          _ = ∑ y ∈ Vi, g y - d * ∑ y ∈ Y, g y := by
              rw [← mul_sum]; congr 1
              rw [sum_filter]; exact sum_congr rfl fun y _ => by unfold edgeInd; split_ifs <;> ring
      linarith
    have hVi_up : ∑ y ∈ Vi, g y ≤ M ^ η * (∑ y ∈ Vi, ν y) ^ (1 - η) := by
      have h1 := sum_le_card_mul_lp hσ1 (T := Vi) (fun y _ => hg.1 y)
      rw [show 1 - 1 / σ = η by dsimp [η]; rw [hσ]; field_simp; ring,
          show 1 / σ = 1 - η by dsimp [η]; rw [hσ]; field_simp] at h1
      have hcard : (Vi.card : ℝ) ^ η ≤ M ^ η :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hηp.le
      exact h1.trans (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (sum_nonneg fun y _ => Real.rpow_nonneg (hg.1 y) σ) _))
    have hνVi_pow : tbar ≤ (∑ y ∈ Vi, ν y) ^ (1 - η) := by
      have hMηp : 0 < M ^ η := Real.rpow_pos_of_pos hMp η
      have h1 := mul_le_mul_of_nonneg_left hg_low hd0.le
      have h2 : M ^ η * tbar ≤ M ^ η * (∑ y ∈ Vi, ν y) ^ (1 - η) := by
        dsimp [tbar]; linarith
      exact le_of_mul_le_mul_left h2 hMηp
    have htbar_pos : 0 ≤ tbar := by
      refine mul_nonneg hd0.le ?_
      dsimp [η]; rw [div_eq_mul_one_div]; exact hgap.le
    have hpow := Real.rpow_le_rpow htbar_pos hνVi_pow (show 0 ≤ 1 / (1 - η) by exact div_nonneg zero_le_one (by linarith))
    rw [← Real.rpow_mul (sum_nonneg fun y _ => Real.rpow_nonneg (hg.1 y) σ),
        mul_one_div_cancel (by linarith : 1 - η ≠ 0), Real.rpow_one] at hpow
    exact hpow
  exact ⟨hrow, hcol, h_i, h_ii, h_iii⟩

omit [Fintype V] in
/-- Lemma `ub-weights` (iv): extracting a large dense column subset `Y₀ ⊆ Y`. -/
lemma exists_dense_col_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hX : X.Nonempty) (_hY : Y.Nonempty)
    {ν : V → ℝ} (hν0 : ∀ y ∈ Y, 0 ≤ ν y) (hνsum : ∑ y ∈ Y, ν y = 1)
    {β q0 ε : ℝ} (hε : 0 < ε)
    (htail : ∀ T ⊆ Y, T.Nonempty → ∑ y ∈ T, ν y ≤ ((T.card : ℝ) / (Y.card : ℝ)) ^ (1 - β))
    (hrow : ∀ i ∈ X, q0 ≤ ∑ y ∈ Y.filter (G.Adj i), ν y) :
    ∃ Y₀ ⊆ Y, Y₀.Nonempty ∧
      (q0 - ε) * (X.card : ℝ) * (Y₀.card : ℝ) ≤ ∑ i ∈ X, ∑ y ∈ Y₀, edgeInd G i y ∧
      ε / (1 + ε) ≤ ((Y₀.card : ℝ) / (Y.card : ℝ)) ^ (1 - β) := by
  have hXp : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  let t : V → ℝ := fun y => (∑ i ∈ X, edgeInd G i y) / (X.card : ℝ)
  let tbar : ℝ := ∑ y ∈ Y, ν y * t y
  have ht0 : ∀ y ∈ Y, 0 ≤ t y := fun y _ =>
    div_nonneg (sum_nonneg fun i _ => by unfold edgeInd; split_ifs <;> norm_num) hXp.le
  have ht1 : ∀ y ∈ Y, t y ≤ 1 := fun y _ => by
    rw [div_le_one hXp]
    calc ∑ i ∈ X, edgeInd G i y ≤ ∑ _i ∈ X, (1 : ℝ) :=
          sum_le_sum fun i _ => by unfold edgeInd; split_ifs <;> norm_num
      _ = (X.card : ℝ) := by simp
  have htbar_0 : 0 ≤ tbar := sum_nonneg fun y hy => mul_nonneg (hν0 y hy) (ht0 y hy)
  have htbar_ge : q0 ≤ tbar := by
    have havg : (X.card : ℝ) * q0 ≤ ∑ i ∈ X, ∑ y ∈ Y.filter (G.Adj i), ν y := by
      calc (X.card : ℝ) * q0 = ∑ _i ∈ X, q0 := by simp
        _ ≤ _ := sum_le_sum hrow
    have hswap : ∑ i ∈ X, ∑ y ∈ Y.filter (G.Adj i), ν y = (X.card : ℝ) * tbar := by
      dsimp [tbar, t]; rw [mul_sum]
      calc ∑ i ∈ X, ∑ y ∈ Y.filter (G.Adj i), ν y
          = ∑ i ∈ X, ∑ y ∈ Y, ν y * edgeInd G i y := by
            refine sum_congr rfl fun i _ => ?_
            rw [sum_filter]; exact sum_congr rfl fun y _ => by unfold edgeInd; split_ifs <;> ring
        _ = ∑ y ∈ Y, ∑ i ∈ X, ν y * edgeInd G i y := sum_comm
        _ = ∑ y ∈ Y, (X.card : ℝ) * (ν y * ((∑ i ∈ X, edgeInd G i y) / (X.card : ℝ))) := by
            refine sum_congr rfl fun y _ => ?_
            rw [← mul_sum, mul_left_comm, mul_div_cancel₀ _ hXp.ne']
    nlinarith
  let Y₀ := Y.filter fun y => tbar - ε ≤ t y
  have hY₀Y : Y₀ ⊆ Y := filter_subset _ _
  have hν_split : ∑ y ∈ Y \ Y₀, ν y = 1 - ∑ y ∈ Y₀, ν y := by
    rw [sum_sdiff_eq_sub hY₀Y, hνsum]
  have hmarkov : tbar ≤ ∑ y ∈ Y₀, ν y + (1 - ∑ y ∈ Y₀, ν y) * (tbar - ε) := by
    have h1 : tbar = ∑ y ∈ Y₀, ν y * t y + ∑ y ∈ Y \ Y₀, ν y * t y := by
      rw [add_comm, sum_sdiff hY₀Y]
    have h2 : ∑ y ∈ Y₀, ν y * t y ≤ ∑ y ∈ Y₀, ν y :=
      sum_le_sum fun y hy => by nlinarith [hν0 y (hY₀Y hy), ht1 y (hY₀Y hy)]
    have h3 : ∑ y ∈ Y \ Y₀, ν y * t y ≤ ∑ y ∈ Y \ Y₀, ν y * (tbar - ε) := by
      refine sum_le_sum fun y hy => ?_
      rw [mem_sdiff] at hy
      have hlt : t y < tbar - ε := not_le.mp fun h => hy.2 (mem_filter.mpr ⟨hy.1, h⟩)
      exact mul_le_mul_of_nonneg_left hlt.le (hν0 y hy.1)
    rw [← sum_mul, hν_split] at h3
    linarith
  have hνY₀_ge : ε / (1 + ε) ≤ ∑ y ∈ Y₀, ν y := by
    rw [div_le_iff₀ (by linarith : 0 < 1 + ε)]
    have hνY₀_0 : 0 ≤ ∑ y ∈ Y₀, ν y := sum_nonneg fun y hy => hν0 y (hY₀Y hy)
    nlinarith
  have hY₀ne : Y₀.Nonempty := by
    by_contra he; rw [not_nonempty_iff_eq_empty] at he
    rw [he, sum_empty] at hνY₀_ge
    linarith [div_pos hε (by linarith : 0 < 1 + ε)]
  have hdens : (q0 - ε) * (X.card : ℝ) * (Y₀.card : ℝ) ≤ ∑ i ∈ X, ∑ y ∈ Y₀, edgeInd G i y := by
    rw [sum_comm]
    calc (q0 - ε) * (X.card : ℝ) * (Y₀.card : ℝ)
        = ∑ _y ∈ Y₀, (q0 - ε) * (X.card : ℝ) := by simp; ring
      _ ≤ ∑ y ∈ Y₀, ∑ i ∈ X, edgeInd G i y := by
          refine sum_le_sum fun y hy => ?_
          have hty : tbar - ε ≤ t y := (mem_filter.mp hy).2
          have hty' : (tbar - ε) * (X.card : ℝ) ≤ ∑ i ∈ X, edgeInd G i y := by
            have := mul_le_mul_of_nonneg_right hty hXp.le
            dsimp [t] at this; rwa [div_mul_cancel₀ _ hXp.ne'] at this
          nlinarith
  exact ⟨Y₀, hY₀Y, hY₀ne, hdens, hνY₀_ge.trans (htail Y₀ hY₀Y hY₀ne)⟩

end Weights

end C17a
