module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.Compact
public import C17a.Local

@[expose] public section

namespace C17a

open scoped BigOperators
open Finset

section Score

variable {V : Type*} [DecidableEq V]

/-- A pair `(X, Y)` of disjoint nonempty vertex sets is `(k, l, t)`-free if `X ∪ Y` has no red
    `K_k`, `Y` has no blue `K_l`, and `X` has no blue `K_t`. -/
def IsFreePair (G : SimpleGraph V) (X Y : Finset V) (k l t : ℕ) : Prop :=
  Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
  (∀ s ⊆ X ∪ Y, ¬ G.IsNClique k s) ∧
  (∀ s ⊆ Y, ¬ Gᶜ.IsNClique l s) ∧
  (∀ s ⊆ X, ¬ Gᶜ.IsNClique t s)

lemma IsFreePair.k_ne_one {G : SimpleGraph V} {X Y : Finset V} {k l t : ℕ}
    (h : IsFreePair G X Y k l t) : k ≠ 1 := by
  rintro rfl
  obtain ⟨x, hx⟩ := h.2.1
  exact h.2.2.2.1 {x} (singleton_subset_iff.mpr (mem_union_left Y hx)) (by simp [SimpleGraph.isNClique_iff])

lemma IsFreePair.l_ne_one {G : SimpleGraph V} {X Y : Finset V} {k l t : ℕ}
    (h : IsFreePair G X Y k l t) : l ≠ 1 := by
  rintro rfl
  obtain ⟨y, hy⟩ := h.2.2.1
  exact h.2.2.2.2.1 {y} (singleton_subset_iff.mpr hy) (by simp [SimpleGraph.isNClique_iff])

lemma IsFreePair.t_ne_one {G : SimpleGraph V} {X Y : Finset V} {k l t : ℕ}
    (h : IsFreePair G X Y k l t) : t ≠ 1 := by
  rintro rfl
  obtain ⟨x, hx⟩ := h.2.1
  exact h.2.2.2.2.2 {x} (singleton_subset_iff.mpr hx) (by simp [SimpleGraph.isNClique_iff])

lemma IsFreePair.mono {G : SimpleGraph V} {X Y U W : Finset V} {k l t : ℕ}
    (h : IsFreePair G X Y k l t) (hU : U ⊆ X) (hW : W ⊆ Y) (hUne : U.Nonempty) (hWne : W.Nonempty) :
    IsFreePair G U W k l t :=
  ⟨h.1.mono hU hW, hUne, hWne,
   fun s hs => h.2.2.2.1 s (hs.trans (union_subset_union hU hW)),
   fun s hs => h.2.2.2.2.1 s (hs.trans hW),
   fun s hs => h.2.2.2.2.2 s (hs.trans hU)⟩

lemma IsFreePair.red_step {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k l t : ℕ}
    (h : IsFreePair G X Y k l t) (hk : 1 ≤ k) {v : V} (hv : v ∈ X)
    (hUne : (X.filter (G.Adj v)).Nonempty) (hVne : (Y.filter (G.Adj v)).Nonempty) :
    IsFreePair G (X.filter (G.Adj v)) (Y.filter (G.Adj v)) (k - 1) l t := by
  refine ⟨h.1.mono (filter_subset _ _) (filter_subset _ _), hUne, hVne, ?_,
    fun s hs => h.2.2.2.2.1 s (hs.trans (filter_subset _ _)),
    fun s hs => h.2.2.2.2.2 s (hs.trans (filter_subset _ _))⟩
  intro s hs hcl
  have hv_notin : v ∉ s := fun hvs => by
    have := hs hvs
    simp only [mem_union, mem_filter] at this
    rcases this with ⟨_, ha⟩ | ⟨_, ha⟩ <;> exact G.ne_of_adj ha rfl
  have hsub : insert v s ⊆ X ∪ Y := by
    refine insert_subset (mem_union_left Y hv) (hs.trans (union_subset_union (filter_subset _ _) (filter_subset _ _)))
  have hcl' : G.IsNClique k (insert v s) := by
    rw [SimpleGraph.isNClique_iff] at hcl ⊢
    refine ⟨?_, by rw [card_insert_of_notMem hv_notin, hcl.2]; omega⟩
    rw [coe_insert, SimpleGraph.isClique_insert]
    refine ⟨hcl.1, fun u hu _ => ?_⟩
    have := hs hu
    simp only [mem_union, mem_filter] at this
    rcases this with ⟨_, ha⟩ | ⟨_, ha⟩ <;> exact ha
  exact h.2.2.2.1 (insert v s) hsub hcl'

lemma IsFreePair.blue_step {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k l t : ℕ}
    (h : IsFreePair G X Y k l t) (ht : 1 ≤ t) {v : V} (hv : v ∈ X)
    (hPne : ((X.erase v).filter (fun u => ¬ G.Adj v u)).Nonempty) :
    IsFreePair G ((X.erase v).filter (fun u => ¬ G.Adj v u)) Y k l (t - 1) := by
  have hPX : (X.erase v).filter (fun u => ¬ G.Adj v u) ⊆ X := (filter_subset _ _).trans (erase_subset _ _)
  refine ⟨h.1.mono_left hPX, hPne, h.2.2.1,
    fun s hs => h.2.2.2.1 s (hs.trans (union_subset_union_left hPX)),
    h.2.2.2.2.1, ?_⟩
  intro s hs hcl
  have hv_notin : v ∉ s := fun hvs => by
    have := hs hvs
    simp only [mem_filter, mem_erase] at this
    exact this.1.1 rfl
  have hsub : insert v s ⊆ X := insert_subset hv (hs.trans hPX)
  have hcl' : Gᶜ.IsNClique t (insert v s) := by
    rw [SimpleGraph.isNClique_iff] at hcl ⊢
    refine ⟨?_, by rw [card_insert_of_notMem hv_notin, hcl.2]; omega⟩
    rw [coe_insert, SimpleGraph.isClique_insert]
    refine ⟨hcl.1, fun u hu _ => ?_⟩
    have := hs hu
    simp only [mem_filter, mem_erase] at this
    exact ⟨Ne.symm this.1.1, this.2⟩
  exact h.2.2.2.2.2 (insert v s) hsub hcl'

/-- Nonnegative `L^q` unit sphere supported on `S`. -/
def LpSphere (S : Finset V) (q : ℝ) : Set (V → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ (∀ i ∉ S, f i = 0) ∧ ∑ i ∈ S, f i ^ q = 1}

lemma LpSphere_compact [Fintype V] (S : Finset V) {q : ℝ} (hq : 0 < q) : IsCompact (LpSphere S q) := by
  have hbox : IsCompact (Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have hc1 : IsClosed {f : V → ℝ | ∀ i, 0 ≤ f i} := by
      rw [show {f : V → ℝ | ∀ i, 0 ≤ f i} = ⋂ i, {f : V → ℝ | 0 ≤ f i} by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hc2 : IsClosed {f : V → ℝ | ∀ i ∉ S, f i = 0} := by
      rw [show {f : V → ℝ | ∀ i ∉ S, f i = 0} = ⋂ i, ⋂ (_ : i ∉ S), {f : V → ℝ | f i = 0} by ext; simp]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
    have hc3 : IsClosed {f : V → ℝ | ∑ i ∈ S, f i ^ q = 1} := by
      refine isClosed_eq (by fun_prop) continuous_const
    have hc : IsClosed ({f : V → ℝ | ∀ i, 0 ≤ f i} ∩ {f : V → ℝ | ∀ i ∉ S, f i = 0} ∩
        {f : V → ℝ | ∑ i ∈ S, f i ^ q = 1}) := (hc1.inter hc2).inter hc3
    convert hc using 1; ext f; simp [LpSphere, and_assoc]
  · intro f ⟨hf0, _, hsum⟩ i _
    refine ⟨hf0 i, ?_⟩
    by_cases hi : i ∈ S
    · have hle : f i ^ q ≤ 1 := by
        rw [← hsum]
        exact single_le_sum (fun j _ => Real.rpow_nonneg (hf0 j) q) hi
      by_contra hgt
      push Not at hgt
      have : 1 < f i ^ q := Real.one_lt_rpow hgt hq
      linarith
    · linarith [‹∀ i ∉ S, f i = 0› i hi]

lemma LpSphere_nonempty {S : Finset V} (hS : S.Nonempty) {q : ℝ} (hq : 0 < q) :
    (LpSphere S q).Nonempty := by
  let c : ℝ := (S.card : ℝ) ^ (-(1 / q))
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  refine ⟨fun i => if i ∈ S then c else 0, fun i => by dsimp; split_ifs <;> positivity,
    fun i hi => by dsimp; rw [ite_eq_right_iff.mpr fun h => (hi h).elim], ?_⟩
  have hsq : ∑ i ∈ S, (if i ∈ S then c else 0) ^ q = ∑ _i ∈ S, c ^ q :=
    sum_congr rfl fun i hi => by simp [hi]
  dsimp only
  rw [hsq, sum_const, nsmul_eq_mul]
  rw [← Real.rpow_mul hcard.le, show -(1 / q) * q = -1 by field_simp, Real.rpow_neg_one]
  exact mul_inv_cancel₀ hcard.ne'

/-- Edge indicator `h_{iy}` (1 if red, 0 if blue). -/
def edgeInd (G : SimpleGraph V) [DecidableRel G.Adj] (i y : V) : ℝ :=
  if G.Adj i y then 1 else 0

/-- Bilinear form `∑_{i ∈ X, y ∈ Y} f_i g_y (h_{iy} - d)`. -/
def bilForm (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) (X Y : Finset V)
    (f g : V → ℝ) : ℝ :=
  ∑ i ∈ X, ∑ y ∈ Y, f i * g y * (edgeInd G i y - d)

/-- `K(X, Y)` maximization score. -/
noncomputable def scoreK (G : SimpleGraph V) [DecidableRel G.Adj] (d ρ σ : ℝ)
    (X Y : Finset V) : ℝ :=
  sSup ((fun fg : (V → ℝ) × (V → ℝ) => bilForm G d X Y fg.1 fg.2) '' (LpSphere X ρ ×ˢ LpSphere Y σ))

/-- `Φ(X, Y) = |Y|^{1 - 1/β} (K(X, Y)_+)^τ` for nonempty `X, Y`, else `0`. -/
noncomputable def scorePhi (G : SimpleGraph V) [DecidableRel G.Adj] (d τ β ρ σ : ℝ)
    (X Y : Finset V) : ℝ :=
  if X.Nonempty ∧ Y.Nonempty then
    (Y.card : ℝ) ^ (1 - 1 / β) * (max (scoreK G d ρ σ X Y) 0) ^ τ
  else 0

omit [DecidableEq V] in
lemma bilForm_continuous (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) (X Y : Finset V) :
    Continuous (fun fg : (V → ℝ) × (V → ℝ) => bilForm G d X Y fg.1 fg.2) := by
  unfold bilForm; fun_prop

lemma exists_scoreK_max [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ f ∈ LpSphere X ρ, ∃ g ∈ LpSphere Y σ, bilForm G d X Y f g = scoreK G d ρ σ X Y := by
  have hcomp := (LpSphere_compact X hρ).prod (LpSphere_compact Y hσ)
  have hne := (LpSphere_nonempty hX hρ).prod (LpSphere_nonempty hY hσ)
  obtain ⟨⟨f, g⟩, hmem, hmax⟩ := hcomp.exists_isMaxOn hne (bilForm_continuous G d X Y).continuousOn
  refine ⟨f, hmem.1, g, hmem.2, ?_⟩
  apply le_antisymm
  · exact le_csSup (hcomp.image (bilForm_continuous G d X Y)).bddAbove ⟨(f, g), hmem, rfl⟩
  · exact csSup_le (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hmax hp)

lemma bilForm_le_scoreK [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) {X Y : Finset V} {f g : V → ℝ}
    (hf : f ∈ LpSphere X ρ) (hg : g ∈ LpSphere Y σ) :
    bilForm G d X Y f g ≤ scoreK G d ρ σ X Y :=
  le_csSup (((LpSphere_compact X hρ).prod (LpSphere_compact Y hσ)).image
    (bilForm_continuous G d X Y)).bddAbove ⟨(f, g), ⟨hf, hg⟩, rfl⟩

/-- Scaling inequality: for arbitrary nonnegative `f, g` with positive `L^ρ, L^σ` norms on `X, Y`. -/
lemma bilForm_le_scoreK_mul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) {X Y : Finset V} {f g : V → ℝ}
    (hf0 : ∀ i ∈ X, 0 ≤ f i) (hg0 : ∀ y ∈ Y, 0 ≤ g y) :
    bilForm G d X Y f g ≤
      max (scoreK G d ρ σ X Y) 0 * (∑ i ∈ X, f i ^ ρ) ^ (1 / ρ) * (∑ y ∈ Y, g y ^ σ) ^ (1 / σ) := by
  let a := ∑ i ∈ X, f i ^ ρ
  let b := ∑ y ∈ Y, g y ^ σ
  have ha0 : 0 ≤ a := sum_nonneg fun i hi => Real.rpow_nonneg (hf0 i hi) ρ
  have hb0 : 0 ≤ b := sum_nonneg fun y hy => Real.rpow_nonneg (hg0 y hy) σ
  rcases eq_or_lt_of_le ha0 with ha | ha
  · have hfz : ∀ i ∈ X, f i = 0 := fun i hi => by
      have hle : f i ^ ρ = 0 := le_antisymm
        (by rw [ha]; exact single_le_sum (fun j hj => Real.rpow_nonneg (hf0 j hj) ρ) hi)
        (Real.rpow_nonneg (hf0 i hi) ρ)
      exact (Real.rpow_eq_zero (hf0 i hi) hρ.ne').mp hle
    have : bilForm G d X Y f g = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun _ _ => by simp [hfz i hi]
    rw [this]; positivity
  rcases eq_or_lt_of_le hb0 with hb | hb
  · have hgz : ∀ y ∈ Y, g y = 0 := fun y hy => by
      have hle : g y ^ σ = 0 := le_antisymm
        (by rw [hb]; exact single_le_sum (fun j hj => Real.rpow_nonneg (hg0 j hj) σ) hy)
        (Real.rpow_nonneg (hg0 y hy) σ)
      exact (Real.rpow_eq_zero (hg0 y hy) hσ.ne').mp hle
    have : bilForm G d X Y f g = 0 :=
      sum_eq_zero fun _ _ => sum_eq_zero fun y hy => by simp [hgz y hy]
    rw [this]; positivity
  let f' : V → ℝ := fun i => if i ∈ X then f i / a ^ (1 / ρ) else 0
  let g' : V → ℝ := fun y => if y ∈ Y then g y / b ^ (1 / σ) else 0
  have hap : 0 < a ^ (1 / ρ) := Real.rpow_pos_of_pos ha _
  have hbp : 0 < b ^ (1 / σ) := Real.rpow_pos_of_pos hb _
  have hf' : f' ∈ LpSphere X ρ := by
    refine ⟨fun i => by dsimp [f']; split_ifs with hi; exact div_nonneg (hf0 i hi) hap.le; rfl,
      fun i hi => by simp [f', hi], ?_⟩
    have hsq : ∑ i ∈ X, f' i ^ ρ = ∑ i ∈ X, f i ^ ρ / a :=
      sum_congr rfl fun i hi => by
        simp only [f', hi, ↓reduceIte, Real.div_rpow (hf0 i hi) hap.le, ← Real.rpow_mul ha.le,
          one_div_mul_cancel hρ.ne', Real.rpow_one]
    rw [hsq, ← sum_div, div_self ha.ne']
  have hg' : g' ∈ LpSphere Y σ := by
    refine ⟨fun y => by dsimp [g']; split_ifs with hy; exact div_nonneg (hg0 y hy) hbp.le; rfl,
      fun y hy => by simp [g', hy], ?_⟩
    have hsq : ∑ y ∈ Y, g' y ^ σ = ∑ y ∈ Y, g y ^ σ / b :=
      sum_congr rfl fun y hy => by
        simp only [g', hy, ↓reduceIte, Real.div_rpow (hg0 y hy) hbp.le, ← Real.rpow_mul hb.le,
          one_div_mul_cancel hσ.ne', Real.rpow_one]
    rw [hsq, ← sum_div, div_self hb.ne']
  have hle := bilForm_le_scoreK G d hρ hσ hf' hg'
  have hscale : bilForm G d X Y f g = bilForm G d X Y f' g' * a ^ (1 / ρ) * b ^ (1 / σ) := by
    simp only [bilForm, sum_mul]
    refine sum_congr rfl fun i hi => sum_congr rfl fun y hy => ?_
    simp only [f', g', hi, hy, ↓reduceIte]
    field_simp
  rw [hscale, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle.trans (le_max_left _ _)) (mul_nonneg hap.le hbp.le)

omit [DecidableEq V] in
/-- First-order optimality on the nonnegative `L^q` unit sphere (via local extremum). -/
lemma lp_sphere_foc {S : Finset V} {q : ℝ} (hq : 1 < q) {f s : V → ℝ}
    (hf : f ∈ LpSphere S q)
    (hmax : ∀ u ∈ LpSphere S q, ∑ i ∈ S, u i * s i ≤ ∑ i ∈ S, f i * s i)
    (_hK : 0 < ∑ i ∈ S, f i * s i) :
    ∀ i ∈ S, f i * s i = (∑ j ∈ S, f j * s j) * f i ^ q := by
  classical
  let K := ∑ j ∈ S, f j * s j
  intro i₀ hi₀
  rcases eq_or_lt_of_le (hf.1 i₀) with hfi | hfi
  · rw [← hfi, zero_mul, Real.zero_rpow (by linarith : q ≠ 0), mul_zero]
  -- Consider u_t with u_t(i₀) = f(i₀) + t, u_t(j) = f(j) for j ≠ i₀, normalized.
  -- φ(t) = (K + t * s i₀) * (1 + (f i₀ + t)^q - f i₀^q)^(-1/q) attains a local max at t = 0.
  let φ : ℝ → ℝ := fun t => (K + t * s i₀) * (1 + (f i₀ + t) ^ q - f i₀ ^ q) ^ (-(1 / q))
  have hloc : IsLocalMax φ 0 := by
    change ∀ᶠ t in nhds 0, φ t ≤ φ 0
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hfi] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hft : 0 < f i₀ + t := by linarith [(abs_lt.mp ht).1]
    have hN : 0 < 1 + (f i₀ + t) ^ q - f i₀ ^ q := by
      have hrest : 0 ≤ ∑ j ∈ S.erase i₀, f j ^ q := sum_nonneg fun j _ => Real.rpow_nonneg (hf.1 j) q
      have hsplit := hf.2.2
      rw [← add_sum_erase S (fun j => f j ^ q) hi₀] at hsplit
      have : 0 < (f i₀ + t) ^ q := Real.rpow_pos_of_pos hft q
      linarith
    let N := 1 + (f i₀ + t) ^ q - f i₀ ^ q
    let u : V → ℝ := fun j => if j = i₀ then (f i₀ + t) / N ^ (1 / q) else f j / N ^ (1 / q)
    have hNp : 0 < N ^ (1 / q) := Real.rpow_pos_of_pos hN _
    have hu : u ∈ LpSphere S q := by
      refine ⟨fun j => by dsimp [u]; split_ifs; exact div_nonneg hft.le hNp.le; exact div_nonneg (hf.1 j) hNp.le,
        fun j hj => by
          dsimp [u]
          have hne : j ≠ i₀ := fun he => hj (he ▸ hi₀)
          simp [hne, hf.2.1 j hj], ?_⟩
      rw [← add_sum_erase S _ hi₀]
      simp only [u, ↓reduceIte, Real.div_rpow hft.le hNp.le]
      have h2 : ∑ x ∈ S.erase i₀, (if x = i₀ then (f i₀ + t) / N ^ (1 / q) else f x / N ^ (1 / q)) ^ q =
          (∑ x ∈ S.erase i₀, f x ^ q) / (N ^ (1 / q)) ^ q := by
        rw [sum_div]
        refine sum_congr rfl fun x hx => ?_
        have hne : x ≠ i₀ := ne_of_mem_erase hx
        simp only [hne, ↓reduceIte]
        exact Real.div_rpow (hf.1 x) hNp.le q
      rw [h2, ← add_div, ← Real.rpow_mul hN.le, one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one]
      have hsplit := hf.2.2
      rw [← add_sum_erase S (fun j => f j ^ q) hi₀] at hsplit
      rw [show (f i₀ + t) ^ q + ∑ x ∈ S.erase i₀, f x ^ q = N by dsimp [N]; linarith, div_self hN.ne']
    have hle := hmax u hu
    have hus : ∑ j ∈ S, u j * s j = (K + t * s i₀) / N ^ (1 / q) := by
      rw [← add_sum_erase S _ hi₀]
      dsimp only [u]; simp only [↓reduceIte]
      have h2 : ∑ x ∈ S.erase i₀, (if x = i₀ then (f i₀ + t) / N ^ (1 / q) else f x / N ^ (1 / q)) * s x =
          (∑ x ∈ S.erase i₀, f x * s x) / N ^ (1 / q) := by
        rw [sum_div]
        refine sum_congr rfl fun x hx => ?_
        have hne : x ≠ i₀ := ne_of_mem_erase hx
        simp [hne, div_mul_eq_mul_div]
      rw [h2, div_mul_eq_mul_div, ← add_div]
      have hsplit : K = f i₀ * s i₀ + ∑ x ∈ S.erase i₀, f x * s x := (add_sum_erase S _ hi₀).symm
      congr 1; linarith
    dsimp only [φ]
    simp only [zero_mul, add_zero, add_sub_cancel_right, Real.one_rpow, mul_one]
    rw [Real.rpow_neg hN.le, ← div_eq_mul_inv, ← hus]
    exact hle
  have hd1 : HasDerivAt (fun t => K + t * s i₀) (s i₀) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) K).add ((hasDerivAt_id 0).mul_const (s i₀))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp) |>.congr_deriv (by ring)
  have hd_in : HasDerivAt (fun t => 1 + (f i₀ + t) ^ q - f i₀ ^ q) (q * f i₀ ^ (q - 1)) 0 := by
    have ha : HasDerivAt (fun t => f i₀ + t) 1 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (f i₀)).add (hasDerivAt_id 0)
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp) |>.congr_deriv (by ring)
    have hb := (ha.rpow_const (p := q) (Or.inl (by linarith [hfi] : f i₀ + 0 ≠ 0)))
    have hc := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hb).sub (hasDerivAt_const 0 (f i₀ ^ q))
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp) |>.congr_deriv ?_
    simp
  have hd2 : HasDerivAt (fun t => (1 + (f i₀ + t) ^ q - f i₀ ^ q) ^ (-(1 / q)))
      (-(f i₀ ^ (q - 1))) 0 := by
    have h := hd_in.rpow_const (p := -(1 / q)) (Or.inl (by norm_num : (1 + (f i₀ + 0) ^ q - f i₀ ^ q : ℝ) ≠ 0))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp) |>.congr_deriv ?_
    simp only [add_zero, add_sub_cancel_right, Real.one_rpow, mul_one]
    have hq0 : q ≠ 0 := by linarith
    field_simp
  have hdφ : HasDerivAt φ (s i₀ * (1 + (f i₀ + 0) ^ q - f i₀ ^ q) ^ (-(1 / q)) +
      (K + 0 * s i₀) * (-(f i₀ ^ (q - 1)))) 0 :=
    (hd1.mul hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hzero := hloc.hasDerivAt_eq_zero hdφ
  simp only [zero_mul, add_zero, add_sub_cancel_right, Real.one_rpow, mul_one] at hzero
  have hs_eq : s i₀ = K * f i₀ ^ (q - 1) := by linarith
  rw [hs_eq]
  have hpow : f i₀ * f i₀ ^ (q - 1) = f i₀ ^ q := by
    rw [show f i₀ * f i₀ ^ (q - 1) = f i₀ ^ (1 : ℝ) * f i₀ ^ (q - 1) by rw [Real.rpow_one],
        ← Real.rpow_add hfi]; ring_nf
  calc f i₀ * (K * f i₀ ^ (q - 1)) = K * (f i₀ * f i₀ ^ (q - 1)) := by ring
    _ = K * f i₀ ^ q := by rw [hpow]

end Score

end C17a
