module

public import C17a.Step
public import C17a.LocalStep

@[expose] public section

namespace C17a

open scoped BigOperators
open Finset Filter Topology

/-- Linear Ramsey exponent bound `log |S| ≤ a*k + b*l + γ*N + o(N)` uniformly for `1 ≤ k, l ≤ N`. -/
def IsRamseyExpBound (a b γ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k l : ℕ),
      1 ≤ k → k ≤ N → 1 ≤ l → l ≤ N → IsFreeSet G S k l → S.Nonempty →
      Real.log (S.card : ℝ) ≤ a * (k : ℝ) + b * (l : ℝ) + γ * (N : ℝ) + ε * (N : ℝ)

/-- Linear Ramsey exponent bound at red density `≥ p`. -/
def IsDensityExpBound (p α θ γ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) (k l : ℕ),
      1 ≤ k → k ≤ N → 1 ≤ l → l ≤ N → IsFreeSet G S k l → HasRedDensity G S p →
      Real.log (S.card : ℝ) ≤ α * (k : ℝ) + θ * (l : ℝ) + γ * (N : ℝ) + ε * (N : ℝ)

/-- Pair bound `(w, A*k + b*l + C*t + γ*N)` at density `p`. -/
def IsPairBound (p w A b C γ : ℝ) : Prop :=
  ∀ ξ : ℕ → ℝ, (∀ N, 0 ≤ ξ N) → Tendsto ξ atTop (nhds 0) →
  ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X Y : Finset (Fin n)) (k l t : ℕ),
      1 ≤ k → k ≤ N → 1 ≤ l → l ≤ N → 1 ≤ t → t ≤ N →
      IsFreePair G X Y k l t →
      (p - ξ N) * (X.card : ℝ) * (Y.card : ℝ) ≤ ∑ i ∈ X, ∑ y ∈ Y, edgeInd G i y →
      w * Real.log (X.card : ℝ) + Real.log (Y.card : ℝ) ≤
        A * (k : ℝ) + b * (l : ℝ) + C * (t : ℝ) + γ * (N : ℝ) + ε * (N : ℝ)

lemma IsRamseyExpBound.mono {a b γ a' b' γ' : ℝ}
    (h : IsRamseyExpBound a b γ) (ha : a ≤ a') (hb : b ≤ b') (hγ : γ ≤ γ') :
    IsRamseyExpBound a' b' γ' := by
  intro ε hε
  filter_upwards [h ε hε] with N hN n G S k l hk1 hkN hl1 hlN hfree hSne
  have := hN n G S k l hk1 hkN hl1 hlN hfree hSne
  nlinarith [show (0 : ℝ) ≤ k by positivity, show (0 : ℝ) ≤ l by positivity, show (0 : ℝ) ≤ N by positivity]

lemma IsDensityExpBound.mono {p α θ γ α' θ' γ' : ℝ}
    (h : IsDensityExpBound p α θ γ) (hα : α ≤ α') (hθ : θ ≤ θ') (hγ : γ ≤ γ') :
    IsDensityExpBound p α' θ' γ' := by
  intro ε hε
  filter_upwards [h ε hε] with N hN n G _ S k l hk1 hkN hl1 hlN hfree hd
  have := hN n G S k l hk1 hkN hl1 hlN hfree hd
  nlinarith [show (0 : ℝ) ≤ k by positivity, show (0 : ℝ) ≤ l by positivity, show (0 : ℝ) ≤ N by positivity]

lemma IsDensityExpBound.mono_p {p p' α θ γ : ℝ} (h : IsDensityExpBound p α θ γ) (hpp : p ≤ p') :
    IsDensityExpBound p' α θ γ := by
  intro ε hε
  filter_upwards [h ε hε] with N hN n G _ S k l hk1 hkN hl1 hlN hfree hd
  refine hN n G S k l hk1 hkN hl1 hlN hfree ⟨hd.1, ?_⟩
  exact (mul_le_mul_of_nonneg_right hpp (Nat.cast_nonneg _)).trans hd.2

lemma IsRamseyExpBound.swap {a b γ : ℝ} (h : IsRamseyExpBound a b γ) :
    IsRamseyExpBound b a γ := by
  intro ε hε
  filter_upwards [h ε hε] with N hN n G S k l hk1 hkN hl1 hlN hfree hSne
  have hfree' : IsFreeSet Gᶜ S l k := ⟨hfree.2, by simpa [compl_compl] using hfree.1⟩
  have := hN n Gᶜ S l k hl1 hlN hk1 hkN hfree' hSne
  linarith

/-- Helper: `S.card < Nat.choose (k + l - 2) (k - 1)` for `(k, l)`-free sets (Erdős–Szekeres). -/
lemma IsFreeSet.card_le_choose {V : Type*} [DecidableEq V] :
    ∀ s (G : SimpleGraph V) (S : Finset V) (k l : ℕ),
      k + l = s → 1 ≤ k → 1 ≤ l → IsFreeSet G S k l → S.card < Nat.choose (k + l - 2) (k - 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro G S k l hs hk hl hfree
    by_cases hk1 : k = 1
    · subst hk1
      by_contra h; push Not at h
      have hne : S.Nonempty := card_pos.mp (by rw [Nat.sub_self, Nat.choose_zero_right] at h; omega)
      obtain ⟨v, hv⟩ := hne
      exact hfree.1 {v} (singleton_subset_iff.mpr hv) (by simp [SimpleGraph.isNClique_iff])
    by_cases hl1 : l = 1
    · subst hl1
      by_contra h; push Not at h
      have hne : S.Nonempty := card_pos.mp (by rw [show k + 1 - 2 = k - 1 by omega, Nat.choose_self] at h; omega)
      obtain ⟨v, hv⟩ := hne
      exact hfree.2 {v} (singleton_subset_iff.mpr hv) (by simp [SimpleGraph.isNClique_iff])
    by_cases hS : S = ∅
    · simp [hS]; exact Nat.choose_pos (by omega)
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hS
    classical
    let R := (S.erase v).filter (G.Adj v)
    let B := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hR : IsFreeSet G R (k - 1) l := by
      refine ⟨fun c hc hcl => ?_, fun c hc => hfree.2 c (hc.trans ((filter_subset _ _).trans (erase_subset _ _)))⟩
      have hvn : v ∉ c := fun h => notMem_erase v S (mem_of_mem_filter v (hc h))
      refine hfree.1 (insert v c) (insert_subset hv (hc.trans ((filter_subset _ _).trans (erase_subset _ _)))) ?_
      rw [SimpleGraph.isNClique_iff] at hcl ⊢
      refine ⟨by rw [coe_insert, SimpleGraph.isClique_insert]; exact ⟨hcl.1, fun u hu _ => (mem_filter.mp (hc hu)).2⟩,
        by rw [card_insert_of_notMem hvn, hcl.2]; omega⟩
    have hB : IsFreeSet G B k (l - 1) := by
      refine ⟨fun c hc => hfree.1 c (hc.trans ((filter_subset _ _).trans (erase_subset _ _))), fun c hc hcl => ?_⟩
      have hvn : v ∉ c := fun h => notMem_erase v S (mem_of_mem_filter v (hc h))
      refine hfree.2 (insert v c) (insert_subset hv (hc.trans ((filter_subset _ _).trans (erase_subset _ _)))) ?_
      rw [SimpleGraph.isNClique_iff] at hcl ⊢
      refine ⟨by
        rw [coe_insert, SimpleGraph.isClique_insert]
        refine ⟨hcl.1, fun u hu _ => ?_⟩
        have hm := mem_filter.mp (hc hu)
        exact ⟨Ne.symm (ne_of_mem_erase hm.1), hm.2⟩,
        by rw [card_insert_of_notMem hvn, hcl.2]; omega⟩
    have hRc := ih (k - 1 + l) (by omega) G R (k - 1) l rfl (by omega) hl hR
    have hBc := ih (k + (l - 1)) (by omega) G B k (l - 1) rfl hk (by omega) hB
    have hpart : R.card + B.card = (S.erase v).card := card_filter_add_card_filter_not _
    have her : (S.erase v).card = S.card - 1 := card_erase_of_mem hv
    have hSc1 : 1 ≤ S.card := card_pos.mpr ⟨v, hv⟩
    have hpas : Nat.choose (k + l - 3) (k - 2) + Nat.choose (k + l - 3) (k - 1) = Nat.choose (k + l - 2) (k - 1) := by
      have ha1 : k + l - 2 = (k + l - 3) + 1 := by omega
      have hb1 : k - 1 = (k - 2) + 1 := by omega
      rw [ha1, hb1, Nat.choose_succ_succ]
    rw [show k - 1 + l - 2 = k + l - 3 by omega, show k - 1 - 1 = k - 2 by omega] at hRc
    rw [show k + (l - 1) - 2 = k + l - 3 by omega] at hBc
    omega

/-- Initial coarse Ramsey exponent bound `(log 2, log 2, 0)`. -/
lemma ramsey_bound_log2 : IsRamseyExpBound (Real.log 2) (Real.log 2) 0 := by
  intro ε hε
  filter_upwards with N n G S k l hk1 _ hl1 _ hfree hSne
  have hc := hfree.card_le_choose (k + l) G S k l rfl hk1 hl1
  have hpow : S.card ≤ 2 ^ (k + l) :=
    hc.le.trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hlog : Real.log (S.card : ℝ) ≤ (k + l : ℕ) * Real.log 2 := by
    calc Real.log (S.card : ℝ) ≤ Real.log ((2 ^ (k + l) : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hSne.card_pos) (by exact_mod_cast hpow)
      _ = (k + l : ℕ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
  push_cast at hlog
  have : 0 ≤ ε * (N : ℝ) := by positivity
  linarith

/-- Helper: `((N : ℝ) ^ (1/2)) * log N / N → 0`. -/
lemma tendsto_sqrt_mul_log_div :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ => (4 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hN1)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNp (1 / 4 : ℝ))
      rw [Real.log_rpow hNp] at h; linarith
    rw [div_le_div_iff₀ hNp (Real.rpow_pos_of_pos hNp _)]
    have hmul : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]; norm_num
    nlinarith [Real.rpow_pos_of_pos hNp (1 / 2 : ℝ), Real.rpow_pos_of_pos hNp (1 / 4 : ℝ)]

/-- Reduction of `IsPairBound` to an inductive score bound `log Φ ≤ T + ε*(N + k + t)`. -/
lemma pairBound_of_score_bound {p w A b C γ : ℝ} (hw : 0 < w)
    (hscore : ∀ ξ : ℕ → ℝ, (∀ N, 0 ≤ ξ N) → Tendsto ξ atTop (nhds 0) →
      ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
        let τ : ℝ := (N : ℝ) ^ (1 / 2 : ℝ)
        let β : ℝ := 1 - (N : ℝ) ^ (-(1 / 8 : ℝ))
        let d : ℝ := p - ξ N - (N : ℝ) ^ (-(1 / 8 : ℝ))
        let ρ : ℝ := τ / (τ - w)
        let σ : ℝ := β * τ / (β * τ - 1)
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X Y : Finset (Fin n)) (k l t : ℕ),
          1 ≤ k → k ≤ N → 1 ≤ l → l ≤ N → 1 ≤ t → t ≤ N →
          IsFreePair G X Y k l t → 0 < scorePhi G d τ β ρ σ X Y →
          Real.log (scorePhi G d τ β ρ σ X Y) ≤
            A * k + b * l + C * t + γ * N + ε * (N + k + t)) :
    IsPairBound p w A b C γ := by
  intro ξ hξ0 hξ ε hε
  filter_upwards [
    hscore ξ hξ0 hξ (ε / 4) (by linarith),
    eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * w + 4),
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_nat_rpow_neg (by norm_num : (0 : ℝ) < 1 / 8))).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1 - 0)),
    tendsto_sqrt_mul_log_div.eventually (Iio_mem_nhds (by linarith : 0 < 2 * ε))
  ] with N hN hN2 hτ_big hβ_half hlog_sm
  intro n G _ X Y k l t hk1 hkN hl1 hlN ht1 htN hfree hdens
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set τ : ℝ := (N : ℝ) ^ (1 / 2 : ℝ)
  set e : ℝ := (N : ℝ) ^ (-(1 / 8 : ℝ))
  set β : ℝ := 1 - e
  set d : ℝ := p - ξ N - e
  set ρ : ℝ := τ / (τ - w)
  set σ : ℝ := β * τ / (β * τ - 1)
  have hτ_ge : 2 * w + 4 ≤ τ := hτ_big
  have hβ_gt : 1 / 2 < β := hβ_half
  have hτ0 : 0 < τ := by linarith only [hτ_ge, hw]
  have hwτ : w < τ := by linarith only [hτ_ge, hw]
  have hβ0 : 0 < β := by linarith only [hβ_gt]
  have hβτ : 1 < β * τ := by nlinarith only [hβ_gt, hτ_ge, hw]
  have hep : 0 < e := Real.rpow_pos_of_pos hNp _
  have hdiff : p - ξ N - d = e := by dsimp [d]; ring
  have hphi_ge := scorePhi_ge_of_density G hτ0 hwτ hβ0 hβτ rfl rfl (by linarith : d ≤ p - ξ N)
    hfree.2.1 hfree.2.2.1 hdens
  rw [hdiff] at hphi_ge
  have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hfree.2.1.card_pos
  have hYc : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hfree.2.2.1.card_pos
  have hphi_pos : 0 < scorePhi G d τ β ρ σ X Y := lt_of_lt_of_le (by positivity) hphi_ge
  have hlog_ge : w * Real.log (X.card : ℝ) + Real.log (Y.card : ℝ) + τ * Real.log e ≤
      Real.log (scorePhi G d τ β ρ σ X Y) := by
    have := Real.log_le_log (by positivity) hphi_ge
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hYc.ne',
         Real.log_rpow hXc, Real.log_rpow hep] at this
  have hsc := hN n G X Y k l t hk1 hkN hl1 hlN ht1 htN hfree hphi_pos
  have hτe : -(τ * Real.log e) ≤ (ε / 4) * (N : ℝ) := by
    have h1 : Real.log e = -(1 / 8 : ℝ) * Real.log (N : ℝ) := by dsimp [e]; exact Real.log_rpow hNp _
    rw [h1]
    have h2 : τ * Real.log (N : ℝ) < 2 * ε * (N : ℝ) := (div_lt_iff₀ hNp).mp hlog_sm
    linarith
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have htN' : (t : ℝ) ≤ N := by exact_mod_cast htN
  nlinarith

/-- Generic score induction covering both `lem:ub-initial` and `lem:ub-change`. -/
lemma score_induct {p w x r A b C γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hw : 0 < w)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hxr : 0 < x + r)
    (hE : ∀ q ∈ Set.Icc x 1, Efn p w r A C q ≤ 0)
    (hpick : ∀ ξ : ℕ → ℝ, (∀ N, 0 ≤ ξ N) → Tendsto ξ atTop (nhds 0) →
      ∀ ε > 0, ∃ κ > 0, ∃ ψ : ℕ → ℝ, Tendsto ψ atTop (nhds 0) ∧
        ∀ᶠ N : ℕ in atTop,
          let τ : ℝ := (N : ℝ) ^ (1 / 2 : ℝ)
          let β : ℝ := 1 - (N : ℝ) ^ (-(1 / 8 : ℝ))
          let d : ℝ := p - ξ N - (N : ℝ) ^ (-(1 / 8 : ℝ))
          let ρ : ℝ := τ / (τ - w)
          let σ : ℝ := β * τ / (β * τ - 1)
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X Y : Finset (Fin n)) (k l t : ℕ),
            1 ≤ k → k ≤ N → 1 ≤ l → l ≤ N → 1 ≤ t → t ≤ N →
            IsFreePair G X Y k l t → IsMaxPair G d τ β ρ σ X Y →
            ∀ {f g : Fin n → ℝ}, f ∈ LpSphere X ρ → g ∈ LpSphere Y σ →
              bilForm G d X Y f g = scoreK G d ρ σ X Y → 0 < scoreK G d ρ σ X Y →
              (∀ i ∈ X, 0 < f i) → (∀ y ∈ Y, 0 < g y) →
              A * k + b * l + C * t + γ * N + ε * (N + k + t) < Real.log (scorePhi G d τ β ρ σ X Y) →
              ((Y.card : ℝ) / scorePhi G d τ β ρ σ X Y) ^ (1 / w) ≤ Real.exp (-κ * N) ∧
              ∃ v ∈ X, x - ψ N ≤ ∑ i ∈ (X.erase v).filter (fun j => ¬ G.Adj v j), f i ^ ρ) :
    IsPairBound p w A b C γ := by
  apply pairBound_of_score_bound hw
  intro ξ hξ0 hξ ε hε
  obtain ⟨κ, hκ, ψ, hψ, hpick_ev⟩ := hpick ξ hξ0 hξ ε hε
  filter_upwards [
    eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * w + 4),
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_nat_rpow_neg (by norm_num : (0 : ℝ) < 1 / 8))).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1 - 0)),
    local_step_phi.{0} hp0 hp1 hw hx0 hx1 hr0 hr1 hxr hE hκ hε hξ hψ,
    hpick_ev
  ] with N hN2 hτ_big hβ_half hloc hpv
  dsimp only at hloc hpv ⊢
  set τ : ℝ := (N : ℝ) ^ (1 / 2 : ℝ)
  set β : ℝ := 1 - (N : ℝ) ^ (-(1 / 8 : ℝ))
  set d : ℝ := p - ξ N - (N : ℝ) ^ (-(1 / 8 : ℝ))
  set ρ : ℝ := τ / (τ - w)
  set σ : ℝ := β * τ / (β * τ - 1)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ_ge : 2 * w + 4 ≤ τ := hτ_big
  have hβ_gt : 1 / 2 < β := hβ_half
  have hτ0 : 0 < τ := by linarith only [hτ_ge, hw]
  have hwτ : w < τ := by linarith only [hτ_ge, hw]
  have hβ0 : 0 < β := by linarith only [hβ_gt]
  have hβ1 : β < 1 := by dsimp [β]; linarith [Real.rpow_pos_of_pos hNp (-(1 / 8 : ℝ))]
  have hβτ : 1 < β * τ := by nlinarith only [hβ_gt, hτ_ge, hw]
  have hρ0 : 0 < ρ := div_pos hτ0 (sub_pos.mpr hwτ)
  have hσ0 : 0 < σ := div_pos (by nlinarith) (sub_pos.mpr hβτ)
  suffices key : ∀ s (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (X₀ Y₀ : Finset (Fin n)) (k l t : ℕ),
      k + t = s → 1 ≤ k → k ≤ N → 1 ≤ l → l ≤ N → 1 ≤ t → t ≤ N →
      IsFreePair G X₀ Y₀ k l t → 0 < scorePhi G d τ β ρ σ X₀ Y₀ →
      Real.log (scorePhi G d τ β ρ σ X₀ Y₀) ≤ A * k + b * l + C * t + γ * N + ε * (N + k + t) by
    intro n G _ X Y k l t hk1 hkN hl1 hlN ht1 htN hfree hpos
    exact key (k + t) n G X Y k l t rfl hk1 hkN hl1 hlN ht1 htN hfree hpos
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro n G _ X₀ Y₀ k l t hs hk1 hkN hl1 hlN ht1 htN hfree0 hpos0
    have hk2 : 2 ≤ k := have := hfree0.k_ne_one; by omega
    have ht2 : 2 ≤ t := have := hfree0.t_ne_one; by omega
    by_contra hviol; push Not at hviol
    obtain ⟨X, hXX₀, Y, hYY₀, hXne, hYne, hphi_ge, hmax, f, hf, g, hg, hKeq, hfpos, hgpos⟩ :=
      exists_maximal_pos_weights G hτ0 hβ0 hβ1 hρ0 hσ0 hpos0
    have hfree : IsFreePair G X Y k l t := hfree0.mono hXX₀ hYY₀ hXne hYne
    have hphi_pos : 0 < scorePhi G d τ β ρ σ X Y := lt_of_lt_of_le hpos0 hphi_ge
    have hKpos : 0 < scoreK G d ρ σ X Y := by
      by_contra hle; push Not at hle
      simp [scorePhi, hXne, hYne, max_eq_right hle, Real.zero_rpow hτ0.ne'] at hphi_pos
    have hviol' : A * k + b * l + C * t + γ * N + ε * (N + k + t) < Real.log (scorePhi G d τ β ρ σ X Y) :=
      lt_of_lt_of_le hviol (Real.log_le_log hpos0 hphi_ge)
    obtain ⟨hδ_le, v, hv, hq_ge⟩ :=
      hpv n G X Y k l t hk1 hkN hl1 hlN ht1 htN hfree hmax hf hg hKeq hKpos hfpos hgpos hviol'
    rcases hloc G hXne hYne hmax hf hg hKeq hKpos hfpos hgpos hδ_le v hv hq_ge with hred | hblue
    · let U := X.filter (G.Adj v)
      let V' := Y.filter (G.Adj v)
      have hposU : 0 < scorePhi G d τ β ρ σ U V' := lt_of_lt_of_le (by positivity) hred
      have hneU : U.Nonempty ∧ V'.Nonempty := by by_contra h; simp [scorePhi, h] at hposU
      have hih := ih (k - 1 + t) (by omega) n G U V' (k - 1) l t rfl (by omega) (by omega)
        hl1 hlN ht1 htN (hfree.red_step hk1 hv hneU.1 hneU.2) hposU
      have hlog := Real.log_le_log (by positivity) hred
      rw [Real.log_mul (Real.exp_pos _).ne' hphi_pos.ne', Real.log_exp] at hlog
      rw [Nat.cast_sub hk1, Nat.cast_one] at hih
      linarith
    · let P := (X.erase v).filter (fun j => ¬ G.Adj v j)
      have hposP : 0 < scorePhi G d τ β ρ σ P Y := lt_of_lt_of_le (by positivity) hblue
      have hneP : P.Nonempty := by by_contra h; simp [scorePhi, h] at hposP
      have hih := ih (k + (t - 1)) (by omega) n G P Y k l (t - 1) rfl hk1 hkN hl1 hlN
        (by omega) (by omega) (hfree.blue_step ht1 hv hneP) hposP
      have hlog := Real.log_le_log (by positivity) hblue
      rw [Real.log_mul (Real.exp_pos _).ne' hphi_pos.ne', Real.log_exp] at hlog
      rw [Nat.cast_sub ht1, Nat.cast_one] at hih
      linarith

/-- Lemma `lem:ub-initial`. -/
lemma ub_initial {p w r A b C γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hw : 0 < w) (hC : 0 ≤ C) (hr0 : 0 < r) (hr1 : r < 1)
    (hJ : IsRamseyExpBound A b γ)
    (hE : ∀ q ∈ Set.Icc 0 1, Efn p w r A C q ≤ 0) :
    IsPairBound p w A b C γ := by
  apply score_induct hp0 hp1 hw le_rfl one_pos hr0.le hr1 (by linarith) hE
  intro ξ _ _ ε hε
  refine ⟨ε / (2 * w), by positivity, fun _ => 0, tendsto_const_nhds, ?_⟩
  filter_upwards [hJ (ε / 2) (by linarith)] with N hJN
  dsimp only
  set τ : ℝ := (N : ℝ) ^ (1 / 2 : ℝ)
  set β : ℝ := 1 - (N : ℝ) ^ (-(1 / 8 : ℝ))
  set d : ℝ := p - ξ N - (N : ℝ) ^ (-(1 / 8 : ℝ))
  set ρ : ℝ := τ / (τ - w)
  set σ : ℝ := β * τ / (β * τ - 1)
  intro n G _ X Y k l t hk1 hkN hl1 hlN _ _ hfree _ f _ hf _ _ hKpos _ _ hviol
  have hYfree : IsFreeSet G Y k l := ⟨fun s hs => hfree.2.2.2.1 s (hs.trans subset_union_right), hfree.2.2.2.2.1⟩
  have hYlog := hJN n G Y k l hk1 hkN hl1 hlN hYfree hfree.2.2.1
  have hYc : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hfree.2.2.1.card_pos
  have hphi_pos : 0 < scorePhi G d τ β ρ σ X Y := by
    simp only [scorePhi, hfree.2.1, hfree.2.2.1, and_self, ↓reduceIte, max_eq_left hKpos.le]
    exact mul_pos (Real.rpow_pos_of_pos hYc _) (Real.rpow_pos_of_pos hKpos _)
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_def_of_pos (div_pos hYc hphi_pos)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div hYc.ne' hphi_pos.ne']
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hgap : (ε / 2) * N ≤ Real.log (scorePhi G d τ β ρ σ X Y) - Real.log (Y.card : ℝ) := by nlinarith
    rw [mul_one_div, div_le_iff₀ hw]
    have : -(ε / (2 * w)) * (N : ℝ) * w = -(ε / 2) * (N : ℝ) := by field_simp
    linarith
  · obtain ⟨v, hv⟩ := hfree.2.1
    refine ⟨v, hv, ?_⟩
    simp only [sub_zero]; exact sum_nonneg fun i _ => Real.rpow_nonneg (hf.1 i) _

/-- Lemma `lem:ub-change`. -/
lemma ub_change {p w0 A0 b0 C0 γ0 x α θ γ' Δ A C r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hw0 : 0 < w0) (hΔ : 0 < Δ)
    (hx0 : 0 < x) (hx1 : x < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hγ' : 0 ≤ γ')
    (hA : A0 + Δ * α ≤ A) (hC : C0 + Δ * θ ≤ C)
    (hP0 : IsPairBound p w0 A0 b0 C0 γ0)
    (hH : IsDensityExpBound (1 - x) α θ γ')
    (hE : ∀ q ∈ Set.Icc x 1, Efn p (w0 + Δ) r A C q ≤ 0) :
    IsPairBound p (w0 + Δ) A b0 C (γ0 + Δ * γ') := by
  let w := w0 + Δ
  have hw : 0 < w := by linarith
  apply score_induct hp0 hp1 hw hx0.le hx1 hr0 hr1 (by linarith) hE
  intro ξ hξ0 hξ ε hε
  let ef : ℕ → ℝ := fun N => (N : ℝ) ^ (-(1 / 8 : ℝ))
  let τf : ℕ → ℝ := fun N => (N : ℝ) ^ (1 / 2 : ℝ)
  let βf : ℕ → ℝ := fun N => 1 - ef N
  let df : ℕ → ℝ := fun N => p - ξ N - ef N
  let tbar_f : ℕ → ℝ := fun N => df N * (1 - 1 / (βf N * τf N) / (1 - Real.exp (-ef N)))
  let ξ' : ℕ → ℝ := fun N => max 0 (p - (tbar_f N ^ (1 / (1 - 1 / (βf N * τf N))) - ef N))
  have he_0 : Tendsto ef atTop (nhds 0) := tendsto_nat_rpow_neg (by norm_num)
  have hβ_1 : Tendsto βf atTop (nhds 1) := by simpa [βf] using tendsto_const_nhds.sub he_0
  have hd_p : Tendsto df atTop (nhds p) := by simpa [df] using (tendsto_const_nhds.sub hξ).sub he_0
  have hτ_top : Tendsto τf atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hη_0 : Tendsto (fun N => 1 / (βf N * τf N)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.pos_mul_atTop one_pos hβ_1 hτ_top)
  have hηe_0 : Tendsto (fun N => 1 / (βf N * τf N) / (1 - Real.exp (-ef N))) atTop (nhds 0) := by
    have h1 : Tendsto (fun N => (2 : ℝ) / (βf N * (N : ℝ) ^ (3 / 8 : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.pos_mul_atTop one_pos hβ_1
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop))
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
      have h0 : 1 + ef N + (ef N) ^ 2 / 2 ≤ Real.exp (ef N) := by
        simpa [Finset.sum_range_succ, Nat.factorial, add_assoc] using Real.sum_le_exp_of_nonneg hep.le 3
      have hexp_ge : ef N / 2 ≤ 1 - Real.exp (-ef N) := by
        have : Real.exp (-ef N) ≤ 1 - ef N / 2 := by
          rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]; nlinarith [sq_nonneg (ef N)]
        linarith
      have hτp : 0 < τf N := Real.rpow_pos_of_pos hNp _
      have hexp_pos : 0 < 1 - Real.exp (-ef N) := by linarith only [hexp_ge, hep]
      have hβp : 0 < βf N := by dsimp [βf]; linarith only [he1]
      refine ⟨div_nonneg (div_nonneg zero_le_one (mul_nonneg hβp.le hτp.le)) hexp_pos.le, ?_⟩
      have hprod : τf N * ef N = (N : ℝ) ^ (3 / 8 : ℝ) := by dsimp [τf, ef]; rw [← Real.rpow_add hNp]; norm_num
      rw [div_div, div_le_div_iff₀ (mul_pos (mul_pos hβp hτp) hexp_pos) (by positivity)]
      have : βf N * τf N * (ef N / 2) = βf N * (N : ℝ) ^ (3 / 8 : ℝ) / 2 := by rw [← hprod]; ring
      nlinarith [show 0 < βf N * τf N by positivity]
    exact squeeze_zero' (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2) h1
  have htbar_pow : Tendsto (fun N => tbar_f N ^ (1 / (1 - 1 / (βf N * τf N)))) atTop (nhds p) := by
    have ht : Tendsto tbar_f atTop (nhds p) := by simpa [tbar_f] using hd_p.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hηe_0)
    have hx : Tendsto (fun N => 1 / (1 - 1 / (βf N * τf N))) atTop (nhds 1) := by
      have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).sub hη_0).inv₀ (by norm_num)
      simp only [sub_zero, inv_one] at hinv
      simpa [one_div] using hinv
    simpa using ht.rpow hx (Or.inl hp0.ne')
  have hξ'_0 : Tendsto ξ' atTop (nhds 0) := by
    have h1 : Tendsto (fun N => p - (tbar_f N ^ (1 / (1 - 1 / (βf N * τf N))) - ef N)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := p)).sub (htbar_pow.sub he_0)
    simpa [ξ'] using (tendsto_const_nhds (x := (0 : ℝ))).max h1
  let κ := ε / (2 * Δ)
  let ψ : ℕ → ℝ := fun N => 2 * Real.exp (-(ε / (4 * Δ)) * (N : ℝ))
  have hψ_0 : Tendsto ψ atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => -(ε / (4 * Δ)) * (N : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity)) tendsto_natCast_atTop_atTop
    simpa [ψ] using (Real.tendsto_exp_atBot.comp h1).const_mul 2
  refine ⟨κ, by positivity, ψ, hψ_0, ?_⟩
  have hlogY : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 8 : ℝ) * Real.log (1 + (N : ℝ) ^ (1 / 8 : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.rpow_pos_of_pos hNp (1 / 8 : ℝ)]))) hNp.le
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hl := Real.log_le_sub_one_of_pos (by linarith [Real.rpow_pos_of_pos hNp (1 / 8 : ℝ)] : 0 < 1 + (N : ℝ) ^ (1 / 8 : ℝ))
      rw [div_le_div_iff₀ hNp (Real.rpow_pos_of_pos hNp _)]
      have hmul : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]; norm_num
      nlinarith [Real.rpow_pos_of_pos hNp (1 / 8 : ℝ), Real.rpow_pos_of_pos hNp (3 / 4 : ℝ)]
  filter_upwards [
    hP0 ξ' (fun N => le_max_left _ _) hξ'_0 (ε / 4) (by linarith),
    hH (ε / (8 * Δ)) (by positivity),
    eventually_ge_atTop 2,
    hτ_top.eventually_ge_atTop (2 * w + 4),
    hβ_1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hd_p.eventually (Ioi_mem_nhds (by linarith : p / 2 < p)),
    hd_p.eventually (Iio_mem_nhds (show p < (p + 1) / 2 by linarith)),
    hηe_0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlogY.eventually (Iio_mem_nhds (by linarith : 0 < ε / 4)),
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < ε / (4 * Δ) by positivity))).eventually_ge_atTop 4,
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < ε / (8 * Δ) by positivity))).eventually_ge_atTop 4
  ] with N hPN hHN hN2 hτ_big hβ_half hd_lo hd_hi hηe_half hlY hexp4 hexp8
  dsimp only
  set τ := τf N
  set e := ef N
  set β := βf N
  set d := df N
  set ρ := τ / (τ - w)
  set σ := β * τ / (β * τ - 1)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hep : 0 < e := Real.rpow_pos_of_pos hNp _
  have hτ0 : 0 < τ := by linarith only [hτ_big, hw]
  have hwτ : w < τ := by linarith only [hτ_big, hw]
  have hβ0 : 0 < β := by linarith only [hβ_half]
  have hβ1 : β < 1 := by dsimp [β, βf]; linarith only [hep]
  have hβτ : 1 < β * τ := by nlinarith only [hβ_half, hτ_big, hw]
  have hd0 : 0 < d := by linarith only [hd_lo, hp0]
  have hd1 : d ≤ 1 := by linarith only [hd_hi, hp1]
  have hgap : 0 < 1 - 1 / (β * τ) * (1 / (1 - Real.exp (-(1 - β)))) := by
    have : 1 - β = e := by dsimp [β, βf]; ring
    rw [this, mul_one_div]; linarith only [hηe_half]
  clear he_0 hβ_1 hd_p hτ_top hη_0 hηe_0 htbar_pow hξ'_0 hψ_0 hlogY hξ
  intro n G _ X Y k l t hk1 hkN hl1 hlN ht1 htN hfree hmax f g hf hg hKeq hKpos hfpos hgpos hviol
  obtain ⟨_, _, h_i, h_ii, h_iii⟩ :=
    maximal_pair_weights G hd0 hd1 hw hτ0 hwτ hβ0 hβ1 hβτ rfl rfl hgap hfree.2.1 hfree.2.2.1 hmax hf hg hKeq hKpos hfpos hgpos
  set Φ := scorePhi G d τ β ρ σ X Y
  set M : ℝ := (Y.card : ℝ)
  set δ := (M / Φ) ^ (1 / w)
  have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hfree.2.1.card_pos
  have hMp : 0 < M := Nat.cast_pos.mpr hfree.2.2.1.card_pos
  have hΦp : 0 < Φ := by
    have hKp' : 0 < scoreK G d ρ σ X Y := hKpos
    simp only [Φ, scorePhi, hfree.2.1, hfree.2.2.1, and_self, ↓reduceIte, max_eq_left hKp'.le]
    exact mul_pos (Real.rpow_pos_of_pos hMp _) (Real.rpow_pos_of_pos hKp' _)
  have hδp : 0 < δ := Real.rpow_pos_of_pos (div_pos hMp hΦp) _
  -- Extract dense Y₀ ⊆ Y
  have hq0_eq : ∀ i ∈ X, tbar_f N ^ (1 / (1 - 1 / (β * τ))) ≤ ∑ y ∈ Y.filter (G.Adj i), g y ^ σ := by
    intro i hi; have h := h_iii i hi; dsimp only at h
    rwa [show 1 - β = e by dsimp [β, βf]; ring] at h
  obtain ⟨Y₀, hY₀Y, hY₀ne, hY₀dens, hY₀size⟩ :=
    exists_dense_col_subset G hfree.2.1 hfree.2.2.1 (fun y _ => Real.rpow_nonneg (hg.1 y) σ) hg.2.2 hep h_ii hq0_eq
  have hY₀c : (0 : ℝ) < Y₀.card := Nat.cast_pos.mpr hY₀ne.card_pos
  have hY₀log : Real.log M ≤ Real.log (Y₀.card : ℝ) + (ε / 4) * (N : ℝ) := by
    have h1β : 1 - β = e := by dsimp [β, βf]; ring
    rw [h1β] at hY₀size
    have hl := Real.log_le_log (by positivity : 0 < e / (1 + e)) hY₀size
    rw [Real.log_rpow (div_pos hY₀c hMp), Real.log_div hY₀c.ne' hMp.ne'] at hl
    have heinv : 1 / e = (N : ℝ) ^ (1 / 8 : ℝ) := by dsimp [e, ef]; rw [Real.rpow_neg hNp.le, one_div, inv_inv]
    have harg : Real.log (e / (1 + e)) = -Real.log (1 + (N : ℝ) ^ (1 / 8 : ℝ)) := by
      have : -Real.log (e / (1 + e)) = Real.log (1 + (N : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [← Real.log_inv, inv_div, show (1 + e) / e = 1 + 1 / e by field_simp; ring, heinv]
      linarith only [this]
    have hmul := mul_le_mul_of_nonneg_left hl (div_nonneg zero_le_one hep.le)
    rw [← mul_assoc, one_div_mul_cancel hep.ne', one_mul, heinv, harg, mul_neg] at hmul
    have h2 : (N : ℝ) ^ (1 / 8 : ℝ) * Real.log (1 + (N : ℝ) ^ (1 / 8 : ℝ)) < (ε / 4) * (N : ℝ) := (div_lt_iff₀ hNp).mp hlY
    linarith only [hmul, h2]
  have hdens' : (p - ξ' N) * (X.card : ℝ) * (Y₀.card : ℝ) ≤ ∑ i ∈ X, ∑ y ∈ Y₀, edgeInd G i y := by
    have hp_le : p - ξ' N ≤ tbar_f N ^ (1 / (1 - 1 / (β * τ))) - e := by
      dsimp [ξ']; linarith only [le_max_right (0 : ℝ) (p - (tbar_f N ^ (1 / (1 - 1 / (β * τ))) - e))]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_le hXc.le) hY₀c.le).trans hY₀dens
  have hP0_res := hPN n G X Y₀ k l t hk1 hkN hl1 hlN ht1 htN (hfree.mono Subset.rfl hY₀Y hfree.2.1 hY₀ne) hdens'
  have hU_le : Real.log Φ - Real.log M ≤ w * Real.log (X.card : ℝ) := by
    have h := scorePhi_le_card G hd0.le hw hτ0 hwτ hβ0 hβτ rfl rfl X Y
    have hl := Real.log_le_log hΦp h
    rw [Real.log_mul (by positivity) hMp.ne', Real.log_rpow hXc] at hl; linarith only [hl]
  have hδ_log : Real.log δ = (Real.log M - Real.log Φ) / w := by
    dsimp [δ]; rw [Real.rpow_def_of_pos (div_pos hMp hΦp), Real.log_exp, Real.log_div hMp.ne' hΦp.ne']; ring
  let Hval := α * (k : ℝ) + θ * (t : ℝ) + γ' * (N : ℝ)
  have hHval_nn : 0 ≤ Hval := by positivity
  have hU_ge : Hval + (ε / (2 * Δ)) * (N : ℝ) ≤ (Real.log Φ - Real.log M) / w := by
    have h1 : w0 * ((Real.log Φ - Real.log M) / w) ≤ w0 * Real.log (X.card : ℝ) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hw).mpr (by linarith only [hU_le])) hw0.le
    have h2 : A0 * (k : ℝ) + Δ * α * (k : ℝ) ≤ A * (k : ℝ) := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg k)
    have h3 : C0 * (t : ℝ) + Δ * θ * (t : ℝ) ≤ C * (t : ℝ) := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg t)
    have h4 : (w0 + Δ) * ((Real.log Φ - Real.log M) / w) = Real.log Φ - Real.log M := mul_div_cancel₀ _ hw.ne'
    have h5 : Δ * (Hval + (ε / (2 * Δ)) * (N : ℝ)) = Δ * Hval + (ε / 2) * (N : ℝ) := by field_simp
    have hkt : 0 ≤ (k : ℝ) + (t : ℝ) := by positivity
    have hεkt : 0 ≤ ε * ((k : ℝ) + (t : ℝ)) := mul_nonneg hε.le hkt
    change A * (k : ℝ) + b0 * (l : ℝ) + C * (t : ℝ) + (γ0 + Δ * γ') * (N : ℝ) + ε * ((N : ℝ) + (k : ℝ) + (t : ℝ)) < Real.log Φ at hviol
    have h6 : Δ * Hval + (ε / 2) * (N : ℝ) ≤ Δ * ((Real.log Φ - Real.log M) / w) := by
      dsimp [Hval]; linarith only [h1, h2, h3, h4, hP0_res, hY₀log, hviol, hεkt,
        show (w0 + Δ) * ((Real.log Φ - Real.log M) / w) = w0 * ((Real.log Φ - Real.log M) / w) + Δ * ((Real.log Φ - Real.log M) / w) by ring,
        show (γ0 + Δ * γ') * (N : ℝ) = γ0 * (N : ℝ) + Δ * γ' * (N : ℝ) by ring,
        show ε * ((N : ℝ) + (k : ℝ) + (t : ℝ)) = ε * (N : ℝ) + ε * ((k : ℝ) + (t : ℝ)) by ring,
        show Δ * (α * (k : ℝ) + θ * (t : ℝ) + γ' * (N : ℝ)) = Δ * α * (k : ℝ) + Δ * θ * (t : ℝ) + Δ * γ' * (N : ℝ) by ring]
    exact le_of_mul_le_mul_left (h5 ▸ h6) hΔ
  have hδ_H : δ ≤ Real.exp (-Hval - (ε / (2 * Δ)) * (N : ℝ)) := by
    rw [← Real.exp_log hδp]; apply Real.exp_le_exp.mpr; rw [hδ_log]
    linarith only [hU_ge, show (Real.log M - Real.log Φ) / w = -((Real.log Φ - Real.log M) / w) by ring]
  have hδ_κ : δ ≤ Real.exp (-κ * (N : ℝ)) :=
    hδ_H.trans (Real.exp_le_exp.mpr (by dsimp [κ]; linarith only [hHval_nn]))
  refine ⟨hδ_κ, ?_⟩
  clear hPN hmax hKeq hKpos hΦp hU_le hδ_log hU_ge hP0_res hY₀log hdens' hY₀dens hY₀size hq0_eq h_ii h_iii
  -- Without-replacement sampling with m* = ⌈exp(Hval + ε N / (4 Δ))⌉
  by_contra hno; push Not at hno
  let qstar := x - ψ N
  let E4 := Real.exp (Hval + (ε / (4 * Δ)) * (N : ℝ))
  let m := Nat.ceil E4
  have hE4_ge : 4 ≤ E4 := hexp4.trans (Real.exp_le_exp.mpr (by linarith only [hHval_nn]))
  have hm_ge2 : 2 ≤ m := by
    have : (4 : ℝ) ≤ m := hE4_ge.trans (Nat.le_ceil E4)
    exact_mod_cast (by linarith only [this] : (2 : ℝ) ≤ (m : ℝ))
  have hm_le : (m : ℝ) ≤ 2 * E4 := by linarith only [Nat.ceil_lt_add_one (show 0 ≤ E4 by positivity), hE4_ge]
  have hmδ : (m : ℝ) * δ ≤ ψ N := by
    calc (m : ℝ) * δ ≤ (2 * E4) * Real.exp (-Hval - (ε / (2 * Δ)) * (N : ℝ)) := mul_le_mul hm_le hδ_H hδp.le (by positivity)
      _ = 2 * Real.exp (-(ε / (4 * Δ)) * (N : ℝ)) := by dsimp [E4]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = ψ N := rfl
  have hψ_le_half : ψ N ≤ 1 / 2 := by
    dsimp [ψ]
    rw [show -(ε / (4 * Δ)) * (N : ℝ) = -(ε / (4 * Δ) * (N : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv]
    have h4 : (4 : ℝ) ≤ Real.exp (ε / (4 * Δ) * (N : ℝ)) := hexp4
    rw [div_le_div_iff₀ (Real.exp_pos _) two_pos]
    linarith only [h4]
  have hmd1 : (m : ℝ) * δ < 1 := by linarith only [hmδ, hψ_le_half]
  obtain ⟨T, hTX, hTc, hTdens⟩ := exists_dense_subset_of_blue_cap G
    (α := fun i => f i ^ ρ) (δ := δ) (qstar := qstar)
    (fun i _ => Real.rpow_nonneg (hf.1 i) ρ)
    (fun i hi => (h_i i hi).1.trans (h_i i hi).2)
    hf.2.2 (fun v hv => (hno v hv).le) hm_ge2 hmd1
  have hTdens' : HasRedDensity G T (1 - x) := by
    refine ⟨hTdens.1, (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans hTdens.2⟩
    have hq_div : qstar / (1 - (m : ℝ) * δ) ≤ x := by
      rw [div_le_iff₀ (by linarith only [hmd1])]
      dsimp [qstar]; nlinarith only [hmδ, hx1, show 0 ≤ (m : ℝ) * δ by positivity]
    linarith only [hq_div]
  have hTfree : IsFreeSet G T k t :=
    ⟨fun s hs => hfree.2.2.2.1 s (hs.trans (hTX.trans subset_union_left)), fun s hs => hfree.2.2.2.2.2 s (hs.trans hTX)⟩
  have hTlog := hHN n G T k t hk1 hkN ht1 htN hTfree hTdens'
  rw [hTc] at hTlog
  have hm_log : Hval + (ε / (4 * Δ)) * (N : ℝ) ≤ Real.log (m : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil E4); rwa [Real.log_exp] at this
  have hcontra : (ε / (8 * Δ)) * (N : ℝ) ≤ 0 := by
    dsimp [Hval] at hm_log
    linarith only [hm_log, hTlog, show (ε / (4 * Δ)) * (N : ℝ) = 2 * ((ε / (8 * Δ)) * (N : ℝ)) by ring]
  have : 0 < (ε / (8 * Δ)) * (N : ℝ) := by positivity
  linarith only [hcontra, this]

/-- Lemma `lem:ub-density`. -/
lemma ub_density {p w A b C γ : ℝ} (hw : 0 < w) (hP : IsPairBound p w A b C γ) :
    IsDensityExpBound p (A / (1 + w)) ((b + C) / (1 + w)) (γ / (1 + w)) := by
  intro ε hε
  filter_upwards [
    hP (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds (ε * (1 + w) / 2) (by positivity),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * Real.log 3 / ε + 1)
  ] with N hPN hN_big
  intro n G _ S k l hk1 hkN hl1 hlN hfree hdens
  obtain ⟨X, Y, hdisj, hunion, hXc, hYc, hcross⟩ := exists_balanced_bipartition G hdens
  have hS2 : 2 ≤ S.card := hdens.1
  have hXne : X.Nonempty := card_pos.mp (by omega)
  have hYne : Y.Nonempty := card_pos.mp (by omega)
  have hXS : X ⊆ S := hunion ▸ subset_union_left
  have hYS : Y ⊆ S := hunion ▸ subset_union_right
  have hfp : IsFreePair G X Y k l l :=
    ⟨hdisj, hXne, hYne, fun s hs => hfree.1 s (hunion ▸ hs),
     fun s hs => hfree.2 s (hs.trans hYS), fun s hs => hfree.2 s (hs.trans hXS)⟩
  simp only [sub_zero] at hPN
  have hres := hPN n G X Y k l l hk1 hkN hl1 hlN hl1 hlN hfp hcross
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hX3 : (S.card : ℝ) / 3 ≤ X.card := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show S.card ≤ X.card * 3 by omega)
  have hY3 : (S.card : ℝ) / 3 ≤ Y.card := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show S.card ≤ Y.card * 3 by omega)
  have hXl : Real.log (S.card : ℝ) - Real.log 3 ≤ Real.log (X.card : ℝ) := by
    have := Real.log_le_log (by positivity) hX3; rwa [Real.log_div hSc.ne' (by norm_num)] at this
  have hYl : Real.log (S.card : ℝ) - Real.log 3 ≤ Real.log (Y.card : ℝ) := by
    have := Real.log_le_log (by positivity) hY3; rwa [Real.log_div hSc.ne' (by norm_num)] at this
  have h1w : 0 < 1 + w := by linarith
  have hl3 : Real.log 3 ≤ (ε / 2) * (N : ℝ) := by
    have := (div_le_iff₀ hε).mp (by linarith : 2 * Real.log 3 / ε ≤ (N : ℝ))
    linarith
  have htot : (1 + w) * Real.log (S.card : ℝ) ≤ (1 + w) * (A / (1 + w) * k + (b + C) / (1 + w) * l + γ / (1 + w) * N + ε * N) := by
    have : (1 + w) * (A / (1 + w) * k + (b + C) / (1 + w) * l + γ / (1 + w) * N + ε * N) =
        A * k + (b + C) * l + γ * N + (1 + w) * (ε * N) := by field_simp
    nlinarith
  exact le_of_mul_le_mul_left htot h1w

/-- Helper: peeling blue-high-degree vertices reduces a Ramsey bound to a density bound. -/
lemma peel_blue {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {xb : ℝ} (hxb0 : 0 < xb) (hxb1 : xb < 1) :
    ∀ (l : ℕ) (S : Finset V) (k : ℕ), 1 ≤ l → IsFreeSet G S k l → S.Nonempty →
      ∃ j < l, ∃ T ⊆ S, IsFreeSet G T k (l - j) ∧
        (T.card = 1 ∨ HasRedDensity G T (1 - xb)) ∧
        (S.card : ℝ) + xb / (1 - xb) ≤ xb ^ (-(j : ℤ)) * ((T.card : ℝ) + xb / (1 - xb)) := by
  intro l
  induction l with
  | zero => intro _ _ h; omega
  | succ l' ih =>
    intro S k _ hfree hSne
    by_cases hS1 : S.card = 1
    · exact ⟨0, Nat.succ_pos l', S, Subset.rfl, hfree, Or.inl hS1, by simp⟩
    have hS2 : 2 ≤ S.card := by have := hSne.card_pos; omega
    by_cases hdens : HasRedDensity G S (1 - xb)
    · exact ⟨0, Nat.succ_pos l', S, Subset.rfl, hfree, Or.inr hdens, by simp⟩
    have hl'1 : 1 ≤ l' := by
      by_cases hl0 : l' = 0
      · subst hl0; obtain ⟨v, hv⟩ := hSne
        exact False.elim (hfree.2 {v} (singleton_subset_iff.mpr hv) (by simp [SimpleGraph.isNClique_iff]))
      · omega
    have hlt : redPairs G S < (1 - xb) * ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      by_contra h; exact hdens ⟨hS2, not_lt.mp h⟩
    let bdeg : V → ℕ := fun v => ((S.erase v).filter (fun u => ¬ G.Adj v u)).card
    have hsum_b : xb * (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) < ∑ v ∈ S, (bdeg v : ℝ) := by
      have hb_eq : ∑ v ∈ S, bdeg v = (S.offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card := by
        have hbi : S.offDiag.filter (fun p => ¬ G.Adj p.1 p.2) =
            S.biUnion (fun v => ((S.erase v).filter (fun u => ¬ G.Adj v u)).image (Prod.mk v)) := by
          ext ⟨a, b⟩; simp only [mem_filter, mem_offDiag, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, hb, hne⟩, hadj⟩; exact ⟨a, ha, b, ⟨⟨hne.symm, hb⟩, hadj⟩, rfl, rfl⟩
          · rintro ⟨v, hv, u, ⟨⟨huv, hu⟩, hadj⟩, rfl, rfl⟩; exact ⟨⟨hv, hu, huv.symm⟩, hadj⟩
        rw [hbi, card_biUnion (fun v _ w _ hvw => disjoint_left.mpr fun p hpv hpw => by
          simp only [mem_image] at hpv hpw
          obtain ⟨_, _, rfl⟩ := hpv; obtain ⟨_, _, heq⟩ := hpw
          exact hvw (Prod.mk.inj heq).1.symm)]
        exact (sum_congr rfl fun v _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
      have htot : redPairs G S + ∑ v ∈ S, (bdeg v : ℝ) = ((S.card * (S.card - 1) : ℕ) : ℝ) := by
        have htot_n : (S.offDiag.filter (fun p => G.Adj p.1 p.2)).card +
            (S.offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card = S.offDiag.card :=
          card_filter_add_card_filter_not _
        have hred : redPairs G S = ((S.offDiag.filter (fun p => G.Adj p.1 p.2)).card : ℝ) := by
          unfold redPairs edgeInd; rw [card_filter]; simp
        have hblue : ∑ v ∈ S, (bdeg v : ℝ) = ((S.offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ) := by
          rw [← Nat.cast_sum, hb_eq]
        have hoff : S.offDiag.card = S.card * (S.card - 1) := by
          rw [offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
        rw [hred, hblue, ← hoff]; exact_mod_cast htot_n
      rw [Nat.cast_mul] at hlt htot; linarith
    obtain ⟨v, hv, hbv⟩ : ∃ v ∈ S, xb * ((S.card - 1 : ℕ) : ℝ) < (bdeg v : ℝ) := by
      by_contra hall; push Not at hall
      have := sum_le_sum hall
      rw [sum_const, nsmul_eq_mul] at this; linarith
    let S' := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hS'ne : S'.Nonempty := card_pos.mp (by
      have : (0 : ℝ) < (S'.card : ℝ) := lt_of_le_of_lt (by positivity) hbv
      exact_mod_cast this)
    have hS'S : S' ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    have hS'free : IsFreeSet G S' k l' := by
      refine ⟨fun s hs => hfree.1 s (hs.trans hS'S), fun s hs hcl => ?_⟩
      have hvn : v ∉ s := fun h => notMem_erase v S (mem_of_mem_filter v (hs h))
      refine hfree.2 (insert v s) (insert_subset hv (hs.trans hS'S)) ?_
      rw [SimpleGraph.isNClique_iff] at hcl ⊢
      refine ⟨by rw [coe_insert, SimpleGraph.isClique_insert]; exact ⟨hcl.1, fun u hu _ =>
        let hm := mem_filter.mp (hs hu); ⟨Ne.symm (ne_of_mem_erase hm.1), hm.2⟩⟩,
        by rw [card_insert_of_notMem hvn, hcl.2]⟩
    obtain ⟨j, hj, T, hTS', hTfree, hTcond, hTbound⟩ := ih S' k hl'1 hS'free hS'ne
    refine ⟨j + 1, by omega, T, hTS'.trans hS'S, by rwa [Nat.succ_sub_succ], hTcond, ?_⟩
    have hS_step : (S.card : ℝ) ≤ 1 + (S'.card : ℝ) / xb := by
      rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one] at hbv
      have : (S.card : ℝ) - 1 < (S'.card : ℝ) / xb := (lt_div_iff₀ hxb0).mpr (by linarith)
      linarith
    have hshift : 1 + (S'.card : ℝ) / xb + xb / (1 - xb) = xb⁻¹ * ((S'.card : ℝ) + xb / (1 - xb)) := by
      have : 1 - xb ≠ 0 := (sub_pos.mpr hxb1).ne'
      field_simp; ring
    have hpow1 : xb ^ (-((j + 1 : ℕ) : ℤ)) = xb⁻¹ * xb ^ (-(j : ℤ)) := by
      push_cast; rw [neg_add, zpow_add₀ hxb0.ne', zpow_neg_one, mul_comm]
    rw [hpow1, mul_assoc]
    calc (S.card : ℝ) + xb / (1 - xb) ≤ 1 + (S'.card : ℝ) / xb + xb / (1 - xb) := by linarith
      _ = xb⁻¹ * ((S'.card : ℝ) + xb / (1 - xb)) := hshift
      _ ≤ xb⁻¹ * (xb ^ (-(j : ℤ)) * ((T.card : ℝ) + xb / (1 - xb))) :=
          mul_le_mul_of_nonneg_left hTbound (inv_nonneg.mpr hxb0.le)

/-- Density peeling gives a Ramsey exponent bound (with `k, l` swapped). -/
lemma ramsey_of_density_peel {xb α θ γ : ℝ} (hxb0 : 0 < xb) (hxb1 : xb < 1)
    (hα : 0 ≤ α) (hθ : Real.log (1 / xb) ≤ θ) (hγ : 0 ≤ γ)
    (hD : IsDensityExpBound (1 - xb) α θ γ) :
    IsRamseyExpBound θ α γ := by
  apply IsRamseyExpBound.swap
  intro ε hε
  filter_upwards [
    hD (ε / 2) (by linarith),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * Real.log (1 + xb / (1 - xb)) / ε + 1)
  ] with N hDN hN_big
  intro n G S k l hk1 hkN hl1 hlN hfree hSne
  classical
  obtain ⟨j, hj, T, _, hTfree, hTcond, hTbound⟩ := peel_blue G hxb0 hxb1 l S k hl1 hfree hSne
  have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hT1 : (1 : ℝ) ≤ T.card := by
    rcases hTcond with h1 | hd; rw [h1]; norm_num; exact_mod_cast (show 1 ≤ T.card by have := hd.1; omega)
  have hC : 0 < 1 + xb / (1 - xb) := by positivity
  have hmul_c : (T.card : ℝ) + xb / (1 - xb) ≤ (T.card : ℝ) * (1 + xb / (1 - xb)) := by nlinarith [div_pos hxb0 (sub_pos.mpr hxb1)]
  have hTlog : Real.log (T.card : ℝ) ≤ α * k + θ * ((l - j : ℕ) : ℝ) + γ * N + (ε / 2) * N := by
    rcases hTcond with h1 | hd
    · rw [h1, Nat.cast_one, Real.log_one]
      have hθ0 : 0 ≤ θ := le_trans (Real.log_nonneg ((one_le_div hxb0).mpr hxb1.le)) hθ
      positivity
    · exact hDN n G T k (l - j) hk1 hkN (by omega) (by omega) hTfree hd
  have hlogS : Real.log (S.card : ℝ) ≤ (j : ℝ) * Real.log (1 / xb) + Real.log (T.card : ℝ) + Real.log (1 + xb / (1 - xb)) := by
    have hS_le : (S.card : ℝ) ≤ xb ^ (-(j : ℤ)) * ((T.card : ℝ) + xb / (1 - xb)) := by
      linarith [div_pos hxb0 (sub_pos.mpr hxb1)]
    have h1 := hS_le.trans (mul_le_mul_of_nonneg_left hmul_c (zpow_nonneg hxb0.le _))
    have hl := Real.log_le_log hSc h1
    rw [Real.log_mul (zpow_pos hxb0 _).ne' (by positivity), Real.log_mul (by linarith) hC.ne',
        Real.log_zpow, Int.cast_neg, Int.cast_natCast] at hl
    have hinv : Real.log (1 / xb) = -Real.log xb := by rw [one_div, Real.log_inv]
    rw [hinv]; linarith only [hl, show (j : ℝ) * -Real.log xb = -(j : ℝ) * Real.log xb by ring]
  have hjlog : (j : ℝ) * Real.log (1 / xb) ≤ (j : ℝ) * θ := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg j)
  have hlj : ((l - j : ℕ) : ℝ) = (l : ℝ) - (j : ℝ) := Nat.cast_sub hj.le
  have hlc : Real.log (1 + xb / (1 - xb)) ≤ (ε / 2) * N := by
    have := (div_le_iff₀ hε).mp (by linarith : 2 * Real.log (1 + xb / (1 - xb)) / ε ≤ (N : ℝ)); linarith
  rw [hlj] at hTlog; linarith

lemma eventually_forall_mem_list {α : Type*} {P : α → ℕ → Prop} :
    ∀ l : List α, (∀ a ∈ l, ∀ᶠ N in atTop, P a N) → ∀ᶠ N in atTop, ∀ a ∈ l, P a N
  | [], _ => Eventually.of_forall fun _ _ h => nomatch h
  | a :: t, h => by
    filter_upwards [h a List.mem_cons_self,
      eventually_forall_mem_list t (fun b hb => h b (List.mem_cons_of_mem a hb))] with N ha ht b hb
    rcases List.mem_cons.mp hb with rfl | hbt
    · exact ha
    · exact ht b hbt

lemma affine_le_of_endpoints {u v y0 y1 y : ℝ} (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h0 : u + v * y0 ≤ 0) (h1 : u + v * y1 ≤ 0) : u + v * y ≤ 0 := by
  by_cases hv : 0 ≤ v <;> nlinarith

/-- Helper: `HasRedDensity G S p1 ∨ HasRedDensity Gᶜ S p2` when `2 ≤ |S|` and `p1 + p2 ≤ 1`. -/
lemma hasRedDensity_or_compl {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {S : Finset V} (hS2 : 2 ≤ S.card) {p1 p2 : ℝ} (hp : p1 + p2 ≤ 1) :
    HasRedDensity G S p1 ∨ HasRedDensity Gᶜ S p2 := by
  by_cases h1 : HasRedDensity G S p1
  · exact Or.inl h1
  · right; refine ⟨hS2, ?_⟩
    have hlt : redPairs G S < p1 * ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      by_contra h; exact h1 ⟨hS2, not_lt.mp h⟩
    have htot : redPairs G S + redPairs Gᶜ S = ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      unfold redPairs; rw [← sum_add_distrib]
      have h1s : ∑ u ∈ S.offDiag, (edgeInd G u.1 u.2 + edgeInd Gᶜ u.1 u.2) = ∑ _u ∈ S.offDiag, (1 : ℝ) := by
        refine sum_congr rfl fun u hu => ?_
        have hne : u.1 ≠ u.2 := (mem_offDiag.mp hu).2.2
        unfold edgeInd; simp [SimpleGraph.compl_adj, hne]; split_ifs <;> norm_num
      rw [h1s, sum_const, nsmul_eq_mul, mul_one, offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hnn : (0 : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Finite-interval 2-sided split yielding `IsRamseyExpBound aI bI γ` (with `bI ≤ aI`, `0 ≤ bI`). -/
lemma ramsey_of_split {aI bI γ cap : ℝ} (hb0 : 0 ≤ bI) (hab : bI ≤ aI) (hγ0 : 0 ≤ γ)
    (Otail : List (ℝ × ℝ))
    (hO : ∀ L ∈ Otail, IsRamseyExpBound L.1 L.2 γ)
    (hO_cov : ∀ y ∈ Set.Icc cap 1, ∃ L ∈ Otail,
      L.1 * (1 - y) + L.2 * (1 + y) ≤ aI * (1 - y) + bI * (1 + y))
    (segs : List ((ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)))
    (hsegs_cov : ∀ y ∈ Set.Icc 0 cap, ∃ s ∈ segs, s.1.1 ≤ y ∧ y ≤ s.1.2)
    (hsegs_ok : ∀ s ∈ segs,
      s.2.1.1 + s.2.2.1 ≤ 1 ∧
      IsDensityExpBound s.2.1.1 s.2.1.2.1 s.2.1.2.2 γ ∧
      IsDensityExpBound s.2.2.1 s.2.2.2.1 s.2.2.2.2 γ ∧
      (∀ y ∈ ({s.1.1, s.1.2} : Set ℝ),
        s.2.1.2.1 * (1 - y) + s.2.1.2.2 * (1 + y) ≤ aI * (1 - y) + bI * (1 + y) ∧
        s.2.2.2.1 * (1 + y) + s.2.2.2.2 * (1 - y) ≤ aI * (1 - y) + bI * (1 + y))) :
    IsRamseyExpBound aI bI γ := by
  intro ε hε
  have hO_ev := eventually_forall_mem_list Otail (fun L hL => hO L hL ε hε)
  have hS1_ev := eventually_forall_mem_list segs (fun s hs => (hsegs_ok s hs).2.1 ε hε)
  have hS2_ev := eventually_forall_mem_list segs (fun s hs => (hsegs_ok s hs).2.2.1 ε hε)
  filter_upwards [hO_ev, hS1_ev, hS2_ev] with N hON hS1N hS2N
  have hle : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k l : ℕ),
      1 ≤ k → k ≤ N → 1 ≤ l → l ≤ N → k ≤ l → IsFreeSet G S k l → S.Nonempty →
      Real.log (S.card : ℝ) ≤ aI * k + bI * l + γ * N + ε * N := by
    intro n G S k l hk1 hkN hl1 hlN hkl hfree hSne
    by_cases hS1 : S.card = 1
    · rw [hS1, Nat.cast_one, Real.log_one]; have ha0 : 0 ≤ aI := hb0.trans hab; positivity
    have hS2 : 2 ≤ S.card := by have := hSne.card_pos; omega
    let sumkl : ℝ := (k : ℝ) + (l : ℝ)
    have hsum_pos : 0 < sumkl := by dsimp [sumkl]; positivity
    let y : ℝ := ((l : ℝ) - (k : ℝ)) / sumkl
    have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hkl)) hsum_pos.le
    have hy1 : y ≤ 1 := (div_le_one hsum_pos).mpr (by dsimp [sumkl]; linarith [show (0 : ℝ) ≤ k by positivity])
    have hk_eq : (k : ℝ) = (1 - y) * sumkl / 2 := by dsimp [y, sumkl]; field_simp; ring
    have hl_eq : (l : ℝ) = (1 + y) * sumkl / 2 := by dsimp [y, sumkl]; field_simp; ring
    by_cases hcy : cap ≤ y
    · obtain ⟨L, hLO, hLy⟩ := hO_cov y ⟨hcy, hy1⟩
      have hres := hON L hLO n G S k l hk1 hkN hl1 hlN hfree hSne
      have hlin : L.1 * k + L.2 * l ≤ aI * k + bI * l := by
        rw [hk_eq, hl_eq]
        have := mul_le_mul_of_nonneg_right hLy (by positivity : 0 ≤ sumkl / 2)
        linarith
      linarith
    · push Not at hcy
      obtain ⟨s, hs, hsy0, hsy1⟩ := hsegs_cov y ⟨hy0, hcy.le⟩
      obtain ⟨hp12, _, _, hend⟩ := hsegs_ok s hs
      classical
      rcases hasRedDensity_or_compl G hS2 hp12 with hd1 | hd2
      · have hres := hS1N s hs n G S k l hk1 hkN hl1 hlN hfree hd1
        have h1 : s.2.1.2.1 * (1 - y) + s.2.1.2.2 * (1 + y) ≤ aI * (1 - y) + bI * (1 + y) := by
          have ha0 := (hend s.1.1 (by simp)).1
          have ha1 := (hend s.1.2 (by simp)).1
          have := affine_le_of_endpoints (u := (s.2.1.2.1 + s.2.1.2.2) - (aI + bI))
            (v := (s.2.1.2.2 - s.2.1.2.1) - (bI - aI)) hsy0 hsy1 (by linarith) (by linarith)
          linarith
        have hlin : s.2.1.2.1 * k + s.2.1.2.2 * l ≤ aI * k + bI * l := by
          rw [hk_eq, hl_eq]; nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ sumkl / 2)]
        linarith
      · have hfree' : IsFreeSet Gᶜ S l k := ⟨hfree.2, by simpa [compl_compl] using hfree.1⟩
        have hres := hS2N s hs n Gᶜ S l k hl1 hlN hk1 hkN hfree' hd2
        have h2 : s.2.2.2.1 * (1 + y) + s.2.2.2.2 * (1 - y) ≤ aI * (1 - y) + bI * (1 + y) := by
          have ha0 := (hend s.1.1 (by simp)).2
          have ha1 := (hend s.1.2 (by simp)).2
          have := affine_le_of_endpoints (u := (s.2.2.2.1 + s.2.2.2.2) - (aI + bI))
            (v := (s.2.2.2.1 - s.2.2.2.2) - (bI - aI)) hsy0 hsy1 (by linarith) (by linarith)
          linarith
        have hlin : s.2.2.2.1 * l + s.2.2.2.2 * k ≤ aI * k + bI * l := by
          rw [hk_eq, hl_eq]; nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ sumkl / 2)]
        linarith
  intro n G S k l hk1 hkN hl1 hlN hfree hSne
  rcases le_total k l with hkl | hlk
  · exact hle n G S k l hk1 hkN hl1 hlN hkl hfree hSne
  · have hfree' : IsFreeSet Gᶜ S l k := ⟨hfree.2, by simpa [compl_compl] using hfree.1⟩
    have hres := hle n Gᶜ S l k hl1 hlN hk1 hkN hlk hfree' hSne
    have hlk' : (l : ℝ) ≤ k := by exact_mod_cast hlk
    nlinarith

/-- Elementary contraction: iterating `μ < 1` from `ramsey_bound_log2` eliminates `+ λ N`. -/
lemma fixed_point_contraction {Js : List (ℝ × ℝ)} (hJs0 : ∀ J ∈ Js, 0 ≤ J.1 ∧ 0 ≤ J.2)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hstep : ∀ lam : ℝ, 0 ≤ lam → (∀ J ∈ Js, IsRamseyExpBound J.1 J.2 lam) →
      ∀ J ∈ Js, IsRamseyExpBound J.1 J.2 (μ * lam)) :
    ∀ J ∈ Js, IsRamseyExpBound J.1 J.2 0 := by
  let Λ : ℝ := 2 * Real.log 2
  have hΛ0 : 0 ≤ Λ := by positivity
  have hiter : ∀ m : ℕ, ∀ J ∈ Js, IsRamseyExpBound J.1 J.2 (μ ^ m * Λ) := by
    intro m
    induction m with
    | zero =>
      intro J hJ ε hε
      filter_upwards [ramsey_bound_log2 ε hε] with N hN n G S k l hk1 hkN hl1 hlN hfree hSne
      have h := hN n G S k l hk1 hkN hl1 hlN hfree hSne
      have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
      have hlN' : (l : ℝ) ≤ N := by exact_mod_cast hlN
      have hJnn := hJs0 J hJ
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      simp only [pow_zero, one_mul, Λ]
      nlinarith [show (0 : ℝ) ≤ k by positivity, show (0 : ℝ) ≤ l by positivity]
    | succ m ih =>
      have := hstep (μ ^ m * Λ) (by positivity) ih
      simpa [pow_succ', mul_assoc] using this
  intro J hJ ε hε
  have htend : Tendsto (fun m : ℕ => μ ^ m * Λ) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const Λ
  obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))).exists
  filter_upwards [hiter m J hJ (ε / 2) (by linarith)] with N hN n G S k l hk1 hkN hl1 hlN hfree hSne
  have := hN n G S k l hk1 hkN hl1 hlN hfree hSne
  nlinarith [show (0 : ℝ) ≤ N by positivity]

/-- Final step: from a density-`1/2` bound `(α, θ)` with `α + θ < log B`, deduce `R(k, k) ≤ B^k` eventually. -/
lemma diagonal_ramsey_of_density_half {α θ B : ℝ} (hB1 : 1 < B) (hlt : α + θ < Real.log B)
    (hD : IsDensityExpBound (1 / 2) α θ 0) :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ), B ^ k ≤ (n : ℝ) →
      ∀ (G : SimpleGraph (Fin n)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  have hB : 0 < B := by linarith
  let ε := (Real.log B - (α + θ)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [hD ε hε, eventually_ge_atTop 2,
    (tendsto_pow_atTop_atTop_of_one_lt hB1).eventually_ge_atTop 2] with k hk hk2 hBk2 n hnB G hfree
  classical
  have hfreeS : IsFreeSet G univ k k :=
    ⟨fun s _ hcl => hfree.1 s hcl, fun s _ hcl => hfree.2 s hcl⟩
  have hSc : (univ : Finset (Fin n)).card = n := card_fin n
  have h2 : 2 ≤ (univ : Finset (Fin n)).card := by
    rw [hSc]; exact_mod_cast (hBk2.trans hnB)
  have hlog_le : Real.log (n : ℝ) ≤ (α + θ) * (k : ℝ) + ε * (k : ℝ) := by
    rcases hasRedDensity_or_compl G h2 (p1 := 1 / 2) (p2 := 1 / 2) (by norm_num) with hd | hd
    · have h := hk n G univ k k (by omega) le_rfl (by omega) le_rfl hfreeS hd
      rw [hSc] at h; linarith
    · have h := hk n Gᶜ univ k k (by omega) le_rfl (by omega) le_rfl ⟨hfreeS.2, by simpa [compl_compl] using hfreeS.1⟩ hd
      rw [hSc] at h; linarith
  have hlog_ge : (k : ℝ) * Real.log B ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (pow_pos hB k) hnB; rwa [Real.log_pow] at this
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  dsimp [ε] at hlog_le; nlinarith

end C17a
