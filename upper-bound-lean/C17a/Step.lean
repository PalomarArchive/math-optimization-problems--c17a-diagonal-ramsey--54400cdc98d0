module

public import C17a.Weights

@[expose] public section

namespace C17a

open scoped BigOperators
open Finset

section Combinatorics

variable {V : Type*} [DecidableEq V]

/-- `IsFreeSet G S k l` means `S` has no red `K_k` and no blue `K_l`. -/
def IsFreeSet (G : SimpleGraph V) (S : Finset V) (k l : ℕ) : Prop :=
  (∀ s ⊆ S, ¬ G.IsNClique k s) ∧ (∀ s ⊆ S, ¬ Gᶜ.IsNClique l s)

/-- Ordered red edge count inside `S`. -/
def redPairs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ∑ u ∈ S.offDiag, edgeInd G u.1 u.2

/-- `HasRedDensity G S p` means `S` has red density at least `p` (with `|S| ≥ 2`). -/
def HasRedDensity (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p : ℝ) : Prop :=
  2 ≤ S.card ∧ p * ((S.card * (S.card - 1) : ℕ) : ℝ) ≤ redPairs G S

/-- Without-replacement recursive expectation over `k`-element subsets of `R`. -/
noncomputable def wrExp (α : V → ℝ) (F : Finset V → ℝ) : ℕ → Finset V → Finset V → ℝ
  | 0, _, T => F T
  | k + 1, R, T =>
    (∑ x ∈ R, α x * wrExp α F k (R.erase x) (insert x T)) / (∑ x ∈ R, α x)

lemma wrExp_exists_le (α : V → ℝ) (F : Finset V → ℝ) :
    ∀ (k : ℕ) (R T : Finset V), (∀ x ∈ R, 0 ≤ α x) →
      ∀ δ : ℝ, 0 ≤ δ → (∀ x ∈ R, α x ≤ δ) → 0 < (∑ x ∈ R, α x) - (k : ℝ) * δ →
      ∃ U ⊆ R, U.card = k ∧ F (U ∪ T) ≤ wrExp α F k R T
  | 0, R, T, _, _, _, _, _ => ⟨∅, empty_subset R, card_empty, by simp [wrExp]⟩
  | k + 1, R, T, hα0, δ, hδ0, hαδ, hsum => by
    have hs : 0 < ∑ x ∈ R, α x := by push_cast at hsum; nlinarith
    have hRne : R.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hs
    let E := wrExp α F (k + 1) R T
    have hex : ∃ x ∈ R, wrExp α F k (R.erase x) (insert x T) ≤ E := by
      by_contra hall; push Not at hall
      have hlt : ∑ x ∈ R, α x * E < ∑ x ∈ R, α x * wrExp α F k (R.erase x) (insert x T) := by
        obtain ⟨x₀, hx₀, hαx₀⟩ : ∃ x ∈ R, 0 < α x := by
          by_contra h0; push Not at h0
          have : ∑ x ∈ R, α x = 0 := sum_eq_zero fun x hx => le_antisymm (h0 x hx) (hα0 x hx)
          linarith
        exact sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (hall x hx).le (hα0 x hx))
          ⟨x₀, hx₀, mul_lt_mul_of_pos_left (hall x₀ hx₀) hαx₀⟩
      rw [← sum_mul] at hlt
      have : ∑ x ∈ R, α x * wrExp α F k (R.erase x) (insert x T) = (∑ x ∈ R, α x) * E := by
        dsimp [E, wrExp]; rw [mul_div_cancel₀ _ hs.ne']
      linarith
    obtain ⟨x, hx, hle⟩ := hex
    have hsum' : 0 < (∑ y ∈ R.erase x, α y) - k * δ := by
      have h1 : α x + ∑ y ∈ R.erase x, α y = ∑ y ∈ R, α y := add_sum_erase R α hx
      have h2 := hαδ x hx
      push_cast at hsum; linarith
    obtain ⟨U, hUR, hUc, hFU⟩ := wrExp_exists_le α F k (R.erase x) (insert x T)
      (fun y hy => hα0 y (mem_of_mem_erase hy)) δ hδ0 (fun y hy => hαδ y (mem_of_mem_erase hy)) hsum'
    have hxU : x ∉ U := fun h => notMem_erase x R (hUR h)
    refine ⟨insert x U, insert_subset hx (hUR.trans (erase_subset _ _)), by rw [card_insert_of_notMem hxU, hUc], ?_⟩
    have : insert x U ∪ T = U ∪ insert x T := by ext z; simp
    rw [this]; exact hFU.trans hle

lemma wrExp_deg_le (G : SimpleGraph V) [DecidableRel G.Adj] (α : V → ℝ) (qstar δ : ℝ)
    (hq0 : 0 ≤ qstar) (hδ0 : 0 ≤ δ) :
    ∀ (k : ℕ) (R T : Finset V) (u : V), Disjoint R T → u ∉ R →
      (∀ x ∈ R, 0 ≤ α x) → (∀ x ∈ R, α x ≤ δ) →
      (∑ x ∈ R.filter (fun x => ¬ G.Adj u x), α x ≤ qstar) →
      0 < (∑ x ∈ R, α x) - (k : ℝ) * δ →
      wrExp α (fun S => (((S \ T).filter (fun x => ¬ G.Adj u x)).card : ℝ)) k R T ≤
        (k : ℝ) * qstar / ((∑ x ∈ R, α x) - k * δ)
  | 0, R, T, u, _, _, _, _, _, _ => by simp [wrExp]
  | k + 1, R, T, u, hdisj, huR, hα0, hαδ, hq, hsum => by
    let s := ∑ x ∈ R, α x
    have hsk1 : 0 < s - (k + 1 : ℕ) * δ := hsum
    have hsp : 0 < s := by push_cast at hsk1; nlinarith
    have hden_le : s - (k + 1 : ℕ) * δ ≤ s := by push_cast; nlinarith
    unfold wrExp
    have hterm : ∀ x ∈ R,
        wrExp α (fun S => (((S \ T).filter (fun z => ¬ G.Adj u z)).card : ℝ)) k (R.erase x) (insert x T) ≤
          (if ¬ G.Adj u x then (1 : ℝ) else 0) + (k : ℝ) * qstar / (s - (k + 1 : ℕ) * δ) := by
      intro x hx
      have hxT : x ∉ T := disjoint_left.mp hdisj hx
      have hcongr : ∀ k' (R' T' : Finset V), x ∉ R' → T ⊆ T' → x ∈ T' →
          wrExp α (fun S => (((S \ T).filter (fun z => ¬ G.Adj u z)).card : ℝ)) k' R' T' =
          wrExp α (fun S => (((S \ insert x T).filter (fun z => ¬ G.Adj u z)).card : ℝ) +
            (if ¬ G.Adj u x then (1 : ℝ) else 0)) k' R' T' := by
        intro k'; induction k' with
        | zero =>
          intro R' T' _ hTT' hxT'
          simp only [wrExp]
          have hset : T' \ T = insert x (T' \ insert x T) := by
            ext z; simp only [mem_sdiff, mem_insert]; constructor
            · rintro ⟨hz1, hz2⟩; by_cases h : z = x; exact Or.inl h; exact Or.inr ⟨hz1, fun h' => h'.elim h hz2⟩
            · rintro (rfl | ⟨hz1, hz2⟩); exact ⟨hxT', hxT⟩; exact ⟨hz1, fun h => hz2 (Or.inr h)⟩
          rw [hset, filter_insert]
          split_ifs with h
          · ring
          · rw [card_insert_of_notMem (by simp)]; push_cast; ring
        | succ k' ih =>
          intro R' T' hxR' hTT' hxT'
          simp only [wrExp]
          congr 1; refine sum_congr rfl fun y hy => congrArg (α y * ·) ?_
          exact ih (R'.erase y) (insert y T') (fun h => hxR' (mem_of_mem_erase h))
            (hTT'.trans (subset_insert _ _)) (mem_insert_of_mem hxT')
      have hadd_const : ∀ (k' : ℕ) (F : Finset V → ℝ) (c : ℝ) (R' T' : Finset V),
          (∀ y ∈ R', 0 ≤ α y) → (∀ y ∈ R', α y ≤ δ) → 0 < (∑ y ∈ R', α y) - (k' : ℝ) * δ →
          wrExp α (fun S => F S + c) k' R' T' = wrExp α F k' R' T' + c := by
        intro k'; induction k' with
        | zero => intro _ _ _ _ _ _ _; simp [wrExp]
        | succ k' ih =>
          intro F c R' T' h0 hδ hs'
          have hsp' : 0 < ∑ y ∈ R', α y := by push_cast at hs'; nlinarith
          simp only [wrExp]
          have hrew : ∑ y ∈ R', α y * wrExp α (fun S => F S + c) k' (R'.erase y) (insert y T') =
              ∑ y ∈ R', α y * (wrExp α F k' (R'.erase y) (insert y T') + c) := by
            refine sum_congr rfl fun y hy => congrArg (α y * ·) (ih F c _ _
              (fun z hz => h0 z (mem_of_mem_erase hz)) (fun z hz => hδ z (mem_of_mem_erase hz)) ?_)
            have := add_sum_erase R' α hy; have := hδ y hy; push_cast at hs'; linarith
          rw [hrew]; simp_rw [mul_add, sum_add_distrib, ← sum_mul, add_div, mul_div_cancel_left₀ _ hsp'.ne']
      have hsx : (∑ y ∈ R.erase x, α y) = s - α x := by linarith [add_sum_erase R α hx]
      have hsk_pos : 0 < s - α x - k * δ := by have := hαδ x hx; push_cast at hsk1; linarith
      rw [hcongr k (R.erase x) (insert x T) (notMem_erase x R) (subset_insert _ _) (mem_insert_self _ _),
          hadd_const k _ _ (R.erase x) (insert x T)
            (fun y hy => hα0 y (mem_of_mem_erase hy)) (fun y hy => hαδ y (mem_of_mem_erase hy)) (by linarith)]
      have hih := wrExp_deg_le G α qstar δ hq0 hδ0 k (R.erase x) (insert x T) u
        (disjoint_left.mpr fun z hz => by
          simp only [mem_insert, not_or]; exact ⟨ne_of_mem_erase hz, disjoint_left.mp hdisj (mem_of_mem_erase hz)⟩)
        (fun h => huR (mem_of_mem_erase h))
        (fun y hy => hα0 y (mem_of_mem_erase hy)) (fun y hy => hαδ y (mem_of_mem_erase hy))
        (by
          refine le_trans ?_ hq
          exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _))
            (fun y hy _ => hα0 y (mem_filter.mp hy).1))
        (by linarith)
      rw [hsx] at hih
      have hmon : (k : ℝ) * qstar / (s - α x - k * δ) ≤ (k : ℝ) * qstar / (s - (k + 1 : ℕ) * δ) := by
        apply div_le_div_of_nonneg_left (by positivity) hsk1
        have := hαδ x hx; push_cast; linarith
      linarith
    have hsum_le : ∑ x ∈ R, α x * wrExp α (fun S => (((S \ T).filter (fun z => ¬ G.Adj u z)).card : ℝ)) k (R.erase x) (insert x T) ≤
        qstar + s * ((k : ℝ) * qstar / (s - (k + 1 : ℕ) * δ)) := by
      calc _ ≤ ∑ x ∈ R, α x * ((if ¬ G.Adj u x then (1 : ℝ) else 0) + (k : ℝ) * qstar / (s - (k + 1 : ℕ) * δ)) :=
            sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hterm x hx) (hα0 x hx)
        _ = (∑ x ∈ R.filter (fun x => ¬ G.Adj u x), α x) + s * ((k : ℝ) * qstar / (s - (k + 1 : ℕ) * δ)) := by
            simp_rw [mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_one, mul_zero, sum_filter]; rfl
        _ ≤ qstar + s * ((k : ℝ) * qstar / (s - (k + 1 : ℕ) * δ)) := by linarith
    change (∑ x ∈ R, _) / s ≤ _
    rw [div_le_iff₀ hsp]
    have hq_le : qstar ≤ s * (qstar / (s - (k + 1 : ℕ) * δ)) := by
      rw [mul_div_assoc', le_div_iff₀ hsk1]; nlinarith
    have hrew : ((k + 1 : ℕ) : ℝ) * qstar / (s - (k + 1 : ℕ) * δ) * s =
        s * (qstar / (s - (k + 1 : ℕ) * δ)) + s * ((k : ℝ) * qstar / (s - (k + 1 : ℕ) * δ)) := by
      push_cast; ring
    linarith

lemma wrExp_add (α : V → ℝ) (F H : Finset V → ℝ) :
    ∀ k (R T : Finset V), wrExp α (fun S => F S + H S) k R T = wrExp α F k R T + wrExp α H k R T
  | 0, _, _ => rfl
  | k + 1, R, T => by
    simp only [wrExp]
    have : ∑ x ∈ R, α x * wrExp α (fun S => F S + H S) k (R.erase x) (insert x T) =
        (∑ x ∈ R, α x * wrExp α F k (R.erase x) (insert x T)) +
        (∑ x ∈ R, α x * wrExp α H k (R.erase x) (insert x T)) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => by rw [wrExp_add, mul_add]
    rw [this, add_div]

lemma wrExp_const_mul (α : V → ℝ) (c : ℝ) (F : Finset V → ℝ) :
    ∀ k (R T : Finset V), wrExp α (fun S => c * F S) k R T = c * wrExp α F k R T
  | 0, _, _ => rfl
  | k + 1, R, T => by
    simp only [wrExp]
    have : ∑ x ∈ R, α x * wrExp α (fun S => c * F S) k (R.erase x) (insert x T) =
        c * ∑ x ∈ R, α x * wrExp α F k (R.erase x) (insert x T) := by
      rw [mul_sum]; refine sum_congr rfl fun x _ => by rw [wrExp_const_mul]; ring
    rw [this, mul_div_assoc]

lemma wrExp_congr (α : V → ℝ) {F H : Finset V → ℝ} :
    ∀ k (R T : Finset V), (∀ S, T ⊆ S → S ⊆ R ∪ T → F S = H S) →
      wrExp α F k R T = wrExp α H k R T
  | 0, R, T, h => h T Subset.rfl (subset_union_right)
  | k + 1, R, T, h => by
    simp only [wrExp]; congr 1
    refine sum_congr rfl fun x hx => congrArg (α x * ·) (wrExp_congr α k _ _ fun S h1 h2 => ?_)
    refine h S ((subset_insert _ _).trans h1) (h2.trans ?_)
    intro z hz; simp only [mem_union, mem_erase, mem_insert] at hz ⊢
    rcases hz with ⟨_, hR⟩ | rfl | hT; exact Or.inl hR; exact Or.inl hx; exact Or.inr hT

lemma card_offDiag_filter_insert (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V} {U : Finset V} (hxU : x ∉ U) :
    (((insert x U).offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ) =
      ((U.offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ) +
      2 * ((U.filter (fun z => ¬ G.Adj x z)).card : ℝ) := by
  let A := U.offDiag.filter (fun p => ¬ G.Adj p.1 p.2)
  let B := (U.filter (fun z => ¬ G.Adj x z)).image (Prod.mk x)
  let C := (U.filter (fun z => ¬ G.Adj x z)).image (fun z => (z, x))
  have hunion : (insert x U).offDiag.filter (fun p => ¬ G.Adj p.1 p.2) = A ∪ B ∪ C := by
    ext ⟨a, b⟩
    simp only [A, B, C, mem_union, mem_filter, mem_offDiag, mem_insert, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | haU, rfl | hbU, hne⟩, hadj⟩
      · exact (hne rfl).elim
      · exact Or.inl (Or.inr ⟨b, ⟨hbU, hadj⟩, rfl, rfl⟩)
      · exact Or.inr ⟨a, ⟨haU, fun h => hadj h.symm⟩, rfl, rfl⟩
      · exact Or.inl (Or.inl ⟨⟨haU, hbU, hne⟩, hadj⟩)
    · rintro ((⟨⟨haU, hbU, hne⟩, hadj⟩ | ⟨z, ⟨hzU, hadj⟩, rfl, rfl⟩) | ⟨z, ⟨hzU, hadj⟩, rfl, rfl⟩)
      · exact ⟨⟨Or.inr haU, Or.inr hbU, hne⟩, hadj⟩
      · exact ⟨⟨Or.inl rfl, Or.inr hzU, fun h => hxU (h ▸ hzU)⟩, hadj⟩
      · exact ⟨⟨Or.inr hzU, Or.inl rfl, fun h => hxU (h.symm ▸ hzU)⟩, fun h => hadj h.symm⟩
  have hdAB : Disjoint A B := disjoint_left.mpr fun ⟨a, b⟩ hA hB => by
    simp only [A, B, mem_filter, mem_offDiag, mem_image, Prod.mk.injEq] at hA hB
    obtain ⟨_, _, rfl, _⟩ := hB; exact hxU hA.1.1
  have hdAC : Disjoint A C := disjoint_left.mpr fun ⟨a, b⟩ hA hC => by
    simp only [A, C, mem_filter, mem_offDiag, mem_image, Prod.mk.injEq] at hA hC
    obtain ⟨_, _, _, rfl⟩ := hC; exact hxU hA.1.2.1
  have hdBC : Disjoint B C := disjoint_left.mpr fun ⟨a, b⟩ hB hC => by
    simp only [B, C, mem_image, mem_filter, Prod.mk.injEq] at hB hC
    obtain ⟨_, ⟨hzU, _⟩, rfl, rfl⟩ := hB; obtain ⟨_, _, _, heq⟩ := hC; exact hxU (heq.symm ▸ hzU)
  have hcard : ((insert x U).offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card =
      A.card + 2 * (U.filter (fun z => ¬ G.Adj x z)).card := by
    rw [hunion, card_union_of_disjoint (disjoint_union_left.mpr ⟨hdAC, hdBC⟩), card_union_of_disjoint hdAB,
        card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    omega
  exact_mod_cast hcard

lemma wrExp_pairs_le (G : SimpleGraph V) [DecidableRel G.Adj] (α : V → ℝ) (qstar δ : ℝ)
    (hq0 : 0 ≤ qstar) (hδ0 : 0 ≤ δ) :
    ∀ (k : ℕ) (R T : Finset V), Disjoint R T →
      (∀ x ∈ R, 0 ≤ α x) → (∀ x ∈ R, α x ≤ δ) →
      (∀ u ∈ R, ∑ x ∈ (R.erase u).filter (fun x => ¬ G.Adj u x), α x ≤ qstar) →
      0 < (∑ x ∈ R, α x) - (k : ℝ) * δ →
      wrExp α (fun S => (((S \ T).offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ)) k R T ≤
        ((k * (k - 1) : ℕ) : ℝ) * qstar / ((∑ x ∈ R, α x) - k * δ)
  | 0, R, T, _, _, _, _, _ => by simp [wrExp]
  | k + 1, R, T, hdisj, hα0, hαδ, hq, hsum => by
    let s := ∑ x ∈ R, α x
    have hsk1 : 0 < s - (k + 1 : ℕ) * δ := hsum
    have hsp : 0 < s := by push_cast at hsk1; nlinarith
    unfold wrExp
    have hterm : ∀ x ∈ R,
        wrExp α (fun S => (((S \ T).offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ)) k (R.erase x) (insert x T) ≤
          ((k + 1) * k : ℕ) * qstar / (s - (k + 1 : ℕ) * δ) := by
      intro x hx
      have hxT : x ∉ T := disjoint_left.mp hdisj hx
      have hcongr : wrExp α (fun S => (((S \ T).offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ)) k (R.erase x) (insert x T) =
          wrExp α (fun S => (((S \ insert x T).offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ) +
            2 * (((S \ insert x T).filter (fun z => ¬ G.Adj x z)).card : ℝ)) k (R.erase x) (insert x T) := by
        refine wrExp_congr α k _ _ fun S h1 _ => ?_
        have hxS : x ∈ S := h1 (mem_insert_self _ _)
        have hset : S \ T = insert x (S \ insert x T) := by
          ext z; simp only [mem_sdiff, mem_insert]; constructor
          · rintro ⟨hz1, hz2⟩; by_cases h : z = x; exact Or.inl h; exact Or.inr ⟨hz1, fun h' => h'.elim h hz2⟩
          · rintro (rfl | ⟨hz1, hz2⟩); exact ⟨hxS, hxT⟩; exact ⟨hz1, fun h => hz2 (Or.inr h)⟩
        rw [hset]
        exact card_offDiag_filter_insert G (by simp)
      rw [hcongr, wrExp_add, wrExp_const_mul]
      have hsx : ∑ y ∈ R.erase x, α y = s - α x := by linarith [add_sum_erase R α hx]
      have hsk_pos : 0 < (∑ y ∈ R.erase x, α y) - k * δ := by have := hαδ x hx; push_cast at hsk1; linarith
      have hdisj' : Disjoint (R.erase x) (insert x T) := disjoint_left.mpr fun z hz => by
        simp only [mem_insert, not_or]; exact ⟨ne_of_mem_erase hz, disjoint_left.mp hdisj (mem_of_mem_erase hz)⟩
      have hih1 := wrExp_pairs_le G α qstar δ hq0 hδ0 k (R.erase x) (insert x T) hdisj'
        (fun y hy => hα0 y (mem_of_mem_erase hy)) (fun y hy => hαδ y (mem_of_mem_erase hy))
        (fun u hu => (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset_erase u (erase_subset x R)))
          (fun y hy _ => hα0 y (mem_of_mem_erase (mem_filter.mp hy).1))).trans (hq u (mem_of_mem_erase hu)))
        hsk_pos
      have hih2 := wrExp_deg_le G α qstar δ hq0 hδ0 k (R.erase x) (insert x T) x hdisj' (notMem_erase x R)
        (fun y hy => hα0 y (mem_of_mem_erase hy)) (fun y hy => hαδ y (mem_of_mem_erase hy)) (hq x hx) hsk_pos
      have hden_ge : s - (k + 1 : ℕ) * δ ≤ (∑ y ∈ R.erase x, α y) - k * δ := by
        have := hαδ x hx; push_cast; linarith
      have hb1 := hih1.trans (div_le_div_of_nonneg_left (by positivity) hsk1 hden_ge)
      have hb2 := hih2.trans (div_le_div_of_nonneg_left (by positivity) hsk1 hden_ge)
      have hnat : ((k * (k - 1) : ℕ) : ℝ) + 2 * (k : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
        cases k with
        | zero => simp
        | succ k' => simp; ring
      have : ((k * (k - 1) : ℕ) : ℝ) * qstar / (s - (k + 1 : ℕ) * δ) +
          2 * ((k : ℝ) * qstar / (s - (k + 1 : ℕ) * δ)) =
          (((k + 1) * k : ℕ) : ℝ) * qstar / (s - (k + 1 : ℕ) * δ) := by
        rw [← hnat]; ring
      linarith
    have hsum_le : ∑ x ∈ R, α x * wrExp α (fun S => (((S \ T).offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ)) k (R.erase x) (insert x T) ≤
        (((k + 1) * k : ℕ) : ℝ) * qstar / (s - (k + 1 : ℕ) * δ) * s := by
      rw [mul_comm _ s, sum_mul]
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hterm x hx) (hα0 x hx)
    change (∑ x ∈ R, _) / s ≤ _
    rw [div_le_iff₀ hsp, Nat.add_sub_cancel]
    exact hsum_le

/-- Without-replacement sampling: if every blue neighbourhood has `α`-mass `≤ q*` and `m*δ < 1`,
    then some `m`-subset `T ⊆ X` has red density `≥ 1 - q*/(1 - m*δ)`. -/
lemma exists_dense_subset_of_blue_cap (G : SimpleGraph V) [DecidableRel G.Adj]
    {X : Finset V} {α : V → ℝ} {δ qstar : ℝ}
    (hα0 : ∀ x ∈ X, 0 ≤ α x) (hαδ : ∀ x ∈ X, α x ≤ δ) (hα1 : ∑ x ∈ X, α x = 1)
    (hq : ∀ u ∈ X, ∑ v ∈ (X.erase u).filter (fun v => ¬ G.Adj u v), α v ≤ qstar)
    {m : ℕ} (hm : 2 ≤ m) (hmd : (m : ℝ) * δ < 1) :
    ∃ T ⊆ X, T.card = m ∧ HasRedDensity G T (1 - qstar / (1 - (m : ℝ) * δ)) := by
  have hXne : X.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hα1
  have hq0 : 0 ≤ qstar := by
    obtain ⟨u, hu⟩ := hXne
    exact (sum_nonneg fun v hv => hα0 v (mem_of_mem_erase (mem_filter.mp hv).1)).trans (hq u hu)
  have hδ0 : 0 ≤ δ := by obtain ⟨u, hu⟩ := hXne; exact (hα0 u hu).trans (hαδ u hu)
  have hsum : 0 < (∑ x ∈ X, α x) - (m : ℝ) * δ := by linarith
  obtain ⟨T, hTX, hTc, hTle⟩ := wrExp_exists_le α
    (fun S => (((S \ ∅).offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ)) m X ∅ hα0 δ hδ0 hαδ hsum
  have hpl := wrExp_pairs_le G α qstar δ hq0 hδ0 m X ∅ (disjoint_empty_right X) hα0 hαδ hq hsum
  simp only [union_empty, sdiff_empty] at hTle hpl
  rw [hα1] at hpl
  have hblue : ((T.offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ) ≤
      ((m * (m - 1) : ℕ) : ℝ) * (qstar / (1 - (m : ℝ) * δ)) := by
    rw [← mul_div_assoc]; exact hTle.trans hpl
  refine ⟨T, hTX, hTc, by omega, ?_⟩
  rw [hTc]
  have htot : (T.offDiag.card : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
    rw [offDiag_card, hTc, show m * m - m = m * (m - 1) by rw [Nat.mul_sub_left_distrib, Nat.mul_one]]
  have hsplit : redPairs G T + ((T.offDiag.filter (fun p => ¬ G.Adj p.1 p.2)).card : ℝ) = (T.offDiag.card : ℝ) := by
    unfold redPairs edgeInd
    rw [sum_boole, ← Nat.cast_add, card_filter_add_card_filter_not]
  linarith

/-- Balanced bipartition preserving red density. -/
lemma exists_balanced_bipartition (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {p : ℝ} (hd : HasRedDensity G S p) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = S ∧
      X.card = S.card / 2 ∧ Y.card = S.card - S.card / 2 ∧
      p * (X.card : ℝ) * (Y.card : ℝ) ≤ ∑ x ∈ X, ∑ y ∈ Y, edgeInd G x y := by
  set n := S.card
  set m := n / 2
  have hn2 : 2 ≤ n := hd.1
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n := by omega
  let P := S.powersetCard m
  have hPne : P.Nonempty := powersetCard_nonempty.mpr hmn
  -- Double counting ∑_{X ∈ P} ∑_{x ∈ X, y ∈ S \ X} h_{xy}
  have hcnt : ∀ u ∈ S.offDiag,
      (P.filter (fun X => u.1 ∈ X ∧ u.2 ∉ X)).card = Nat.choose (n - 2) (m - 1) := by
    rintro ⟨a, b⟩ hab
    rw [mem_offDiag] at hab
    obtain ⟨ha, hb, hne⟩ := hab
    let S' := (S.erase a).erase b
    have hS'c : S'.card = n - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hb⟩), card_erase_of_mem ha]; omega
    rw [← hS'c, ← card_powersetCard]
    refine card_bij (fun X _ => X.erase a) ?_ ?_ ?_
    · intro X hX
      simp only [P, mem_filter, mem_powersetCard] at hX
      refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hX.2.1, hX.1.2]⟩
      intro z hz; simp only [S', mem_erase] at hz ⊢
      exact ⟨fun h => hX.2.2 (h ▸ hz.2), hz.1, hX.1.1 hz.2⟩
    · intro X₁ hX₁ X₂ hX₂ heq
      simp only [mem_filter] at hX₁ hX₂
      rw [← insert_erase hX₁.2.1, ← insert_erase hX₂.2.1, heq]
    · intro Z hZ
      rw [mem_powersetCard] at hZ
      have haZ : a ∉ Z := fun h => by
        have := hZ.1 h; simp [S'] at this
      have hbZ : b ∉ Z := fun h => by
        have := hZ.1 h; simp [S'] at this
      refine ⟨insert a Z, ?_, erase_insert haZ⟩
      simp only [P, mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset ha (hZ.1.trans ((erase_subset _ _).trans (erase_subset _ _))),
        by rw [card_insert_of_notMem haZ, hZ.2]; omega⟩, mem_insert_self _ _,
        fun h => (mem_insert.mp h).elim hne.symm hbZ⟩
  have hsum_eq : ∑ X ∈ P, ∑ x ∈ X, ∑ y ∈ S \ X, edgeInd G x y =
      (Nat.choose (n - 2) (m - 1) : ℝ) * redPairs G S := by
    have hinner : ∀ X ∈ P, ∑ x ∈ X, ∑ y ∈ S \ X, edgeInd G x y =
        ∑ u ∈ S.offDiag, if u.1 ∈ X ∧ u.2 ∈ S \ X then edgeInd G u.1 u.2 else 0 := by
      intro X hX
      rw [mem_powersetCard] at hX
      rw [← sum_product', ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext ⟨a, b⟩; simp only [mem_product, mem_filter, mem_offDiag, mem_sdiff]
      constructor
      · rintro ⟨ha, hb, hbn⟩; exact ⟨⟨hX.1 ha, hb, fun h => hbn (h ▸ ha)⟩, ha, hb, hbn⟩
      · rintro ⟨_, ha, hb, hbn⟩; exact ⟨ha, hb, hbn⟩
    rw [sum_congr rfl hinner, sum_comm, redPairs, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hfil : ∑ X ∈ P, (if u.1 ∈ X ∧ u.2 ∈ S \ X then edgeInd G u.1 u.2 else 0) =
        ((P.filter (fun X => u.1 ∈ X ∧ u.2 ∉ X)).card : ℝ) * edgeInd G u.1 u.2 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]; congr 1
      norm_cast; refine congrArg card (filter_congr fun X _ => ?_)
      simp [(mem_offDiag.mp hu).2.1]
    rw [hfil, hcnt u hu]
  have hchoose_id : (Nat.choose (n - 2) (m - 1) : ℝ) * ((n * (n - 1) : ℕ) : ℝ) =
      (Nat.choose n m : ℝ) * (m : ℝ) * ((n - m : ℕ) : ℝ) := by
    have h1 : n * (n - 1) * Nat.choose (n - 2) (m - 1) = Nat.choose n m * m * (n - m) := by
      have c1 := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
      -- Use standard binomial identity: n * C(n-1, m-1) = m * C(n, m) and (n-1) * C(n-2, m-1) = (n-m) * C(n-1, m-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hm1] at c1
      have hsym1 : Nat.choose (n - 1) (m - 1) = Nat.choose (n - 1) (n - m) := by
        rw [← Nat.choose_symm (by omega : m - 1 ≤ n - 1)]; congr 1; omega
      have hsym2 : Nat.choose (n - 2) (m - 1) = Nat.choose (n - 2) (n - m - 1) := by
        rw [← Nat.choose_symm (by omega : m - 1 ≤ n - 2)]; congr 1; omega
      have c4 := Nat.add_one_mul_choose_eq (n - 2) (n - m - 1)
      rw [show n - 2 + 1 = n - 1 by omega,
          Nat.sub_add_cancel (by omega : 1 ≤ n - m)] at c4
      rw [hsym2]
      calc n * (n - 1) * Nat.choose (n - 2) (n - m - 1)
          = n * ((n - 1) * Nat.choose (n - 2) (n - m - 1)) := by ring
        _ = n * ((n - m) * Nat.choose (n - 1) (n - m)) := by rw [c4]; ring
        _ = (n * Nat.choose (n - 1) (m - 1)) * (n - m) := by rw [← hsym1]; ring
        _ = (Nat.choose n m * m) * (n - m) := by rw [c1]
    exact_mod_cast (by rw [Nat.mul_comm] at h1; exact h1 :
      Nat.choose (n - 2) (m - 1) * (n * (n - 1)) = Nat.choose n m * m * (n - m))
  have havg : (P.card : ℝ) * (p * (m : ℝ) * ((n - m : ℕ) : ℝ)) ≤
      ∑ X ∈ P, ∑ x ∈ X, ∑ y ∈ S \ X, edgeInd G x y := by
    rw [hsum_eq, card_powersetCard]
    have hmul := mul_le_mul_of_nonneg_left hd.2 (Nat.cast_nonneg (Nat.choose (n - 2) (m - 1)))
    have : (Nat.choose (n - 2) (m - 1) : ℝ) * (p * ((n * (n - 1) : ℕ) : ℝ)) =
        (Nat.choose n m : ℝ) * (p * (m : ℝ) * ((n - m : ℕ) : ℝ)) := by
      calc _ = p * ((Nat.choose (n - 2) (m - 1) : ℝ) * ((n * (n - 1) : ℕ) : ℝ)) := by ring
        _ = p * ((Nat.choose n m : ℝ) * (m : ℝ) * ((n - m : ℕ) : ℝ)) := by rw [hchoose_id]
        _ = _ := by ring
    linarith
  obtain ⟨X, hXP, hXge⟩ : ∃ X ∈ P, p * (m : ℝ) * ((n - m : ℕ) : ℝ) ≤ ∑ x ∈ X, ∑ y ∈ S \ X, edgeInd G x y := by
    by_contra hall; push Not at hall
    have hlt := sum_lt_sum_of_nonempty hPne hall
    rw [sum_const, nsmul_eq_mul] at hlt; linarith
  rw [mem_powersetCard] at hXP
  exact ⟨X, S \ X, disjoint_sdiff, union_sdiff_of_subset hXP.1, hXP.2,
    by rw [card_sdiff_of_subset hXP.1, hXP.2], by rwa [hXP.2, card_sdiff_of_subset hXP.1, hXP.2]⟩

end Combinatorics

end C17a
