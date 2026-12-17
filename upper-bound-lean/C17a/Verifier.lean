module

public import C17a.LogArith

@[expose] public section

namespace C17a

/-- Interpret a `2^50`-scaled `Nat` as a real number. -/
noncomputable def toR (n : ℕ) : ℝ := (n : ℝ) / (SC : ℝ)

lemma toR_nonneg (n : ℕ) : 0 ≤ toR n := div_nonneg (Nat.cast_nonneg n) SC_pos.le
lemma toR_pos {n : ℕ} (h : 0 < n) : 0 < toR n := div_pos (by exact_mod_cast h) SC_pos
lemma toR_lt_one {n : ℕ} (h : n < SC) : toR n < 1 := (div_lt_one SC_pos).mpr (by exact_mod_cast h)
lemma toR_le_one {n : ℕ} (h : n ≤ SC) : toR n ≤ 1 := (div_le_one SC_pos).mpr (by exact_mod_cast h)
lemma toR_mono {a b : ℕ} (h : a ≤ b) : toR a ≤ toR b := div_le_div_of_nonneg_right (by exact_mod_cast h) SC_pos.le
lemma toR_add (a b : ℕ) : toR (a + b) = toR a + toR b := by unfold toR; push_cast; rw [add_div]
lemma one_sub_toR {n : ℕ} (h : n ≤ SC) : 1 - toR n = toR (SC - n) := by
  unfold toR; rw [Nat.cast_sub h, sub_div, div_self SC_ne]
lemma toR_divUp_mul {a b : ℕ} : toR a * toR b ≤ toR (divUp (a * b) SC) := by
  have hSCn : 0 < SC := by unfold SC; decide
  have h := div_le_divUp (a := a * b) hSCn
  unfold toR; push_cast at h
  calc (a : ℝ) / SC * ((b : ℝ) / SC) = (a : ℝ) * b / SC / SC := by ring
    _ ≤ (divUp (a * b) SC : ℝ) / SC := div_le_div_of_nonneg_right h SC_pos.le

/-- Core divergence upper bound given precomputed integer log bounds `l1, l2`. -/
def divHiWith (p r l1 l2 : ℕ) : ℕ :=
  let sp := Nat.sub SC p
  let v2 := Nat.add (Nat.mul p SC) (Nat.mul sp r)
  let pos := Nat.mul v2 l1
  let neg := Nat.mul (Nat.mul sp (Nat.sub SC r)) l2
  match Nat.ble neg pos with
  | true => divUp (Nat.sub pos neg) 1267650600228229401496703205376
  | false => 0

/-- Certified upper bound on `D_p(r)` at scale `SC`. -/
def divHi (p r : ℕ) : ℕ :=
  divHiWith p r (logLH (p * SC + (SC - p) * r) (p * SC)).2 (logLH SC (SC - r)).1

private lemma divHiWith_sound {p r l1 l2 : ℕ} (hp0 : 0 < p) (hp1 : p < SC) (hr1 : r < SC)
    (hl1 : Real.log (((p * SC + (SC - p) * r : ℕ) : ℝ) / ((p * SC : ℕ) : ℝ)) ≤ (l1 : ℝ) / SC)
    (hl2 : (l2 : ℝ) / SC ≤ Real.log ((SC : ℝ) / ((SC - r : ℕ) : ℝ))) :
    Dp (toR p) (toR r) ≤ toR (divHiWith p r l1 l2) := by
  have hSCn : 0 < SC := by unfold SC; decide
  have hSCr : (0 : ℝ) < SC := SC_pos
  have hSCn0 : (SC : ℝ) ≠ 0 := SC_ne
  set v2 := p * SC + (SC - p) * r
  have hv_eq : toR p + (1 - toR p) * toR r = (v2 : ℝ) / ((SC : ℝ) * SC) := by
    rw [one_sub_toR hp1.le]; unfold toR; dsimp [v2]; push_cast; field_simp
  have hvp_eq : (toR p + (1 - toR p) * toR r) / toR p = (v2 : ℝ) / ((p * SC : ℕ) : ℝ) := by
    rw [hv_eq]; unfold toR; push_cast
    have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
    field_simp
  have h1v_eq : (1 - toR p) * (1 - toR r) = (((SC - p) * (SC - r) : ℕ) : ℝ) / ((SC : ℝ) * SC) := by
    rw [one_sub_toR hp1.le, one_sub_toR hr1.le]; unfold toR; rw [Nat.cast_mul]; ring
  have h1r_log : Real.log (1 - toR r) ≤ -((l2 : ℝ) / SC) := by
    rw [one_sub_toR hr1.le]; unfold toR
    have h1 : Real.log (((SC - r : ℕ) : ℝ) / SC) = -Real.log ((SC : ℝ) / ((SC - r : ℕ) : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    rw [h1]; linarith only [hl2]
  have hDp_le : Dp (toR p) (toR r) ≤
      (((v2 * l1 : ℕ) : ℝ) - (((SC - p) * (SC - r) * l2 : ℕ) : ℝ)) / ((SC : ℝ) * SC * SC) := by
    have hDp_rw : Dp (toR p) (toR r) =
        (toR p + (1 - toR p) * toR r) * Real.log ((toR p + (1 - toR p) * toR r) / toR p) +
        (1 - toR p) * (1 - toR r) * Real.log (1 - toR r) := by unfold Dp; ring
    rw [hDp_rw, hvp_eq, h1v_eq, hv_eq]
    have ht1 : (v2 : ℝ) / ((SC : ℝ) * SC) * Real.log ((v2 : ℝ) / ((p * SC : ℕ) : ℝ)) ≤
        ((v2 * l1 : ℕ) : ℝ) / ((SC : ℝ) * SC * SC) := by
      have hm := mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ (v2 : ℝ) / ((SC : ℝ) * SC))
      rw [Nat.cast_mul v2 l1]; exact hm.trans_eq (by ring)
    have ht2 : (((SC - p) * (SC - r) : ℕ) : ℝ) / ((SC : ℝ) * SC) * Real.log (1 - toR r) ≤
        -((((SC - p) * (SC - r) * l2 : ℕ) : ℝ) / ((SC : ℝ) * SC * SC)) := by
      have hm := mul_le_mul_of_nonneg_left h1r_log (by positivity : 0 ≤ (((SC - p) * (SC - r) : ℕ) : ℝ) / ((SC : ℝ) * SC))
      rw [Nat.cast_mul ((SC - p) * (SC - r)) l2]; exact hm.trans_eq (by ring)
    rw [sub_div]; linarith only [ht1, ht2]
  have hsc2 : (1267650600228229401496703205376 : ℕ) = SC * SC := by unfold SC; decide
  unfold divHiWith; dsimp only
  cases hble : Nat.ble (Nat.mul (Nat.mul (Nat.sub SC p) (Nat.sub SC r)) l2) (Nat.mul (Nat.add (Nat.mul p SC) (Nat.mul (Nat.sub SC p) r)) l1)
  · dsimp only; unfold toR; simp only [Nat.cast_zero, zero_div]
    have hnot : ¬ (SC - p) * (SC - r) * l2 ≤ v2 * l1 := fun h => by
      have : Nat.ble (Nat.mul (Nat.mul (Nat.sub SC p) (Nat.sub SC r)) l2) (Nat.mul (Nat.add (Nat.mul p SC) (Nat.mul (Nat.sub SC p) r)) l1) = true := Nat.ble_eq.mpr h
      rw [this] at hble; cases hble
    have hlt : ((v2 * l1 : ℕ) : ℝ) ≤ (((SC - p) * (SC - r) * l2 : ℕ) : ℝ) := by
      exact_mod_cast (not_le.mp hnot).le
    exact hDp_le.trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [hlt]) (by positivity))
  · dsimp only
    have hle : (SC - p) * (SC - r) * l2 ≤ v2 * l1 := Nat.ble_eq.mp hble
    change Dp (toR p) (toR r) ≤ toR (divUp (v2 * l1 - (SC - p) * (SC - r) * l2) 1267650600228229401496703205376)
    rw [hsc2]
    refine hDp_le.trans ?_
    have hd := div_le_divUp (a := v2 * l1 - (SC - p) * (SC - r) * l2) (Nat.mul_pos hSCn hSCn)
    unfold toR; rw [Nat.cast_sub hle, Nat.cast_mul SC SC] at hd
    have hdiv := div_le_div_of_nonneg_right hd hSCr.le
    rw [div_div] at hdiv; exact hdiv

lemma divHi_sound {p r : ℕ} (hp0 : 0 < p) (hp1 : p < SC) (hr1 : r < SC) :
    Dp (toR p) (toR r) ≤ toR (divHi p r) := by
  have hSCn : 0 < SC := by unfold SC; decide
  have h1 := (logLH_sound (a := p * SC + (SC - p) * r) (b := p * SC) (Nat.mul_pos hp0 hSCn) (Nat.le_add_right _ _)).2
  have h2 := (logLH_sound (a := SC) (b := SC - r) (Nat.sub_pos_of_lt hr1) (Nat.sub_le SC r)).1
  exact divHiWith_sound hp0 hp1 hr1 h1 h2

/-- Core initial check with precomputed integer bounds `ls1, ls2, D`. -/
def initCheckWith (p lp s r aI w C ls1 ls2 D : ℕ) : Bool :=
  decide (0 < p ∧ p < SC ∧ 0 < s ∧ s < SC ∧ 0 < r ∧ r < SC ∧ 0 < w ∧ 0 < C ∧
          lp * r * SC + w * (ls1 * r + s * (SC - r)) ≤ aI * r * SC ∧
          D * SC * SC + w * ls2 * SC ≤ C * SC * SC + w * (SC - s) * (SC - r))

/-- Certified check for an initial pair bound `(w, aI, bI, C)` from `IsRamseyExpBound aI bI γ`. -/
def initCheck (p lp s r aI w C : ℕ) : Bool :=
  if 0 < p ∧ p < SC ∧ 0 < s ∧ s < SC ∧ 0 < r ∧ r < SC ∧ 0 < w ∧ 0 < C then
    initCheckWith p lp s r aI w C (logLH SC (SC - s)).2 (logLH SC s).2 (divHi p r)
  else false

lemma log_one_div_toR {q : ℕ} (hq0 : 0 < q) (hq1 : q ≤ SC) :
    Real.log (1 / toR q) ≤ toR (logLH SC q).2 := by
  have h := (logLH_sound hq0 hq1).2
  unfold toR
  rwa [one_div_div]

private lemma initCheckWith_sound {p lp s r aI bI w C ls1 ls2 D : ℕ} {γ : ℝ}
    (hlp : Real.log (1 / toR p) ≤ toR lp)
    (hls1 : Real.log (1 / (1 - toR s)) ≤ toR ls1)
    (hls2 : Real.log (1 / toR s) ≤ toR ls2)
    (hD : Dp (toR p) (toR r) ≤ toR D)
    (hok : initCheckWith p lp s r aI w C ls1 ls2 D = true)
    (hJ : IsRamseyExpBound (toR aI) (toR bI) γ) :
    0 < w ∧ 0 < p ∧ p < SC ∧ IsPairBound (toR p) (toR w) (toR aI) (toR bI) (toR C) γ := by
  unfold initCheckWith at hok; simp only [decide_eq_true_eq] at hok
  obtain ⟨hp0, hp1, hs0, hs1, hr0, hr1, hw0, _, h1, h2⟩ := hok
  refine ⟨hw0, hp0, hp1, ub_initial (toR_pos hp0) (toR_lt_one hp1) (toR_pos hw0) (toR_nonneg C) (toR_pos hr0) (toR_lt_one hr1) hJ ?_⟩
  intro q ⟨hq0, hq1⟩
  let z : ℝ := toR w * (1 - toR s) * (1 - toR r) / toR r
  have hrp : 0 < toR r := toR_pos hr0
  have hrz : toR r * z = toR w * (1 - toR s) * (1 - toR r) := mul_div_cancel₀ _ hrp.ne'
  have h1r : (lp : ℝ) * r * SC + w * ((ls1 : ℝ) * r + s * (SC - r : ℕ)) ≤ aI * r * SC := by exact_mod_cast h1
  have h2r : (D : ℝ) * SC * SC + w * (ls2 : ℝ) * SC ≤
      C * SC * SC + w * ((SC - s : ℕ) : ℝ) * ((SC - r : ℕ) : ℝ) := by exact_mod_cast h2
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr0
  have hsr : (0 : ℝ) < ((SC - s : ℕ) : ℝ) := by exact_mod_cast (show 0 < SC - s by omega)
  have hSCn0 : (SC : ℝ) ≠ 0 := SC_ne
  have hA : Real.log (1 / toR p) + toR w * Real.log (1 / (1 - toR s)) + toR s / (1 - toR s) * z ≤ toR aI := by
    have hsub : toR lp + toR w * toR ls1 + toR s / (1 - toR s) * z ≤ toR aI := by
      dsimp [z]; rw [one_sub_toR hs1.le, one_sub_toR hr1.le]; unfold toR
      have hmul : (lp : ℝ) / SC + (w : ℝ) / SC * ((ls1 : ℝ) / SC) +
          (s : ℝ) / SC / (((SC - s : ℕ) : ℝ) / SC) * ((w : ℝ) / SC * (((SC - s : ℕ) : ℝ) / SC) * (((SC - r : ℕ) : ℝ) / SC) / ((r : ℝ) / SC)) =
          ((lp : ℝ) * r * SC + w * ((ls1 : ℝ) * r + s * (SC - r : ℕ))) / (r * SC * SC) := by
        field_simp; ring
      rw [hmul, div_le_div_iff₀ (mul_pos (mul_pos hrr SC_pos) SC_pos) SC_pos]
      exact (mul_le_mul_of_nonneg_right h1r SC_pos.le).trans_eq (by ring)
    have hwm := mul_le_mul_of_nonneg_left hls1 (toR_pos hw0).le
    linarith only [hsub, hlp, hwm]
  have hC : Dp (toR p) (toR r) + toR w * Real.log (1 / toR s) - toR r * z ≤ toR C := by
    rw [hrz]
    have hsub : toR D + toR w * toR ls2 - toR w * (1 - toR s) * (1 - toR r) ≤ toR C := by
      rw [one_sub_toR hs1.le, one_sub_toR hr1.le]; unfold toR
      have hSC3 : (0 : ℝ) < (SC : ℝ) * SC * SC := mul_pos (mul_pos SC_pos SC_pos) SC_pos
      have hl : ((D : ℝ) / SC + (w : ℝ) / SC * ((ls2 : ℝ) / SC) -
          (w : ℝ) / SC * (((SC - s : ℕ) : ℝ) / SC) * (((SC - r : ℕ) : ℝ) / SC)) * ((SC : ℝ) * SC * SC) =
          (D : ℝ) * SC * SC + w * (ls2 : ℝ) * SC - w * ((SC - s : ℕ) : ℝ) * ((SC - r : ℕ) : ℝ) := by
        field_simp
      have hr' : (C : ℝ) / SC * ((SC : ℝ) * SC * SC) = (C : ℝ) * SC * SC := by field_simp
      exact le_of_mul_le_mul_right (by linarith only [h2r, hl, hr']) hSC3
    have hwm := mul_le_mul_of_nonneg_left hls2 (toR_pos hw0).le
    linarith only [hsub, hD, hwm]
  exact Efn_nonpos_unit (toR_pos hs0) (toR_lt_one hs1) (toR_nonneg r) (toR_pos hw0) hA hC hq0 hq1 hrz

lemma ite_false_eq {c : Prop} [Decidable c] {b : Bool}
    (h : (if c then b else false) = true) : c ∧ b = true := by
  by_cases hc : c
  · exact ⟨hc, by simpa [hc] using h⟩
  · exfalso; simp [hc] at h

lemma initCheck_sound {p lp s r aI bI w C : ℕ} {γ : ℝ}
    (hlp : Real.log (1 / toR p) ≤ toR lp)
    (hok : initCheck p lp s r aI w C = true)
    (hJ : IsRamseyExpBound (toR aI) (toR bI) γ) :
    0 < w ∧ 0 < p ∧ p < SC ∧ IsPairBound (toR p) (toR w) (toR aI) (toR bI) (toR C) γ := by
  obtain ⟨⟨hp0, hp1, hs0, hs1, _, hr1, _, _⟩, hok'⟩ := ite_false_eq hok
  exact initCheckWith_sound hlp
    (by rw [one_sub_toR hs1.le]; exact log_one_div_toR (by omega) (Nat.sub_le SC s))
    (log_one_div_toR hs0 hs1.le)
    (divHi_sound hp0 hp1 hr1) hok' hJ

/-- Heuristic Padé-(4,4) choice of `r ∈ [0, SC)` (untrusted; certified below). -/
def pickR (p x zxPos : ℕ) : ℕ :=
  match Nat.ble zxPos 0 with
  | true => 0
  | false =>
    let u := Nat.div zxPos (Nat.mul x (Nat.sub 1125899906842624 p))
    let us := Nat.div u 1048576
    match Nat.ble 8589934592 us with
    | true => 1125899906841624
    | false =>
      let u2 := Nat.mul us us
      let u3 := Nat.mul u2 us
      let u4 := Nat.mul u2 u2
      let diff := Nat.add (Nat.mul 2079739265999438861830528696320 us) (Nat.mul 42949672960 u3)
      let qpos := Nat.add (Nat.add 2233103032918658666478395861270978887680 (Nat.mul 207525870829232455680 u2)) u4
      let qneg := Nat.add (Nat.mul 1039869632999719430915264348160 us) (Nat.mul 21474836480 u3)
      match Nat.ble qpos qneg with
      | true => 1125899906841624
      | false =>
        let Q := Nat.sub qpos qneg
        let v := Nat.mul p diff
        let r := Nat.div v (Nat.add (Nat.div v 1125899906842624) Q)
        match Nat.ble 1125899906842624 r with
        | true => 1125899906841624
        | false => r

/-- Helper guard for the nonnegative-`zxn` branch of `advCond`. -/
def advCondPos (lhs1 rhs1 rz lim : ℕ) : Bool :=
  Nat.ble lhs1 (Nat.add rhs1 rz) && Nat.ble rz lim

/-- Boolean soundness guard for a candidate new pair-bound state `(wn, An, Cn)` via direct `Nat` primitives. -/
def advCond (lp x L1 L2 wn An Cn r D : ℕ) : Bool :=
  let sx := Nat.sub SC x
  let xsc := Nat.mul x SC
  let anP := Nat.mul An SC
  let anN := Nat.add (Nat.mul lp SC) (Nat.mul wn L1)
  let lhs1 := Nat.mul (Nat.add (Nat.mul D SC) (Nat.mul wn L2)) xsc
  let rhs1 := Nat.mul Cn (Nat.mul xsc SC)
  cond (Nat.ble anN anP)
    (advCondPos lhs1 rhs1 (Nat.mul r (Nat.mul sx (Nat.sub anP anN)))
      (Nat.mul (Nat.mul (Nat.mul wn sx) (Nat.sub SC r)) x))
    (Nat.ble (Nat.add lhs1 (Nat.mul r (Nat.mul sx (Nat.sub anN anP)))) rhs1)

/-- Guarded state update given explicit candidate `(wn, An, Cn)`. -/
def advStepCond (lp x L1 L2 w A C r D wn An Cn : ℕ) : ℕ × ℕ × ℕ :=
  cond (advCond lp x L1 L2 wn An Cn r D) (wn, An, Cn) (w, A, C)

/-- Core self-certifying step given explicit integer candidates `(r, D, delta)`. -/
def advStepWith (lp x L1 L2 al th w A C r D delta : ℕ) : ℕ × ℕ × ℕ :=
  advStepCond lp x L1 L2 w A C r D (Nat.add w delta) (Nat.add A (divUp (Nat.mul delta al) SC)) (Nat.add C (divUp (Nat.mul delta th) SC))

/-- Positive-delta guard wrapper for `advStepWith`. -/
def advStepNZ (lp x L1 L2 al th w A C r D delta : ℕ) : ℕ × ℕ × ℕ :=
  cond (Nat.ble delta 0) (w, A, C) (advStepWith lp x L1 L2 al th w A C r D delta)

/-- Step given explicit `(r, zxPos, D)` after checking `r < SC`. -/
def advStepRD (lp x L1 L2 al th w A C r zxPos D : ℕ) : ℕ × ℕ × ℕ :=
  let sx := Nat.sub SC x
  let xsc := Nat.mul x SC
  let rsx := Nat.mul r sx
  let denP := Nat.add (Nat.mul L2 xsc) (Nat.mul rsx L1)
  let denN := Nat.add (Nat.mul th xsc) (Nat.mul rsx al)
  let numP := Nat.add (Nat.mul C (Nat.mul xsc SC)) (Nat.mul r zxPos)
  let numN := Nat.mul (Nat.add (Nat.mul D SC) (Nat.mul w L2)) xsc
  cond (Nat.ble denP denN || Nat.ble numP numN) (w, A, C)
    (advStepNZ lp x L1 L2 al th w A C r D (Nat.div (Nat.sub numP numN) (Nat.sub denP denN)))

/-- Step given explicit `(zxPos, r)` (keeps `pickR` and `divHi` opaque in soundness proofs). -/
def advStepR (p lp x L1 L2 al th w A C zxPos r : ℕ) : ℕ × ℕ × ℕ :=
  cond (Nat.ble SC r) (w, A, C) (advStepRD lp x L1 L2 al th w A C r zxPos (divHi p r))

/-- One self-certifying weight-increase step. Returns unchanged `(w, A, C)` if skipped/rejected. -/
def advStep (p lp x L1 L2 al th w A C : ℕ) : ℕ × ℕ × ℕ :=
  let aPos := Nat.mul A SC
  let aNeg := Nat.add (Nat.mul lp SC) (Nat.mul w L1)
  let zxPos := cond (Nat.ble aPos aNeg) 0 (Nat.mul (Nat.sub SC x) (Nat.sub aPos aNeg))
  advStepR p lp x L1 L2 al th w A C zxPos (pickR p x zxPos)

private lemma ble_split {P : Prop} {a b : ℕ} {t f : Bool}
    (ht : a ≤ b → t = true → P) (hf : b < a → f = true → P)
    (h : cond (Nat.ble a b) t f = true) : P := by
  cases hb : Nat.ble a b
  · rw [hb] at h; exact hf (Nat.lt_of_not_ge fun hle => by rw [Nat.ble_eq.mpr hle] at hb; cases hb) h
  · rw [hb] at h; exact ht (Nat.ble_eq.mp hb) h

private lemma advCond_Efn {p lp x L1 L2 w delta wn An Cn r D : ℕ}
    (hx0 : 0 < x) (hx1 : x < SC) (hw0 : 0 < w)
    (hr : r < SC) (hdel : 0 < delta) (hwn_nat : wn = w + delta)
    (hlp : Real.log (1 / toR p) ≤ toR lp)
    (hL1 : Real.log (1 / (1 - toR x)) ≤ toR L1) (hL2 : Real.log (1 / toR x) ≤ toR L2)
    (hD : Dp (toR p) (toR r) ≤ toR D)
    (hok : advCond lp x L1 L2 wn An Cn r D = true) :
    ∀ q ∈ Set.Icc (toR x) 1, Efn (toR p) (toR w + toR delta) (toR r) (toR An) (toR Cn) q ≤ 0 := by
  unfold advCond at hok; dsimp only at hok
  have hwn_eq : toR wn = toR w + toR delta := by rw [hwn_nat, toR_add]
  have hwnp : 0 ≤ toR wn := toR_nonneg wn
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx0
  have h1xr : (0 : ℝ) < ((SC - x : ℕ) : ℝ) := by exact_mod_cast (show 0 < SC - x by omega)
  have hSCn0 : (SC : ℝ) ≠ 0 := SC_ne
  set zxn : ℤ := ((SC - x : ℕ) : ℤ) * ((An : ℤ) * SC - (lp : ℤ) * SC - (wn : ℤ) * L1)
  have hzxn_r : (zxn : ℝ) = ((SC - x : ℕ) : ℝ) * ((An : ℝ) * SC - (lp : ℝ) * SC - (wn : ℝ) * L1) := by
    dsimp [zxn]; push_cast; ring
  have hoks : ((D : ℝ) * SC + (wn : ℝ) * L2) * (x : ℝ) * SC - (r : ℝ) * (zxn : ℝ) ≤ (Cn : ℝ) * (x : ℝ) * SC * SC ∧
      (r : ℝ) * (zxn : ℝ) ≤ (wn : ℝ) * ((SC - x : ℕ) : ℝ) * ((SC - r : ℕ) : ℝ) * (x : ℝ) := by
    refine ble_split ?_ ?_ hok
    · intro hle_raw hok_t
      have hle_n : lp * SC + wn * L1 ≤ An * SC := hle_raw
      unfold advCondPos at hok_t
      obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok_t
      have h1 : (D * SC + wn * L2) * (x * SC) ≤ Cn * (x * SC * SC) + r * ((SC - x) * (An * SC - (lp * SC + wn * L1))) :=
        Nat.ble_eq.mp hok1
      have h2 : r * ((SC - x) * (An * SC - (lp * SC + wn * L1))) ≤ wn * (SC - x) * (SC - r) * x :=
        Nat.ble_eq.mp hok2
      have h1r : ((D : ℝ) * SC + (wn : ℝ) * L2) * ((x : ℝ) * SC) ≤
          (Cn : ℝ) * ((x : ℝ) * SC * SC) + (r : ℝ) * (((SC - x : ℕ) : ℝ) * ((An : ℝ) * SC - ((lp : ℝ) * SC + (wn : ℝ) * L1))) := by
        have hcr : (((D * SC + wn * L2) * (x * SC) : ℕ) : ℝ) ≤ ((Cn * (x * SC * SC) + r * ((SC - x) * (An * SC - (lp * SC + wn * L1))) : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_add, Nat.cast_mul r, Nat.cast_mul (SC - x), Nat.cast_sub hle_n] at hcr
        push_cast at hcr; linarith only [hcr]
      have h2r : (r : ℝ) * (((SC - x : ℕ) : ℝ) * ((An : ℝ) * SC - ((lp : ℝ) * SC + (wn : ℝ) * L1))) ≤
          (wn : ℝ) * ((SC - x : ℕ) : ℝ) * ((SC - r : ℕ) : ℝ) * (x : ℝ) := by
        have hcr : ((r * ((SC - x) * (An * SC - (lp * SC + wn * L1))) : ℕ) : ℝ) ≤ ((wn * (SC - x) * (SC - r) * x : ℕ) : ℝ) := by exact_mod_cast h2
        rw [Nat.cast_mul r, Nat.cast_mul (SC - x), Nat.cast_sub hle_n] at hcr
        push_cast at hcr; linarith only [hcr]
      have hz_eq : ((SC - x : ℕ) : ℝ) * ((An : ℝ) * SC - ((lp : ℝ) * SC + (wn : ℝ) * L1)) = (zxn : ℝ) := by rw [hzxn_r]; ring
      rw [hz_eq] at h1r h2r
      exact ⟨by linarith only [h1r], h2r⟩
    · intro hlt_raw hok_f
      have hlt_n : An * SC < lp * SC + wn * L1 := hlt_raw
      have h1 : (D * SC + wn * L2) * (x * SC) + r * ((SC - x) * (lp * SC + wn * L1 - An * SC)) ≤ Cn * (x * SC * SC) :=
        Nat.ble_eq.mp hok_f
      have h1r : ((D : ℝ) * SC + (wn : ℝ) * L2) * ((x : ℝ) * SC) +
          (r : ℝ) * (((SC - x : ℕ) : ℝ) * ((lp : ℝ) * SC + (wn : ℝ) * L1 - (An : ℝ) * SC)) ≤
          (Cn : ℝ) * ((x : ℝ) * SC * SC) := by
        have hcr : (((D * SC + wn * L2) * (x * SC) + r * ((SC - x) * (lp * SC + wn * L1 - An * SC)) : ℕ) : ℝ) ≤ ((Cn * (x * SC * SC) : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_add, Nat.cast_mul r, Nat.cast_mul (SC - x), Nat.cast_sub hlt_n.le] at hcr
        push_cast at hcr; linarith only [hcr]
      have hz_neg : (zxn : ℝ) ≤ 0 := by
        rw [hzxn_r]
        have hdn : (An : ℝ) * SC ≤ (lp : ℝ) * SC + (wn : ℝ) * L1 := by exact_mod_cast hlt_n.le
        nlinarith only [h1xr, hdn]
      have hrz_neg : (r : ℝ) * (zxn : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hz_neg
      have hrhs_nn : (0 : ℝ) ≤ (wn : ℝ) * ((SC - x : ℕ) : ℝ) * ((SC - r : ℕ) : ℝ) * (x : ℝ) := by positivity
      have heq1 : ((D : ℝ) * SC + (wn : ℝ) * L2) * ((x : ℝ) * SC) +
          (r : ℝ) * (((SC - x : ℕ) : ℝ) * ((lp : ℝ) * SC + (wn : ℝ) * L1 - (An : ℝ) * SC)) =
          ((D : ℝ) * SC + (wn : ℝ) * L2) * (x : ℝ) * SC - (r : ℝ) * (zxn : ℝ) := by rw [hzxn_r]; ring
      exact ⟨by linarith only [h1r, heq1], hrz_neg.trans hrhs_nn⟩
  obtain ⟨ok1r, ok2r⟩ := hoks
  clear hok
  clear_value zxn
  intro q ⟨hqx, hq1⟩
  let z' : ℝ := (zxn : ℝ) / ((x : ℝ) * (SC : ℝ) * SC)
  have hA_eq : toR lp + toR wn * toR L1 + toR x / (1 - toR x) * z' = toR An := by
    dsimp [z']; rw [hzxn_r, one_sub_toR hx1.le]; unfold toR; field_simp; ring
  have hA_le : Real.log (1 / toR p) + (toR w + toR delta) * Real.log (1 / (1 - toR x)) + toR x / (1 - toR x) * z' ≤ toR An := by
    rw [← hwn_eq]; have hwm := mul_le_mul_of_nonneg_left hL1 hwnp; linarith only [hA_eq, hlp, hwm]
  have hden : (0 : ℝ) < (x : ℝ) * (SC : ℝ) * SC * SC := mul_pos (mul_pos (mul_pos hxr SC_pos) SC_pos) SC_pos
  have hC_sub : toR D + toR wn * toR L2 - toR r * z' ≤ toR Cn := by
    dsimp [z']; unfold toR
    have hl : ((D : ℝ) / SC + (wn : ℝ) / SC * ((L2 : ℝ) / SC) - (r : ℝ) / SC * ((zxn : ℝ) / ((x : ℝ) * SC * SC))) * ((x : ℝ) * SC * SC * SC) =
        ((D : ℝ) * SC + (wn : ℝ) * L2) * (x : ℝ) * SC - (r : ℝ) * (zxn : ℝ) := by field_simp
    have hrr : (Cn : ℝ) / SC * ((x : ℝ) * SC * SC * SC) = (Cn : ℝ) * (x : ℝ) * SC * SC := by field_simp
    exact le_of_mul_le_mul_right (by linarith only [ok1r, hl, hrr]) hden
  have hC_le : Dp (toR p) (toR r) + (toR w + toR delta) * Real.log (1 / toR x) - toR r * z' ≤ toR Cn := by
    rw [← hwn_eq]; have hwm := mul_le_mul_of_nonneg_left hL2 hwnp; linarith only [hC_sub, hD, hwm]
  have hrz_le : toR r * z' ≤ (toR w + toR delta) * (1 - toR x) * (1 - toR r) := by
    rw [← hwn_eq, one_sub_toR hx1.le, one_sub_toR hr.le]; dsimp [z']; unfold toR
    have hl : (r : ℝ) / SC * ((zxn : ℝ) / ((x : ℝ) * SC * SC)) * ((x : ℝ) * SC * SC * SC) = (r : ℝ) * (zxn : ℝ) := by field_simp
    have hrr : (wn : ℝ) / SC * (((SC - x : ℕ) : ℝ) / SC) * (((SC - r : ℕ) : ℝ) / SC) * ((x : ℝ) * SC * SC * SC) =
        (wn : ℝ) * ((SC - x : ℕ) : ℝ) * ((SC - r : ℕ) : ℝ) * (x : ℝ) := by field_simp
    exact le_of_mul_le_mul_right (by linarith only [ok2r, hl, hrr]) hden
  exact Efn_nonpos_Icc (toR_pos hx0) (toR_lt_one hx1) (toR_nonneg r) (by linarith only [toR_pos hw0, toR_pos hdel])
    hA_le hC_le hqx hq1 hrz_le

private lemma pair_bool_sound {α : Type*} {P : α → Prop} {c : Bool}
    {a b : α} (ha : c = true → P a) (hb : P b) :
    P (cond c a b) := by
  cases c
  · exact hb
  · exact ha rfl

private lemma pair_ble_lt {α : Type*} {P : α → Prop} {u v : ℕ}
    {a b : α} (ha : u < v → P a) (hb : P b) :
    P (cond (Nat.ble v u) b a) := by
  cases h : Nat.ble v u
  · exact ha (Nat.lt_of_not_ge fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
  · exact hb

/-- Pair-bound invariant bundled without projecting `st` until unpacked. -/
def PairInv (p b : ℕ) (w0 γ : ℝ) (w : ℕ) (st : ℕ × ℕ × ℕ) : Prop :=
  w ≤ st.1 ∧ IsPairBound (toR p) (toR st.1) (toR st.2.1) (toR b) (toR st.2.2) ((1 + toR st.1 - w0) * γ)

private lemma advStepCond_sound {p lp x L1 L2 al th w b A C r D delta wn An Cn : ℕ} {w0 γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < SC) (hx0 : 0 < x) (hx1 : x < SC) (hw0 : 0 < w)
    (hr : r < SC) (hdel : 0 < delta) (hγ : 0 ≤ γ)
    (hwn : wn = w + delta)
    (hAn : toR A + toR delta * toR al ≤ toR An)
    (hCn : toR C + toR delta * toR th ≤ toR Cn)
    (hlp : Real.log (1 / toR p) ≤ toR lp)
    (hL1 : Real.log (1 / (1 - toR x)) ≤ toR L1) (hL2 : Real.log (1 / toR x) ≤ toR L2)
    (hD : Dp (toR p) (toR r) ≤ toR D)
    (hP : IsPairBound (toR p) (toR w) (toR A) (toR b) (toR C) ((1 + toR w - w0) * γ))
    (hH : IsDensityExpBound (1 - toR x) (toR al) (toR th) γ) :
    PairInv p b w0 γ w (advStepCond lp x L1 L2 w A C r D wn An Cn) := by
  refine pair_bool_sound (P := PairInv p b w0 γ w) ?_ ⟨le_rfl, hP⟩
  intro hfl
  refine ⟨by omega, ?_⟩
  have hwn_eq : toR wn = toR w + toR delta := by rw [hwn, toR_add]
  have hγ_eq : (1 + toR wn - w0) * γ = (1 + toR w - w0) * γ + toR delta * γ := by rw [hwn_eq]; ring
  have hres := ub_change (toR_pos hp0) (toR_lt_one hp1) (toR_pos hw0) (toR_pos hdel)
    (toR_pos hx0) (toR_lt_one hx1) (toR_nonneg r) (toR_lt_one hr)
    (toR_nonneg al) (toR_nonneg th) hγ hAn hCn hP hH
    (advCond_Efn hx0 hx1 hw0 hr hdel hwn hlp hL1 hL2 hD hfl)
  rw [hγ_eq, hwn_eq]; exact hres

private lemma advStepWith_sound {p lp x L1 L2 al th w b A C r D delta : ℕ} {w0 γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < SC) (hx0 : 0 < x) (hx1 : x < SC) (hw0 : 0 < w)
    (hr : r < SC) (hdel : 0 < delta) (hγ : 0 ≤ γ)
    (hlp : Real.log (1 / toR p) ≤ toR lp)
    (hL1 : Real.log (1 / (1 - toR x)) ≤ toR L1) (hL2 : Real.log (1 / toR x) ≤ toR L2)
    (hD : Dp (toR p) (toR r) ≤ toR D)
    (hP : IsPairBound (toR p) (toR w) (toR A) (toR b) (toR C) ((1 + toR w - w0) * γ))
    (hH : IsDensityExpBound (1 - toR x) (toR al) (toR th) γ) :
    PairInv p b w0 γ w (advStepWith lp x L1 L2 al th w A C r D delta) :=
  advStepCond_sound hp0 hp1 hx0 hx1 hw0 hr hdel hγ rfl
    (by change toR A + toR delta * toR al ≤ toR (A + divUp (delta * al) SC); rw [toR_add]; linarith only [toR_divUp_mul (a := delta) (b := al)])
    (by change toR C + toR delta * toR th ≤ toR (C + divUp (delta * th) SC); rw [toR_add]; linarith only [toR_divUp_mul (a := delta) (b := th)])
    hlp hL1 hL2 hD hP hH

private lemma advStepNZ_sound {p lp x L1 L2 al th w b A C r D delta : ℕ} {w0 γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < SC) (hx0 : 0 < x) (hx1 : x < SC) (hw0 : 0 < w)
    (hr : r < SC) (hγ : 0 ≤ γ)
    (hlp : Real.log (1 / toR p) ≤ toR lp)
    (hL1 : Real.log (1 / (1 - toR x)) ≤ toR L1) (hL2 : Real.log (1 / toR x) ≤ toR L2)
    (hD : Dp (toR p) (toR r) ≤ toR D)
    (hP : IsPairBound (toR p) (toR w) (toR A) (toR b) (toR C) ((1 + toR w - w0) * γ))
    (hH : IsDensityExpBound (1 - toR x) (toR al) (toR th) γ) :
    PairInv p b w0 γ w (advStepNZ lp x L1 L2 al th w A C r D delta) :=
  pair_ble_lt (P := PairInv p b w0 γ w)
    (fun hdel => advStepWith_sound hp0 hp1 hx0 hx1 hw0 hr hdel hγ hlp hL1 hL2 hD hP hH)
    ⟨le_rfl, hP⟩

private lemma advStepRD_sound {p lp x L1 L2 al th w b A C r zxPos D : ℕ} {w0 γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < SC) (hx0 : 0 < x) (hx1 : x < SC) (hw0 : 0 < w)
    (hr : r < SC) (hγ : 0 ≤ γ)
    (hlp : Real.log (1 / toR p) ≤ toR lp)
    (hL1 : Real.log (1 / (1 - toR x)) ≤ toR L1) (hL2 : Real.log (1 / toR x) ≤ toR L2)
    (hD : Dp (toR p) (toR r) ≤ toR D)
    (hP : IsPairBound (toR p) (toR w) (toR A) (toR b) (toR C) ((1 + toR w - w0) * γ))
    (hH : IsDensityExpBound (1 - toR x) (toR al) (toR th) γ) :
    PairInv p b w0 γ w (advStepRD lp x L1 L2 al th w A C r zxPos D) :=
  pair_bool_sound (P := PairInv p b w0 γ w) (fun _ => ⟨le_rfl, hP⟩)
    (advStepNZ_sound hp0 hp1 hx0 hx1 hw0 hr hγ hlp hL1 hL2 hD hP hH)

private lemma advStepR_sound {p lp x L1 L2 al th w b A C zxPos r : ℕ} {w0 γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < SC) (hx0 : 0 < x) (hx1 : x < SC) (hw0 : 0 < w)
    (hγ : 0 ≤ γ) (hlp : Real.log (1 / toR p) ≤ toR lp)
    (hL1 : Real.log (1 / (1 - toR x)) ≤ toR L1) (hL2 : Real.log (1 / toR x) ≤ toR L2)
    (hP : IsPairBound (toR p) (toR w) (toR A) (toR b) (toR C) ((1 + toR w - w0) * γ))
    (hH : IsDensityExpBound (1 - toR x) (toR al) (toR th) γ) :
    PairInv p b w0 γ w (advStepR p lp x L1 L2 al th w A C zxPos r) :=
  pair_ble_lt (P := PairInv p b w0 γ w)
    (fun hr => advStepRD_sound hp0 hp1 hx0 hx1 hw0 hr hγ hlp hL1 hL2 (divHi_sound hp0 hp1 hr) hP hH)
    ⟨le_rfl, hP⟩

lemma advStep_sound {p lp x L1 L2 al th w b A C : ℕ} {w0 γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < SC) (hx0 : 0 < x) (hx1 : x < SC) (hw0 : 0 < w)
    (hγ : 0 ≤ γ) (hlp : Real.log (1 / toR p) ≤ toR lp)
    (hL1 : Real.log (1 / (1 - toR x)) ≤ toR L1) (hL2 : Real.log (1 / toR x) ≤ toR L2)
    (hP : IsPairBound (toR p) (toR w) (toR A) (toR b) (toR C) ((1 + toR w - w0) * γ))
    (hH : IsDensityExpBound (1 - toR x) (toR al) (toR th) γ) :
    PairInv p b w0 γ w (advStep p lp x L1 L2 al th w A C) :=
  advStepR_sound hp0 hp1 hx0 hx1 hw0 hγ hlp hL1 hL2 hP hH

/-- Fold a single-step transition over a slice (abstracted to keep `advStep` opaque in proofs). -/
def runSliceAux (step : (ℕ × ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | [], st => st
  | row :: rest, st => runSliceAux step rest (step row st)

/-- Run a list of `advStep` updates sequentially (used in short slices `≤ 32` for shallow recursion). -/
def runSlice (p lp : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
  runSliceAux (fun row st => advStep p lp row.1 row.2.1 row.2.2.1 row.2.2.2.1 row.2.2.2.2 st.1 st.2.1 st.2.2)

/-- Validity predicate for a precomputed row tuple `(x, L1, L2, al, th)` given excess `γ ≥ 0`. -/
def RowValid (γ : ℝ) (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  0 < row.1 ∧ row.1 < SC ∧
  row.2.1 = (logLH SC (SC - row.1)).2 ∧ row.2.2.1 = (logLH SC row.1).2 ∧
  IsDensityExpBound (1 - toR row.1) (toR row.2.2.2.1) (toR row.2.2.2.2) γ

private lemma runSliceAux_sound {p b : ℕ} {w0 γ : ℝ}
    (step : (ℕ × ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ))
    (hs : ∀ row st, RowValid γ row → 0 < st.1 →
      IsPairBound (toR p) (toR st.1) (toR st.2.1) (toR b) (toR st.2.2) ((1 + toR st.1 - w0) * γ) →
      PairInv p b w0 γ st.1 (step row st)) :
    ∀ slice st, (∀ row ∈ slice, RowValid γ row) → 0 < st.1 →
      IsPairBound (toR p) (toR st.1) (toR st.2.1) (toR b) (toR st.2.2) ((1 + toR st.1 - w0) * γ) →
      PairInv p b w0 γ st.1 (runSliceAux step slice st)
  | [], _, _, _, hP => ⟨le_rfl, hP⟩
  | row :: rest, st, hval, hw0, hP => by
    obtain ⟨hle1, hP1⟩ := hs row st (hval row List.mem_cons_self) hw0 hP
    obtain ⟨hle2, hP2⟩ := runSliceAux_sound step hs rest (step row st)
      (fun r' hr' => hval r' (List.mem_cons_of_mem row hr')) (Nat.lt_of_lt_of_le hw0 hle1) hP1
    exact ⟨hle1.trans hle2, hP2⟩

lemma runSlice_sound {p lp b : ℕ} {w0 γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < SC) (hγ : 0 ≤ γ) (hlp : Real.log (1 / toR p) ≤ toR lp)
    (slice : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (st : ℕ × ℕ × ℕ)
    (hval : ∀ row ∈ slice, RowValid γ row) (hw0 : 0 < st.1)
    (hP : IsPairBound (toR p) (toR st.1) (toR st.2.1) (toR b) (toR st.2.2) ((1 + toR st.1 - w0) * γ)) :
    PairInv p b w0 γ st.1 (runSlice p lp slice st) :=
  runSliceAux_sound _ (fun row st' hr hw hP' =>
    advStep_sound hp0 hp1 hr.1 hr.2.1 hw hγ hlp
      (by rw [hr.2.2.1, one_sub_toR hr.2.1.le]; exact log_one_div_toR (Nat.sub_pos_of_lt hr.2.1) (Nat.sub_le SC row.1))
      (by rw [hr.2.2.2.1]; exact log_one_div_toR hr.1 hr.2.1.le)
      hP' hr.2.2.2.2) slice st hval hw0 hP

/-- Cut check: `A / (1 + w) ≤ al`, `(b + C) / (1 + w) ≤ th`, and `1 - w0 / (1 + w) ≤ mu`. -/
def cutCheck (b w0 w A C al th mu : ℕ) : Bool :=
  decide (A * SC ≤ al * (SC + w) ∧
          (b + C) * SC ≤ th * (SC + w) ∧
          w0 ≤ w ∧
          (SC + w - w0) * SC ≤ mu * (SC + w))

lemma cutCheck_sound {p b w0 w A C al th mu : ℕ} {γ : ℝ}
    (hw : 0 < w) (hγ : 0 ≤ γ)
    (hok : cutCheck b w0 w A C al th mu = true)
    (hP : IsPairBound (toR p) (toR w) (toR A) (toR b) (toR C) ((1 + toR w - toR w0) * γ)) :
    IsDensityExpBound (toR p) (toR al) (toR th) (toR mu * γ) := by
  unfold cutCheck at hok; simp only [decide_eq_true_eq] at hok
  obtain ⟨hA, hth, hw0w, hmu⟩ := hok
  have hSw : (0 : ℝ) < (SC : ℝ) + w := by positivity
  have hAr : toR A / (1 + toR w) ≤ toR al := by
    unfold toR; rw [show (A : ℝ) / SC / (1 + (w : ℝ) / SC) = (A : ℝ) / ((SC : ℝ) + w) by have := SC_ne; field_simp]
    rw [div_le_div_iff₀ hSw SC_pos]; exact_mod_cast hA
  have hthr : (toR b + toR C) / (1 + toR w) ≤ toR th := by
    unfold toR; rw [show ((b : ℝ) / SC + (C : ℝ) / SC) / (1 + (w : ℝ) / SC) = ((b + C : ℕ) : ℝ) / ((SC : ℝ) + w) by have := SC_ne; push_cast; field_simp]
    rw [div_le_div_iff₀ hSw SC_pos]; exact_mod_cast hth
  have hmur : (1 + toR w - toR w0) / (1 + toR w) ≤ toR mu := by
    unfold toR
    have : (1 + (w : ℝ) / SC - (w0 : ℝ) / SC) / (1 + (w : ℝ) / SC) = ((SC + w - w0 : ℕ) : ℝ) / ((SC : ℝ) + w) := by
      rw [Nat.cast_sub (by omega : w0 ≤ SC + w)]; push_cast; have := SC_ne; field_simp
    rw [this, div_le_div_iff₀ hSw SC_pos]; exact_mod_cast hmu
  refine (ub_density (toR_pos hw) hP).mono hAr hthr ?_
  rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hmur hγ

/-- Balanced binary-tree boolean range checker (`2^d` indices starting at `i * 2^d`, depth `d`). -/
def allRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => allRange f d (2 * i) && allRange f d (2 * i + 1)

lemma allRange_sound (f : ℕ → Bool) :
    ∀ d i, allRange f d i = true → ∀ k < 2 ^ d, f (i * 2 ^ d + k) = true
  | 0, i, h, k, hk => by
    have hk0 : k = 0 := by rw [pow_zero] at hk; omega
    subst hk0; simpa [allRange] using h
  | d + 1, i, h, k, hk => by
    simp only [allRange, Bool.and_eq_true] at h
    rw [pow_succ] at hk
    by_cases hlt : k < 2 ^ d
    · have := allRange_sound f d (2 * i) h.1 k hlt
      rwa [show i * 2 ^ (d + 1) + k = 2 * i * 2 ^ d + k by rw [pow_succ]; ring]
    · have := allRange_sound f d (2 * i + 1) h.2 (k - 2 ^ d) (by omega)
      rwa [show i * 2 ^ (d + 1) + k = (2 * i + 1) * 2 ^ d + (k - 2 ^ d) by
        have h1 : i * 2 ^ (d + 1) = 2 * i * 2 ^ d := by rw [pow_succ]; ring
        have h2 : (2 * i + 1) * 2 ^ d = 2 * i * 2 ^ d + 2 ^ d := by ring
        omega]

end C17a
