module

public import C17a.Chain

@[expose] public section

namespace C17a

/-- Fixed-point scale `2^50`. -/
def SC : ℕ := 1125899906842624

lemma SC_pos : (0 : ℝ) < (SC : ℝ) := by unfold SC; norm_num
lemma SC_ne : (SC : ℝ) ≠ 0 := SC_pos.ne'

/-- Ceiling integer division `⌈a / b⌉` for `b > 0`. -/
def divUp (a b : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add a b) 1) b

lemma div_le_divUp {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (divUp a b : ℝ) := by
  have hbp : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbp]
  have h : a ≤ (a + b - 1) / b * b := by
    have hm := Nat.div_add_mod (a + b - 1) b
    have hr := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hm; omega
  exact_mod_cast h

lemma nat_div_le_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  Nat.cast_div_le

/-- `atanh` finite-series bounds for `u ∈ [0, 1/2]`:
    `∑_{k < n} 2 u^(2k+1)/(2k+1) ≤ log((1+u)/(1-u)) ≤ ∑_{k < n} 2 u^(2k+1)/(2k+1) + 4 u^(2n+1)/(2n+1)`. -/
lemma log_atanh_bounds (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (∑ k ∈ Finset.range n, 2 * u ^ (2 * k + 1) / (2 * k + 1 : ℕ)) ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      (∑ k ∈ Finset.range n, 2 * u ^ (2 * k + 1) / (2 * k + 1 : ℕ)) + 4 * u ^ (2 * n + 1) / (2 * n + 1 : ℕ) := by
  have hderiv_log : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    refine ((ha.div hb h1m.ne').log (div_pos h1p h1m).ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    change (1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2 / ((1 + t) / (1 - t)) = 2 / (1 - t ^ 2)
    have : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp; ring
  have hderiv_sum : ∀ (m : ℕ) (t : ℝ),
      HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range m, 2 * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
        (∑ k ∈ Finset.range m, 2 * t ^ (2 * k)) t := by
    intro m t
    refine HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range m) => ?_
    have hp := ((hasDerivAt_pow (2 * k + 1) t).const_mul (2 : ℝ)).div_const ((2 * k + 1 : ℕ) : ℝ)
    refine hp.congr_deriv ?_
    have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; field_simp
  have hgeom : ∀ t : ℝ, (1 - t ^ 2) * ∑ k ∈ Finset.range n, t ^ (2 * k) = 1 - t ^ (2 * n) := by
    intro t
    have : ∑ k ∈ Finset.range n, t ^ (2 * k) = ∑ k ∈ Finset.range n, (t ^ 2) ^ k :=
      Finset.sum_congr rfl fun k _ => by rw [← pow_mul]
    rw [this, show 1 - t ^ (2 * n) = 1 - (t ^ 2) ^ n by rw [← pow_mul]]
    have h := mul_geom_sum (t ^ 2) n
    linarith [show (t ^ 2 - 1) = -(1 - t ^ 2) by ring]
  constructor
  · let g : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - ∑ k ∈ Finset.range n, 2 * x ^ (2 * k + 1) / (2 * k + 1 : ℕ)
    have hd : ∀ t ∈ Set.Icc 0 u, HasDerivAt g (2 / (1 - t ^ 2) - ∑ k ∈ Finset.range n, 2 * t ^ (2 * k)) t :=
      fun t ht => (hderiv_log t ht).sub (hderiv_sum n t)
    have hm : MonotoneOn g (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv, sub_nonneg]
        have h1m : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        rw [le_div_iff₀' h1m, ← Finset.mul_sum, mul_left_comm, hgeom t]
        linarith [pow_nonneg ht.1.le (2 * n)]
    have h0u := hm ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hsum0 : ∑ k ∈ Finset.range n, 2 * (0 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    dsimp only [g] at h0u; rw [add_zero, sub_zero, div_one, Real.log_one, hsum0] at h0u; linarith
  · let g : ℝ → ℝ := fun x =>
      (∑ k ∈ Finset.range n, 2 * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) + 4 * x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) -
      Real.log ((1 + x) / (1 - x))
    have hdtail : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 4 * x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ)) (4 * t ^ (2 * n)) t := by
      intro t
      have hp := ((hasDerivAt_pow (2 * n + 1) t).const_mul (4 : ℝ)).div_const ((2 * n + 1 : ℕ) : ℝ)
      refine hp.congr_deriv ?_
      have hne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]; field_simp
    have hd : ∀ t ∈ Set.Icc 0 u, HasDerivAt g
        ((∑ k ∈ Finset.range n, 2 * t ^ (2 * k)) + 4 * t ^ (2 * n) - 2 / (1 - t ^ 2)) t :=
      fun t ht => ((hderiv_sum n t).add (hdtail t)).sub (hderiv_log t ht)
    have hm : MonotoneOn g (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv, sub_nonneg]
        have h1m : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        rw [div_le_iff₀' h1m, mul_add, ← Finset.mul_sum, mul_left_comm (1 - t ^ 2) 2, hgeom t]
        have ht2 : 1 - 2 * t ^ 2 ≥ 0 := by nlinarith [ht.1, ht.2]
        nlinarith [pow_nonneg ht.1.le (2 * n)]
    have h0u := hm ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hsum0 : ∑ k ∈ Finset.range n, 2 * (0 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    dsimp only [g] at h0u; rw [add_zero, sub_zero, div_one, Real.log_one, hsum0, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div] at h0u; linarith

/-- Exact integer checker for `lo / SC ≤ log((q + 1) / (q - 1)) ≤ hi / SC` (for `q ≥ 3`). -/
def oddLcm : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (oddLcm k) (2 * k + 1)

def atanhNum (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, n, L => atanhNum q k n L + 2 * (L / (2 * k + 1)) * q ^ (2 * (n - k))

def chkLogConst (q n lo hi : ℕ) : Bool :=
  let L := oddLcm (n + 1)
  let D := L * q ^ (2 * n + 1)
  let S_num := atanhNum q n n L
  let T_num := 4 * (L / (2 * n + 1))
  decide (lo * D ≤ S_num * SC ∧ (S_num + T_num) * SC ≤ hi * D)

lemma oddLcm_dvd (n k : ℕ) (hk : k < n) : (2 * k + 1) ∣ oddLcm n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · exact (ih h).trans (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_lcm_right _ _

lemma oddLcm_pos (n : ℕ) : 0 < oddLcm n := by
  induction n with
  | zero => decide
  | succ m ih => exact Nat.lcm_pos ih (by omega)

lemma atanhNum_eq (q n L : ℕ) (hq : 0 < q) (hL : 0 < L)
    (hdvd : ∀ k < n, (2 * k + 1) ∣ L) :
    ∀ m ≤ n, ((atanhNum q m n L : ℕ) : ℝ) / ((L : ℝ) * (q : ℝ) ^ (2 * n + 1)) =
      ∑ k ∈ Finset.range m, 2 * (1 / (q : ℝ)) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  | 0, _ => by simp [atanhNum]
  | k + 1, hk => by
    rw [Finset.sum_range_succ, ← atanhNum_eq q n L hq hL hdvd k (by omega)]
    rw [show atanhNum q (k + 1) n L = atanhNum q k n L + 2 * (L / (2 * k + 1)) * q ^ (2 * (n - k)) from rfl]
    rw [Nat.cast_add, add_div]; congr 1
    have hdiv : ((L / (2 * k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) = (L : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd k hk)
    have hqp : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hLp : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have hkp : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hqpow : (q : ℝ) ^ (2 * n + 1) = (q : ℝ) ^ (2 * k + 1) * (q : ℝ) ^ (2 * (n - k)) := by
      rw [← pow_add]; congr 1; omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, one_div (q : ℝ), inv_pow, hqpow,
        div_eq_div_iff (by positivity) hkp]
    calc 2 * ((L / (2 * k + 1) : ℕ) : ℝ) * (q : ℝ) ^ (2 * (n - k)) * ((2 * k + 1 : ℕ) : ℝ)
        = 2 * (L : ℝ) * (q : ℝ) ^ (2 * (n - k)) := by rw [mul_right_comm _ ((q : ℝ) ^ _), mul_assoc 2, hdiv]
      _ = 2 * ((q : ℝ) ^ (2 * k + 1))⁻¹ * ((L : ℝ) * ((q : ℝ) ^ (2 * k + 1) * (q : ℝ) ^ (2 * (n - k)))) := by
          field_simp

lemma chkLogConst_sound {q n lo hi : ℕ} (hq : 3 ≤ q) (hok : chkLogConst q n lo hi = true) :
    (lo : ℝ) / (SC : ℝ) ≤ Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ∧
    Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ≤ (hi : ℝ) / (SC : ℝ) := by
  unfold chkLogConst at hok
  simp only [decide_eq_true_eq] at hok
  set L := oddLcm (n + 1)
  have hLp : 0 < L := oddLcm_pos (n + 1)
  have hqp : 0 < q := by omega
  have hDp : 0 < L * q ^ (2 * n + 1) := Nat.mul_pos hLp (pow_pos hqp _)
  have hDr : (0 : ℝ) < (L : ℝ) * (q : ℝ) ^ (2 * n + 1) := by exact_mod_cast hDp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqp
  have hu0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have hu1 : (1 / (q : ℝ)) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos (by exact_mod_cast (show 2 ≤ q by omega))
  have hb := log_atanh_bounds n hu0 hu1
  have harg : (1 + 1 / (q : ℝ)) / (1 - 1 / (q : ℝ)) = ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have : (q : ℝ) - 1 ≠ 0 := by linarith only [hq3]
    field_simp
  rw [harg] at hb
  have hseq := atanhNum_eq q n L hqp hLp (fun k hk => oddLcm_dvd (n + 1) k (by omega)) n le_rfl
  have hteq : ((4 * (L / (2 * n + 1)) : ℕ) : ℝ) / ((L : ℝ) * (q : ℝ) ^ (2 * n + 1)) =
      4 * (1 / (q : ℝ)) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by
    have hdiv : ((L / (2 * n + 1) : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) = (L : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (oddLcm_dvd (n + 1) n (by omega))
    have hkp : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_ofNat, one_div (q : ℝ), inv_pow, div_eq_div_iff (by positivity) hkp]
    calc 4 * ((L / (2 * n + 1) : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ)
        = 4 * (L : ℝ) := by rw [mul_assoc, hdiv]
      _ = 4 * ((q : ℝ) ^ (2 * n + 1))⁻¹ * ((L : ℝ) * (q : ℝ) ^ (2 * n + 1)) := by field_simp
  constructor
  · have h1 : (lo : ℝ) * ((L : ℝ) * (q : ℝ) ^ (2 * n + 1)) ≤ (atanhNum q n n L : ℝ) * (SC : ℝ) := by exact_mod_cast hok.1
    have h2 : (lo : ℝ) / (SC : ℝ) ≤ (atanhNum q n n L : ℝ) / ((L : ℝ) * (q : ℝ) ^ (2 * n + 1)) :=
      (div_le_div_iff₀ SC_pos hDr).mpr h1
    linarith [hseq ▸ h2, hb.1]
  · have h1 : ((atanhNum q n n L : ℝ) + (4 * (L / (2 * n + 1)) : ℕ)) * (SC : ℝ) ≤
        (hi : ℝ) * ((L : ℝ) * (q : ℝ) ^ (2 * n + 1)) := by exact_mod_cast hok.2
    have h2 : (atanhNum q n n L : ℝ) / ((L : ℝ) * (q : ℝ) ^ (2 * n + 1)) +
        ((4 * (L / (2 * n + 1)) : ℕ) : ℝ) / ((L : ℝ) * (q : ℝ) ^ (2 * n + 1)) ≤ (hi : ℝ) / (SC : ℝ) := by
      rw [← add_div]; exact (div_le_div_iff₀ hDr SC_pos).mpr h1
    linarith [hseq ▸ hteq ▸ h2, hb.2]

-- 9 certified log constants at scale 2^50: ln(2) and ln(1 + 2^-j) for j = 1..8.
def C_LN2 : ℕ := 780414346020669
def C_L1  : ℕ := 456513127446916
def C_L2  : ℕ := 251237303637201
def C_L3  : ℕ := 132611908873163
def C_L4  : ℕ := 68257256055493
def C_L5  : ℕ := 34645807626291
def C_L6  : ℕ := 17456162176513
def C_L7  : ℕ := 8761911198745
def C_L8  : ℕ := 4389478880801

lemma cert_log_consts :
    chkLogConst 3   19 C_LN2 (C_LN2 + 1) = true ∧
    chkLogConst 5   14 C_L1  (C_L1  + 1) = true ∧
    chkLogConst 9   10 C_L2  (C_L2  + 1) = true ∧
    chkLogConst 17   8 C_L3  (C_L3  + 1) = true ∧
    chkLogConst 33   6 C_L4  (C_L4  + 1) = true ∧
    chkLogConst 65   6 C_L5  (C_L5  + 1) = true ∧
    chkLogConst 129  4 C_L6  (C_L6  + 1) = true ∧
    chkLogConst 257  4 C_L7  (C_L7  + 1) = true ∧
    chkLogConst 513  4 C_L8  (C_L8  + 1) = true := by decide +kernel

/-- Reduce `a / b` by factors of `2` (up to `f` steps). -/
def red2 : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, a, b, k => (a, b, k)
  | f + 1, a, b, k =>
    match Nat.ble (Nat.mul 2 b) a with
    | true => red2 f a (Nat.mul 2 b) (Nat.add k 1)
    | false => (a, b, k)

lemma red2_spec (f a b k : ℕ) (hb : 0 < b) (hba : b ≤ a) :
    let r := red2 f a b k
    0 < r.2.1 ∧ r.2.1 ≤ r.1 ∧
    Real.log ((a : ℝ) / (b : ℝ)) + (k : ℝ) * Real.log 2 =
      Real.log ((r.1 : ℝ) / (r.2.1 : ℝ)) + (r.2.2 : ℝ) * Real.log 2 := by
  induction f generalizing b k with
  | zero => exact ⟨hb, hba, rfl⟩
  | succ f ih =>
    dsimp only [red2]
    cases hble : Nat.ble (Nat.mul 2 b) a
    · exact ⟨hb, hba, rfl⟩
    · dsimp only
      have h : 2 * b ≤ a := Nat.ble_eq.mp hble
      have := ih (2 * b) (k + 1) (by omega) h
      refine ⟨this.1, this.2.1, ?_⟩
      change Real.log ((a : ℝ) / b) + (k : ℝ) * Real.log 2 =
        Real.log (((red2 f a (2 * b) (k + 1)).1 : ℝ) / ((red2 f a (2 * b) (k + 1)).2.1 : ℝ)) +
          ((red2 f a (2 * b) (k + 1)).2.2 : ℝ) * Real.log 2
      rw [← this.2.2]
      have hap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have hbp : (0 : ℝ) < b := by exact_mod_cast hb
      push_cast
      rw [Real.log_div hap.ne' hbp.ne', Real.log_div hap.ne' (by positivity : (2 : ℝ) * b ≠ 0),
          Real.log_mul two_ne_zero hbp.ne']
      ring

/-- One CORDIC multiplicative reduction step by `(m + 1) / m`. -/
def cstep (m a b : ℕ) : ℕ × ℕ × Bool :=
  if (m + 1) * b ≤ m * a then (m * a, (m + 1) * b, true) else (a, b, false)

lemma cstep_spec {m a b lo hi : ℕ} (hm : 0 < m) (hb : 0 < b) (hba : b ≤ a)
    (hlo : (lo : ℝ) / SC ≤ Real.log (((m + 1 : ℕ) : ℝ) / m))
    (hhi : Real.log (((m + 1 : ℕ) : ℝ) / m) ≤ (hi : ℝ) / SC) :
    let r := cstep m a b
    0 < r.2.1 ∧ r.2.1 ≤ r.1 ∧
    (r.2.2 = true → (lo : ℝ) / SC ≤ Real.log ((a : ℝ) / b) - Real.log ((r.1 : ℝ) / r.2.1) ∧
      Real.log ((a : ℝ) / b) - Real.log ((r.1 : ℝ) / r.2.1) ≤ (hi : ℝ) / SC) ∧
    (r.2.2 = false → r.1 = a ∧ r.2.1 = b) := by
  dsimp only [cstep]
  split_ifs with h
  · refine ⟨Nat.mul_pos (by omega) hb, h, fun _ => ?_, fun hc => by cases hc⟩
    have hap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hbp : (0 : ℝ) < b := by exact_mod_cast hb
    have hmp : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1p : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiff : Real.log ((a : ℝ) / b) - Real.log (((m * a : ℕ) : ℝ) / ((m + 1) * b : ℕ)) =
        Real.log (((m + 1 : ℕ) : ℝ) / m) := by
      push_cast
      rw [Real.log_div hap.ne' hbp.ne', Real.log_div (by positivity) (by positivity),
          Real.log_mul hmp.ne' hap.ne', Real.log_mul (by positivity) hbp.ne',
          Real.log_div (by positivity) hmp.ne']
      ring
    rw [hdiff]; exact ⟨hlo, hhi⟩
  · exact ⟨hb, hba, fun hc => hc.elim, fun _ => ⟨rfl, rfl⟩⟩

/-- One CORDIC reduction step accumulating `(a, b, lo, hi)` via direct `Nat` primitives. -/
def cstepSt (m c : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let a := st.1; let b := st.2.1; let lo := st.2.2.1; let hi := st.2.2.2
  let mb := Nat.mul (Nat.add m 1) b
  let ma := Nat.mul m a
  match Nat.ble mb ma with
  | true => (ma, mb, Nat.add lo c, Nat.add (Nat.add hi c) 1)
  | false => (a, b, lo, hi)

/-- Three-term `atanh` tail evaluator for `logLH` via direct `Nat` primitives. -/
def logLH_tail (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let a := st.1; let b := st.2.1; let lo := st.2.2.1; let hi := st.2.2.2
  match Nat.ble a (Nat.mul 2 b) with
  | true =>
    let num := Nat.sub a b; let den := Nat.add a b
    let nsc := Nat.mul num SC
    let u1l := Nat.div nsc den
    let u2l := Nat.div (Nat.mul u1l u1l) SC
    let u3l := Nat.div (Nat.mul u2l u1l) SC
    let u5l := Nat.div (Nat.mul u3l u2l) SC
    let u1h := divUp nsc den
    let u2h := divUp (Nat.mul u1h u1h) SC
    let u3h := divUp (Nat.mul u2h u1h) SC
    let u5h := divUp (Nat.mul u3h u2h) SC
    let u7h := divUp (Nat.mul u5h u2h) SC
    (Nat.add (Nat.add (Nat.add lo (Nat.mul 2 u1l)) (Nat.div (Nat.mul 2 u3l) 3)) (Nat.div (Nat.mul 2 u5l) 5),
     Nat.add (Nat.add (Nat.add (Nat.add hi (Nat.mul 2 u1h)) (divUp (Nat.mul 2 u3h) 3)) (divUp (Nat.mul 2 u5h) 5)) (divUp (Nat.mul 4 u7h) 7))
  | false =>
    (lo, Nat.add hi (divUp (Nat.mul (Nat.sub a b) SC) b))

/-- Eight-stage CORDIC reduction by `1 + 2^-j` (`j = 1..8`). -/
def cordic8 (s0 : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  cstepSt 256 C_L8 (cstepSt 128 C_L7 (cstepSt 64 C_L6 (cstepSt 32 C_L5
    (cstepSt 16 C_L4 (cstepSt 8 C_L3 (cstepSt 4 C_L2 (cstepSt 2 C_L1 s0)))))))

/-- Combined `logLo` and `logHi` for `a / b ≥ 1` (`b > 0`), returned at scale `SC = 2^50`. -/
def logLH (a b : ℕ) : ℕ × ℕ :=
  let r0 := red2 16 a b 0
  logLH_tail (cordic8 (r0.1, r0.2.1, Nat.mul r0.2.2 C_LN2, Nat.mul r0.2.2 (Nat.add C_LN2 1)))

def logHi (a b : ℕ) : ℕ := (logLH a b).2
def logLo (a b : ℕ) : ℕ := (logLH a b).1

lemma atanh_tail_sound {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (ha2 : a ≤ 2 * b) :
    let num := a - b
    let den := a + b
    let u1l := num * SC / den
    let u2l := u1l * u1l / SC
    let u3l := u2l * u1l / SC
    let u5l := u3l * u2l / SC
    let u1h := divUp (num * SC) den
    let u2h := divUp (u1h * u1h) SC
    let u3h := divUp (u2h * u1h) SC
    let u5h := divUp (u3h * u2h) SC
    let u7h := divUp (u5h * u2h) SC
    ((2 * u1l + (2 * u3l) / 3 + (2 * u5l) / 5 : ℕ) : ℝ) / SC ≤ Real.log ((a : ℝ) / b) ∧
    Real.log ((a : ℝ) / b) ≤
      ((2 * u1h + divUp (2 * u3h) 3 + divUp (2 * u5h) 5 + divUp (4 * u7h) 7 : ℕ) : ℝ) / SC := by
  intro num den u1l u2l u3l u5l u1h u2h u3h u5h u7h
  have hSCn : 0 < SC := by unfold SC; decide
  have hdenp : 0 < den := by omega
  have hdenr : (0 : ℝ) < den := by exact_mod_cast hdenp
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have har : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  let u : ℝ := (num : ℝ) / (den : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hdenr two_pos]
    have h2 : (num : ℝ) * 2 ≤ (den : ℝ) := by exact_mod_cast (show num * 2 ≤ den by omega)
    linarith only [h2]
  have harg : (1 + u) / (1 - u) = (a : ℝ) / b := by
    have hnum : (num : ℝ) = (a : ℝ) - b := Nat.cast_sub hba
    have hden : (den : ℝ) = (a : ℝ) + b := Nat.cast_add a b
    have hdn : (den : ℝ) - (num : ℝ) ≠ 0 := by linarith only [hnum, hden, hbr]
    dsimp [u]
    rw [show 1 + (num : ℝ) / (den : ℝ) = ((den : ℝ) + num) / den by field_simp,
        show 1 - (num : ℝ) / (den : ℝ) = ((den : ℝ) - num) / den by field_simp,
        div_div_div_cancel_right₀ hdenr.ne',
        show (den : ℝ) + num = 2 * a by linarith only [hnum, hden],
        show (den : ℝ) - num = 2 * b by linarith only [hnum, hden]]
    field_simp
  have hbnd := log_atanh_bounds 3 hu0 hu1
  rw [harg] at hbnd
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hbnd
  have hu1l_le : (u1l : ℝ) / SC ≤ u := by
    rw [div_le_iff₀ SC_pos]
    have h := nat_div_le_div (num * SC) den
    push_cast at h; dsimp [u1l, u]; linarith [show (num : ℝ) * SC / den = (num : ℝ) / den * SC by ring]
  have hu2l_le : (u2l : ℝ) / SC ≤ u ^ 2 := by
    have h := nat_div_le_div (u1l * u1l) SC; push_cast at h
    calc (u2l : ℝ) / SC ≤ (u1l : ℝ) * u1l / SC / SC := div_le_div_of_nonneg_right h SC_pos.le
      _ = ((u1l : ℝ) / SC) * ((u1l : ℝ) / SC) := by ring
      _ ≤ u * u := mul_le_mul hu1l_le hu1l_le (by positivity) hu0
      _ = u ^ 2 := by ring
  have hu3l_le : (u3l : ℝ) / SC ≤ u ^ 3 := by
    have h := nat_div_le_div (u2l * u1l) SC; push_cast at h
    calc (u3l : ℝ) / SC ≤ (u2l : ℝ) * u1l / SC / SC := div_le_div_of_nonneg_right h SC_pos.le
      _ = ((u2l : ℝ) / SC) * ((u1l : ℝ) / SC) := by ring
      _ ≤ u ^ 2 * u := mul_le_mul hu2l_le hu1l_le (by positivity) (by positivity)
      _ = u ^ 3 := by ring
  have hu5l_le : (u5l : ℝ) / SC ≤ u ^ 5 := by
    have h := nat_div_le_div (u3l * u2l) SC; push_cast at h
    calc (u5l : ℝ) / SC ≤ (u3l : ℝ) * u2l / SC / SC := div_le_div_of_nonneg_right h SC_pos.le
      _ = ((u3l : ℝ) / SC) * ((u2l : ℝ) / SC) := by ring
      _ ≤ u ^ 3 * u ^ 2 := mul_le_mul hu3l_le hu2l_le (by positivity) (by positivity)
      _ = u ^ 5 := by ring
  have hu1h_ge : u ≤ (u1h : ℝ) / SC := by
    rw [le_div_iff₀ SC_pos]
    have h := div_le_divUp (a := num * SC) hdenp; push_cast at h
    dsimp [u1h, u]; linarith [show (num : ℝ) * SC / den = (num : ℝ) / den * SC by ring]
  have hu2h_ge : u ^ 2 ≤ (u2h : ℝ) / SC := by
    have h := div_le_divUp (a := u1h * u1h) hSCn; push_cast at h
    calc u ^ 2 = u * u := by ring
      _ ≤ ((u1h : ℝ) / SC) * ((u1h : ℝ) / SC) := mul_le_mul hu1h_ge hu1h_ge hu0 (by positivity)
      _ = (u1h : ℝ) * u1h / SC / SC := by ring
      _ ≤ (u2h : ℝ) / SC := div_le_div_of_nonneg_right h SC_pos.le
  have hu3h_ge : u ^ 3 ≤ (u3h : ℝ) / SC := by
    have h := div_le_divUp (a := u2h * u1h) hSCn; push_cast at h
    calc u ^ 3 = u ^ 2 * u := by ring
      _ ≤ ((u2h : ℝ) / SC) * ((u1h : ℝ) / SC) := mul_le_mul hu2h_ge hu1h_ge hu0 (by positivity)
      _ = (u2h : ℝ) * u1h / SC / SC := by ring
      _ ≤ (u3h : ℝ) / SC := div_le_div_of_nonneg_right h SC_pos.le
  have hu5h_ge : u ^ 5 ≤ (u5h : ℝ) / SC := by
    have h := div_le_divUp (a := u3h * u2h) hSCn; push_cast at h
    calc u ^ 5 = u ^ 3 * u ^ 2 := by ring
      _ ≤ ((u3h : ℝ) / SC) * ((u2h : ℝ) / SC) := mul_le_mul hu3h_ge hu2h_ge (by positivity) (by positivity)
      _ = (u3h : ℝ) * u2h / SC / SC := by ring
      _ ≤ (u5h : ℝ) / SC := div_le_div_of_nonneg_right h SC_pos.le
  have hu7h_ge : u ^ 7 ≤ (u7h : ℝ) / SC := by
    have h := div_le_divUp (a := u5h * u2h) hSCn; push_cast at h
    calc u ^ 7 = u ^ 5 * u ^ 2 := by ring
      _ ≤ ((u5h : ℝ) / SC) * ((u2h : ℝ) / SC) := mul_le_mul hu5h_ge hu2h_ge (by positivity) (by positivity)
      _ = (u5h : ℝ) * u2h / SC / SC := by ring
      _ ≤ (u7h : ℝ) / SC := div_le_div_of_nonneg_right h SC_pos.le
  constructor
  · have h3 := div_le_div_of_nonneg_right (nat_div_le_div (2 * u3l) 3) SC_pos.le
    have h5 := div_le_div_of_nonneg_right (nat_div_le_div (2 * u5l) 5) SC_pos.le
    push_cast at h3 h5 ⊢
    norm_num at hbnd
    linarith [show (2 * (u1l : ℝ) + ((2 * u3l) / 3 : ℕ) + ((2 * u5l) / 5 : ℕ)) / SC =
      2 * ((u1l : ℝ) / SC) + ((2 * u3l) / 3 : ℕ) / SC + ((2 * u5l) / 5 : ℕ) / SC by ring,
      show 2 * (u3l : ℝ) / 3 / SC = 2 * ((u3l : ℝ) / SC) / 3 by ring,
      show 2 * (u5l : ℝ) / 5 / SC = 2 * ((u5l : ℝ) / SC) / 5 by ring]
  · have h3 := div_le_div_of_nonneg_right (div_le_divUp (a := 2 * u3h) (by decide : 0 < 3)) SC_pos.le
    have h5 := div_le_div_of_nonneg_right (div_le_divUp (a := 2 * u5h) (by decide : 0 < 5)) SC_pos.le
    have h7 := div_le_div_of_nonneg_right (div_le_divUp (a := 4 * u7h) (by decide : 0 < 7)) SC_pos.le
    push_cast at h3 h5 h7 ⊢
    norm_num at hbnd
    linarith [show (2 * (u1h : ℝ) + (divUp (2 * u3h) 3 : ℕ) + (divUp (2 * u5h) 5 : ℕ) + (divUp (4 * u7h) 7 : ℕ)) / SC =
      2 * ((u1h : ℝ) / SC) + (divUp (2 * u3h) 3 : ℕ) / SC + (divUp (2 * u5h) 5 : ℕ) / SC + (divUp (4 * u7h) 7 : ℕ) / SC by ring,
      show 2 * (u3h : ℝ) / 3 / SC = 2 * ((u3h : ℝ) / SC) / 3 by ring,
      show 2 * (u5h : ℝ) / 5 / SC = 2 * ((u5h : ℝ) / SC) / 5 by ring,
      show 4 * (u7h : ℝ) / 7 / SC = 4 * ((u7h : ℝ) / SC) / 7 by ring]

/-- Helper propagating `lo/SC ≤ log(a0/b0) - log(a/b) ≤ hi/SC` across one `cstep`. -/
lemma cstep_inv {m a b lo hi c : ℕ} {target : ℝ} (hm : 0 < m) (hb : 0 < b) (hba : b ≤ a)
    (hlo : (lo : ℝ) / SC + Real.log ((a : ℝ) / b) ≤ target)
    (hhi : target ≤ (hi : ℝ) / SC + Real.log ((a : ℝ) / b))
    (hclo : (c : ℝ) / SC ≤ Real.log (((m + 1 : ℕ) : ℝ) / m))
    (hchi : Real.log (((m + 1 : ℕ) : ℝ) / m) ≤ ((c + 1 : ℕ) : ℝ) / SC) :
    let s := cstep m a b
    let lo' := if s.2.2 then lo + c else lo
    let hi' := if s.2.2 then hi + c + 1 else hi
    0 < s.2.1 ∧ s.2.1 ≤ s.1 ∧
    (lo' : ℝ) / SC + Real.log ((s.1 : ℝ) / s.2.1) ≤ target ∧
    target ≤ (hi' : ℝ) / SC + Real.log ((s.1 : ℝ) / s.2.1) := by
  have hs := cstep_spec hm hb hba hclo hchi
  dsimp only
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · cases hflag : (cstep m a b).2.2
    · obtain ⟨h1, h2⟩ := hs.2.2.2 hflag; simp only [Bool.false_eq_true, ↓reduceIte, h1, h2]; exact hlo
    · obtain ⟨h1, _⟩ := hs.2.2.1 hflag; simp only [↓reduceIte]; push_cast; rw [add_div]; linarith
  · cases hflag : (cstep m a b).2.2
    · obtain ⟨h1, h2⟩ := hs.2.2.2 hflag; simp only [Bool.false_eq_true, ↓reduceIte, h1, h2]; exact hhi
    · obtain ⟨_, h2⟩ := hs.2.2.1 hflag; simp only [↓reduceIte]; push_cast at h2 ⊢
      linarith [show ((hi : ℝ) + c + 1) / SC = (hi : ℝ) / SC + ((c : ℝ) + 1) / SC by ring]

private lemma logLH_tail_close {st : ℕ × ℕ × ℕ × ℕ} {tgt : ℝ}
    (hb : 0 < st.2.1) (hba : st.2.1 ≤ st.1)
    (hlo : (st.2.2.1 : ℝ) / SC + Real.log ((st.1 : ℝ) / st.2.1) ≤ tgt)
    (hhi : tgt ≤ (st.2.2.2 : ℝ) / SC + Real.log ((st.1 : ℝ) / st.2.1)) :
    ((logLH_tail st).1 : ℝ) / SC ≤ tgt ∧ tgt ≤ ((logLH_tail st).2 : ℝ) / SC := by
  rcases st with ⟨a, b, lo, hi⟩
  dsimp only at hb hba hlo hhi
  unfold logLH_tail; dsimp only
  cases hble : Nat.ble a (Nat.mul 2 b)
  · dsimp only
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    have har : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    constructor
    · have hl0 : 0 ≤ Real.log ((a : ℝ) / b) := Real.log_nonneg ((one_le_div hbr).mpr (by exact_mod_cast hba))
      linarith only [hlo, hl0]
    · change tgt ≤ ((hi + divUp ((a - b) * SC) b : ℕ) : ℝ) / SC
      have hl1' := Real.log_le_sub_one_of_pos (div_pos har hbr)
      have hd := div_le_divUp (a := (a - b) * SC) hb
      push_cast at hd ⊢; rw [Nat.cast_sub hba] at hd
      have hdiv : (a : ℝ) / b - 1 ≤ (divUp ((a - b) * SC) b : ℝ) / SC := by
        rw [le_div_iff₀ SC_pos]; linarith only [hd, show ((a : ℝ) - b) * SC / b = ((a : ℝ) / b - 1) * SC by field_simp]
      rw [add_div]; linarith only [hhi, hl1', hdiv]
  · dsimp only
    have hle : a ≤ 2 * b := Nat.ble_eq.mp hble
    have ht := atanh_tail_sound hb hba hle
    dsimp only at ht ⊢
    constructor
    · change ((lo + 2 * ((a - b) * SC / (a + b)) +
          2 * ((a - b) * SC / (a + b) * ((a - b) * SC / (a + b)) / SC * ((a - b) * SC / (a + b)) / SC) / 3 +
          2 * ((a - b) * SC / (a + b) * ((a - b) * SC / (a + b)) / SC * ((a - b) * SC / (a + b)) / SC *
            ((a - b) * SC / (a + b) * ((a - b) * SC / (a + b)) / SC) / SC) / 5 : ℕ) : ℝ) / SC ≤ tgt
      push_cast at ht ⊢
      rw [show ∀ x y z w : ℝ, (x + y + z + w) / SC = x / SC + (y + z + w) / SC by intros; ring]
      linarith only [hlo, ht.1]
    · change tgt ≤ ((hi + 2 * divUp ((a - b) * SC) (a + b) +
          divUp (2 * divUp (divUp (divUp ((a - b) * SC) (a + b) * divUp ((a - b) * SC) (a + b)) SC * divUp ((a - b) * SC) (a + b)) SC) 3 +
          divUp (2 * divUp (divUp (divUp (divUp ((a - b) * SC) (a + b) * divUp ((a - b) * SC) (a + b)) SC * divUp ((a - b) * SC) (a + b)) SC *
            divUp (divUp ((a - b) * SC) (a + b) * divUp ((a - b) * SC) (a + b)) SC) SC) 5 +
          divUp (4 * divUp (divUp (divUp (divUp (divUp ((a - b) * SC) (a + b) * divUp ((a - b) * SC) (a + b)) SC * divUp ((a - b) * SC) (a + b)) SC *
            divUp (divUp ((a - b) * SC) (a + b) * divUp ((a - b) * SC) (a + b)) SC) SC *
            divUp (divUp ((a - b) * SC) (a + b) * divUp ((a - b) * SC) (a + b)) SC) SC) 7 : ℕ) : ℝ) / SC
      push_cast at ht ⊢
      rw [show ∀ x y z w v : ℝ, (x + y + z + w + v) / SC = x / SC + (y + z + w + v) / SC by intros; ring]
      linarith only [hhi, ht.2]

private def cordicInv (tgt : ℝ) (st : ℕ × ℕ × ℕ × ℕ) : Prop :=
  0 < st.2.1 ∧ st.2.1 ≤ st.1 ∧
  (st.2.2.1 : ℝ) / SC + Real.log ((st.1 : ℝ) / st.2.1) ≤ tgt ∧
  tgt ≤ (st.2.2.2 : ℝ) / SC + Real.log ((st.1 : ℝ) / st.2.1)

private lemma cstepSt_inv (q m c : ℕ) {tgt : ℝ} {st : ℕ × ℕ × ℕ × ℕ}
    (hm : 0 < m) (hq : q = 2 * m + 1)
    (hcb : (c : ℝ) / SC ≤ Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ∧
           Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ≤ ((c + 1 : ℕ) : ℝ) / SC)
    (hs : cordicInv tgt st) :
    cordicInv tgt (cstepSt m c st) := by
  have hrat : (((q : ℝ) + 1) / ((q : ℝ) - 1)) = ((m + 1 : ℕ) : ℝ) / m := by
    subst hq
    have hmp : (0 : ℝ) < m := by exact_mod_cast hm
    push_cast; field_simp; ring
  rw [hrat] at hcb
  rcases st with ⟨a, b, lo, hi⟩
  unfold cordicInv at hs
  unfold cstepSt cordicInv
  dsimp only at hs ⊢
  cases hble : Nat.ble (Nat.mul (Nat.add m 1) b) (Nat.mul m a)
  · exact hs
  · dsimp only
    have h : (m + 1) * b ≤ m * a := Nat.ble_eq.mp hble
    have hap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by have := hs.1; have := hs.2.1; omega)
    have hbp : (0 : ℝ) < b := by exact_mod_cast hs.1
    have hmp : (0 : ℝ) < m := by exact_mod_cast hm
    have hdiff : Real.log ((a : ℝ) / b) - Real.log (((m * a : ℕ) : ℝ) / ((m + 1) * b : ℕ)) =
        Real.log (((m + 1 : ℕ) : ℝ) / m) := by
      push_cast
      rw [Real.log_div hap.ne' hbp.ne', Real.log_div (by positivity) (by positivity),
          Real.log_mul hmp.ne' hap.ne', Real.log_mul (by positivity) hbp.ne',
          Real.log_div (by positivity) hmp.ne']
      ring
    refine ⟨Nat.mul_pos (Nat.succ_pos m) hs.1, h, ?_, ?_⟩
    · change ((lo + c : ℕ) : ℝ) / SC + Real.log (((m * a : ℕ) : ℝ) / ((m + 1) * b : ℕ)) ≤ tgt
      rw [Nat.cast_add, add_div]; linarith only [hs.2.2.1, hcb.1, hdiff]
    · change tgt ≤ ((hi + c + 1 : ℕ) : ℝ) / SC + Real.log (((m * a : ℕ) : ℝ) / ((m + 1) * b : ℕ))
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hcb2 : Real.log (((m + 1 : ℕ) : ℝ) / m) ≤ ((c : ℝ) + 1) / SC := by
        simpa only [Nat.cast_add, Nat.cast_one] using hcb.2
      linarith only [hs.2.2.2, hcb2, hdiff, show ((hi : ℝ) + c + 1) / SC = (hi : ℝ) / SC + ((c : ℝ) + 1) / SC by ring]

private lemma cordic8_inv {tgt : ℝ} {s0 : ℕ × ℕ × ℕ × ℕ} (h0 : cordicInv tgt s0) :
    cordicInv tgt (cordic8 s0) := by
  have h1 := cstepSt_inv   5   2 C_L1 (by decide) rfl (chkLogConst_sound (by decide) cert_log_consts.2.1) h0
  have h2 := cstepSt_inv   9   4 C_L2 (by decide) rfl (chkLogConst_sound (by decide) cert_log_consts.2.2.1) h1
  have h3 := cstepSt_inv  17   8 C_L3 (by decide) rfl (chkLogConst_sound (by decide) cert_log_consts.2.2.2.1) h2
  have h4 := cstepSt_inv  33  16 C_L4 (by decide) rfl (chkLogConst_sound (by decide) cert_log_consts.2.2.2.2.1) h3
  have h5 := cstepSt_inv  65  32 C_L5 (by decide) rfl (chkLogConst_sound (by decide) cert_log_consts.2.2.2.2.2.1) h4
  have h6 := cstepSt_inv 129  64 C_L6 (by decide) rfl (chkLogConst_sound (by decide) cert_log_consts.2.2.2.2.2.2.1) h5
  have h7 := cstepSt_inv 257 128 C_L7 (by decide) rfl (chkLogConst_sound (by decide) cert_log_consts.2.2.2.2.2.2.2.1) h6
  exact cstepSt_inv 513 256 C_L8 (by decide) rfl (chkLogConst_sound (by decide) cert_log_consts.2.2.2.2.2.2.2.2) h7

lemma logLH_sound {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    ((logLH a b).1 : ℝ) / SC ≤ Real.log ((a : ℝ) / b) ∧
    Real.log ((a : ℝ) / b) ≤ ((logLH a b).2 : ℝ) / SC := by
  have h2 := chkLogConst_sound (by decide) cert_log_consts.1
  have h2rat : (((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [h2rat, Nat.cast_add, Nat.cast_one] at h2
  have h0_fn : ∀ r0 : ℕ × ℕ × ℕ, 0 < r0.2.1 → r0.2.1 ≤ r0.1 →
      Real.log ((a : ℝ) / b) = Real.log ((r0.1 : ℝ) / r0.2.1) + (r0.2.2 : ℝ) * Real.log 2 →
      ((logLH_tail (cordic8 (r0.1, r0.2.1, r0.2.2 * C_LN2, r0.2.2 * (C_LN2 + 1)))).1 : ℝ) / SC ≤ Real.log ((a : ℝ) / b) ∧
      Real.log ((a : ℝ) / b) ≤ ((logLH_tail (cordic8 (r0.1, r0.2.1, r0.2.2 * C_LN2, r0.2.2 * (C_LN2 + 1)))).2 : ℝ) / SC := by
    intro r0 hr1 hr2 hr3
    have h0 : cordicInv (Real.log ((a : ℝ) / b)) (r0.1, r0.2.1, r0.2.2 * C_LN2, r0.2.2 * (C_LN2 + 1)) := by
      refine ⟨hr1, hr2, ?_, ?_⟩
      · dsimp only; push_cast; rw [hr3, mul_div_assoc]
        linarith only [mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg r0.2.2)]
      · dsimp only; push_cast; rw [hr3, mul_div_assoc]
        linarith only [mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg r0.2.2)]
    have h8 := cordic8_inv h0
    exact logLH_tail_close h8.1 h8.2.1 h8.2.2.1 h8.2.2.2
  have hr0 := red2_spec 16 a b 0 hb hba
  simp only [Nat.cast_zero, zero_mul, add_zero] at hr0
  exact h0_fn (red2 16 a b 0) hr0.1 hr0.2.1 hr0.2.2

end C17a
