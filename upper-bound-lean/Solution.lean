module

public import C17a.Cert_00
public import C17a.Cert_01
public import C17a.Cert_02
public import C17a.Cert_03
public import C17a.Cert_04
public import C17a.Cert_05
public import C17a.Cert_06
public import C17a.Cert_07
public import C17a.Cert_08
public import C17a.Cert_09
public import C17a.Cert_10
public import C17a.Cert_11

@[expose] public section

namespace C17aRamsey

private lemma ok_O0 : C17a.checkOuter C17a.rows_O0 500 (C17a.getLine C17a.linesO 0) = true := by
  decide +kernel

private lemma ok_O1 : C17a.checkOuter C17a.rows_O1 500 (C17a.getLine C17a.linesO 1) = true := by
  decide +kernel

private lemma ok_splits : C17a.checkSplits C17a.rows_D C17a.linesO C17a.linesI C17a.certSplits = true := by
  decide +kernel

private lemma ok_final : C17a.checkFinal C17a.rows_D C17a.certDiagIdx C17a.certBNum C17a.certBDen = true := by
  decide +kernel

private lemma len_O0 : (501 : ℕ) = C17a.rows_O0.length := by decide +kernel
private lemma len_O1 : (501 : ℕ) = C17a.rows_O1.length := by decide +kernel
private lemma len_D  : (566 : ℕ) = C17a.rows_D.length  := by decide +kernel

/-- Asymptotic upper bound on diagonal Ramsey numbers: for all sufficiently large `k` and
    every `n ≥ (341783 / 100000)^k`, every simple graph `G` on `Fin n` or its complement `Gᶜ`
    contains a clique of size `k`. -/
theorem diagonal_ramsey_upper_bound :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ n : ℕ, ((341783 : ℝ) / 100000) ^ k ≤ (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  have hO0_all : C17a.TableRangeValid C17a.rows_O0 C17a.certPool C17a.certMu 0 C17a.rows_O0.length := by
    rw [← len_O0]
    exact C17a.tableRange_chain C17a.cert_00_ok
      (C17a.tableRange_chain C17a.cert_01_ok
        (C17a.tableRange_chain C17a.cert_02_ok C17a.cert_03_ok))
  have hO1_all : C17a.TableRangeValid C17a.rows_O1 C17a.certPool C17a.certMu 0 C17a.rows_O1.length := by
    rw [← len_O1]
    exact C17a.tableRange_chain C17a.cert_04_ok
      (C17a.tableRange_chain C17a.cert_05_ok
        (C17a.tableRange_chain C17a.cert_06_ok C17a.cert_07_ok))
  have hD_all : C17a.TableRangeValid C17a.rows_D C17a.certPool C17a.certMu 0 C17a.rows_D.length := by
    rw [← len_D]
    exact C17a.tableRange_chain C17a.cert_08_ok
      (C17a.tableRange_chain C17a.cert_09_ok
        (C17a.tableRange_chain C17a.cert_10_ok C17a.cert_11_ok))
  have hO_step : ∀ γ : ℝ, 0 ≤ γ →
      (∀ L ∈ C17a.certPool, C17a.IsRamseyExpBound (C17a.toR L.1) (C17a.toR L.2) γ) →
      ∀ L ∈ C17a.linesO, C17a.IsRamseyExpBound (C17a.toR L.1) (C17a.toR L.2) (C17a.toR C17a.certMu * γ) := by
    intro γ hγ hP L hL
    have hμγ : 0 ≤ C17a.toR C17a.certMu * γ := mul_nonneg (C17a.toR_nonneg _) hγ
    have h0 := C17a.checkOuter_sound hμγ (hO0_all γ hγ hP (fun _ h => by omega)) ok_O0
    have h1 := C17a.checkOuter_sound hμγ (hO1_all γ hγ hP (fun _ h => by omega)) ok_O1
    change L ∈ [C17a.getLine C17a.linesO 0, C17a.getLine C17a.linesO 1] at hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact h0
    · exact h1
  have hmain := C17a.verify_diagonal_ramsey (by decide +kernel : C17a.certMu < C17a.SC) hO_step hD_all ok_splits ok_final
  exact Filter.eventually_atTop.mp hmain

end C17aRamsey
