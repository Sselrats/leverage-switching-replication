import ItoPort.CIRLocalSolution

/-! Every finite horizon has a uniform finite subdivision whose step meets
the Lipschitz Picard contraction condition. -/

namespace ItoPort.FiniteSubdivision

open scoped NNReal

theorem exists_uniform_step (T Lb Lσ : ℝ≥0) :
    ∃ (n : ℕ) (δ : ℝ≥0), 0 < n ∧ (n : ℝ≥0) * δ = T ∧
      (δ : ℝ) * Lb + Real.sqrt (δ : ℝ) * Lσ < 1 := by
  obtain ⟨ε, hε, hc⟩ := CIRLocalSolution.exists_small_horizon Lb Lσ
  obtain ⟨n, hn⟩ := exists_nat_gt ((T : ℝ) / ε)
  have hnpos : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn0 : n ≠ 0 := by exact_mod_cast (ne_of_gt hnpos)
  have hnr : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn0
  let δ : ℝ≥0 := T / (n : ℝ≥0)
  have hδ : (δ : ℝ) ≤ ε := by
    change (T : ℝ) / n ≤ ε
    apply (div_le_iff₀ hnpos).mpr
    have he : 0 < (ε : ℝ) := hε
    have hh := (div_lt_iff₀ he).mp hn
    linarith
  refine ⟨n, δ, Nat.pos_of_ne_zero hn0, mul_div_cancel₀ T hnr, ?_⟩
  exact lt_of_le_of_lt
    (add_le_add (mul_le_mul_of_nonneg_right hδ Lb.coe_nonneg)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hδ) Lσ.coe_nonneg)) hc

theorem step_contraction (n : ℕ) (δ Lb Lσ : ℝ≥0)
    (hc : (δ : ℝ) * Lb + Real.sqrt (δ : ℝ) * Lσ < 1) :
    (((n + 1 : ℕ) : ℝ≥0) * δ : ℝ) - ((n : ℝ≥0) * δ : ℝ)
      |> fun d => d * Lb + Real.sqrt d * Lσ < 1 := by
  have heq : (((n + 1 : ℕ) : ℝ≥0) * δ : ℝ) - ((n : ℝ≥0) * δ : ℝ) = δ := by
    push_cast
    ring
  change _ * (Lb : ℝ) + Real.sqrt _ * Lσ < 1
  rw [heq]
  exact hc

end ItoPort.FiniteSubdivision
