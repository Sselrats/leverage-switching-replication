import ItoPort.FiniteSwitchingIto

/-! # Cumulative variation of counted occupation rewards

This deterministic estimate retains any nonzero initial count. It requires
only genuine local time integrability and monotonicity of the literal count.
-/

noncomputable section
namespace ItoPort.CountedOccupationVariation
open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal

def reward (H : ℝ≥0 → ℝ) (N : ℝ≥0 → ℕ) (cost : ℝ) (T : ℝ≥0) : ℝ :=
  (∫ t, H t ∂timeMeasure_T T) - cost * N T

def variation (H : ℝ≥0 → ℝ) (N : ℝ≥0 → ℕ) (cost : ℝ) (T : ℝ≥0) : ℝ :=
  (∫ t, |H t| ∂timeMeasure_T T) + |cost| * N T

theorem bounds {H : ℝ≥0 → ℝ} {N : ℝ≥0 → ℕ}
    (hI : ∀ T, Integrable H (timeMeasure_T T)) (hN : Monotone N) (cost : ℝ) :
    Monotone (variation H N cost) ∧
    (∀ T, |reward H N cost T| ≤ variation H N cost T) ∧
    ∀ s t, s ≤ t → |reward H N cost t - reward H N cost s| ≤
      variation H N cost t - variation H N cost s := by
  let P (T : ℝ≥0) := ∫ t, H t ∂timeMeasure_T T
  let U (T : ℝ≥0) := ∫ t, |H t| ∂timeMeasure_T T
  let Q (T : ℝ≥0) := (N T : ℝ)
  have hQ : Monotone Q := fun s t hst => Nat.cast_le.mpr (hN hst)
  have hU (s t : ℝ≥0) (hst : s ≤ t) : U t - U s = ∫ r in Ioc s t, |H r| ∂timeMeasure :=
    FiniteSwitchingIto.primitive_sub hst le_rfl (hI t).abs
  have hUm : Monotone U := by
    intro s t hst
    have hn : 0 ≤ U t - U s := by
      rw [hU s t hst]
      exact integral_nonneg (fun _ => abs_nonneg _)
    linarith
  have hP (s t : ℝ≥0) (hst : s ≤ t) : |P t - P s| ≤ U t - U s := by
    rw [hU s t hst]
    have hi := FiniteSwitchingIto.primitive_sub hst le_rfl (hI t)
    change P t - P s = _ at hi
    rw [hi]
    exact abs_integral_le_integral_abs
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    exact add_le_add (hUm hst) (mul_le_mul_of_nonneg_left (hQ hst) (abs_nonneg cost))
  · intro T
    change |P T - cost * Q T| ≤ U T + |cost| * Q T
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (show 0 ≤ Q T from Nat.cast_nonneg _)]
    have hh : |P T| ≤ U T := abs_integral_le_integral_abs
    linarith
  · intro s t hst
    change |(P t - cost * Q t) - (P s - cost * Q s)| ≤
      (U t + |cost| * Q t) - (U s + |cost| * Q s)
    rw [show (P t - cost * Q t) - (P s - cost * Q s) =
      (P t - P s) - cost * (Q t - Q s) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hQ hst))]
    nlinarith [hP s t hst]

end ItoPort.CountedOccupationVariation
