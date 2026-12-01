import ItoPort.SolutionDifferenceEnergy
import ItoPort.IntegralGronwall
import ItoPort.ProcessEnergyEquality
import ItoPort.FiniteSolutionRestriction

/-!
# Pathwise uniqueness on arbitrary fixed finite horizons

The actual difference of two solutions has integrable second-moment energy.
Its proved prefix-sensitive Itô and drift estimates give the homogeneous
integral inequality. Weak L¹ Grönwall makes every slice energy zero, and path
continuity yields one common equality event. No small-time condition or
continuity of the expected squared difference is required.
-/

noncomputable section

namespace ItoPort.FiniteHorizonUniqueness

open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open FiniteHorizonSolution
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {hBmeas : ∀ t, Measurable (B t)} {b σ : ℝ → ℝ} {x₀ : ℝ}

theorem difference_energy_zero (S R : Solution (μ := μ) T hBmeas b σ x₀)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∀ t ≤ T, (∫ ω, (S.process t ω - R.process t ω) ^ 2 ∂μ) = 0 := by
  apply IntegralGronwall.eq_zero_of_integral_le T
    (2 * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2))
    (fun t => ∫ ω, (S.process t ω - R.process t ω) ^ 2 ∂μ)
    (SolutionDifferenceEnergy.energy_integrable S R T)
  · exact fun _ _ => integral_nonneg fun _ => sq_nonneg _
  · exact fun _ ht => SolutionDifferenceEnergy.energy_le S R hB hBcont hb hσ ht

/-- Equality is simultaneous in time, including the frozen continuation. -/
theorem indistinguishable (S R : Solution (μ := μ) T hBmeas b σ x₀)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, S.process t ω = R.process t ω := by
  have heq := ProcessEnergyEquality.eq_on_horizon T S.process R.process
    (ae_of_all μ fun ω => (S.continuous ω).continuousOn)
    (ae_of_all μ fun ω => (R.continuous ω).continuousOn)
    (fun t _ => (S.moments t).1.sub (R.moments t).1)
    (difference_energy_zero S R hB hBcont hb hσ)
  filter_upwards [heq] with ω hω t
  by_cases ht : t ≤ T
  · exact hω t ht
  · rw [S.frozen t (le_of_not_ge ht) ω, R.frozen t (le_of_not_ge ht) ω]
    exact hω T le_rfl

/-- The actual raw diffusion classes are unique as well as the continuous paths. -/
theorem diffusion_eq (S R : Solution (μ := μ) T hBmeas b σ x₀)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    S.diffusion = R.diffusion := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  filter_upwards [S.coefficient, R.coefficient,
    Measure.quasiMeasurePreserving_snd.ae (indistinguishable S R hB hBcont hb hσ)]
    with z hS hR heq
  exact hS.trans ((congrArg σ (heq z.1)).trans hR.symm)

/-- Independently constructed solutions on different horizons agree on their
common initial interval. Equality beyond that interval is not asserted. -/
theorem agrees_on_smaller_horizon (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {a : ℝ≥0} (haT : a ≤ T)
    (S : Solution (μ := μ) a hBmeas b σ x₀)
    (R : Solution (μ := μ) T hBmeas b σ x₀)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a → S.process t ω = R.process t ω := by
  have heq := indistinguishable S
    (FiniteSolutionRestriction.restrict hB a T haT hBmeas hBcont R) hB hBcont hb hσ
  filter_upwards [heq] with ω hω t ht
  exact (hω t).trans (FiniteSolutionRestriction.restrict_process_eq
    hB a T haT hBmeas hBcont R ht ω)

end ItoPort.FiniteHorizonUniqueness
