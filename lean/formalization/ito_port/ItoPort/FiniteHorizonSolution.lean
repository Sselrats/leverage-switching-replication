import ItoPort.FiniteTimeMoments

/-!
# Data for actual finite-horizon Lipschitz solutions

`Solution` keeps a continuous adapted process together with its actual raw L²
Itô integrand and a common-event integral equation. The constructor `initial`
is the already constructed Picard solution, not an assumed SDE decomposition.
Uniform slice moments are proved for that process and retained for continuation.
-/

noncomputable section

namespace ItoPort.FiniteHorizonSolution

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- A finite-horizon solution with a specified actual Itô integrand.
Existence is asserted only by the constructors and existence theorems below. -/
structure Solution (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (b σ : ℝ → ℝ) (x₀ : ℝ) where
  process : ℝ≥0 → Ω → ℝ
  diffusion : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)
  momentBound : ℝ
  continuous : ∀ ω, Continuous (fun t => process t ω)
  adapted : StronglyAdapted (augFiltration (μ := μ) hBmeas) process
  initial : ∀ ω, process 0 ω = x₀
  frozen : ∀ t, T ≤ t → ∀ ω, process t ω = process T ω
  moments : ∀ t, MemLp (process t) 2 μ ∧
    (∫ ω, (process t ω) ^ 2 ∂μ) ≤ momentBound
  coefficient : ⇑diffusion =ᵐ[(timeMeasure_T T).prod μ]
    fun z => σ (process z.1 z.2)
  equation : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → process t ω = x₀ +
    (∫ s, b (process s ω) ∂timeMeasure_T t) +
    itoContinuousMod T hBmeas diffusion t ω

variable (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
  (x₀ : ℝ) (hc : (T : ℝ) * Lb + Real.sqrt (T : ℝ) * Lσ < 1)

/-- The actual small-horizon Picard solution, with its derived slice moments. -/
def initial : Solution (μ := μ) T hBmeas b σ x₀ where
  process := CIRLocalModification.process hB T hBmeas hBcont hb hσ x₀ hc
  diffusion := CIRLocalSolution.diffusionClass hB T hBmeas hBcont hb hσ x₀ hc
  momentBound := 3 * (x₀ ^ 2 + (T : ℝ) *
    ‖CIRLocalSolution.driftClass hB T hBmeas hBcont hb hσ x₀ hc‖ ^ 2 +
    ‖CIRLocalSolution.diffusionClass hB T hBmeas hBcont hb hσ x₀ hc‖ ^ 2)
  continuous := CIRLocalModification.process_continuous hB T hBmeas hBcont hb hσ x₀ hc
  adapted := CIRLocalModification.process_stronglyAdapted hB T hBmeas hBcont hb hσ x₀ hc
  initial := CIRLocalModification.process_zero hB T hBmeas hBcont hb hσ x₀ hc
  frozen := fun _ ht => CIRLocalModification.process_frozen hB T hBmeas hBcont hb hσ x₀ hc ht
  moments := FiniteTimeMoments.modified_process_slice_moments hB T hBmeas hBcont hb hσ x₀ hc
  coefficient := CIRLocalModification.diffusionClass_ae_product hB T hBmeas hBcont hb hσ x₀ hc
  equation := by
    filter_upwards [CIRLocalModification.process_integral_equation hB T hBmeas hBcont hb hσ x₀ hc]
      with ω hω t ht
    simpa only [min_eq_left ht, timeMeasure_T] using hω t

end ItoPort.FiniteHorizonSolution
