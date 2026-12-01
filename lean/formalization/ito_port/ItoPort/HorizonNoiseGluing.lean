import ItoPort.HorizonExtension
import ItoPort.ContinuousItoAlgebra
import ItoPort.TailEquationGluing

/-!
# Joining actual past and tail Itô noises on one common event

The past integrand is zero-extended into the larger predictable L² space and
added to the new tail class. Actual horizon consistency and common-event
linearity identify its continuous Itô representative with the clamped past
noise plus the tail noise, simultaneously at every time in the new horizon.

Joining the past and tail drift equations then gives an integral equation
with this single actual Itô class. The old equation, tail equation, agreement
of paths on the old interval, and pathwise drift integrability are explicit
inputs. Identifying the combined class with a prescribed diffusion coefficient
of the new path, and constructing the equations from an SDE solution, remain
separate steps; no such identification is hidden in the algebraic wrapper.
-/

noncomputable section

namespace ItoPort.HorizonNoiseGluing

open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- The single actual integrand obtained from the old integrand and the new tail. -/
def combined (a T : ℝ≥0) (haT : a ≤ T) (hBmeas : ∀ t, Measurable (B t))
    (oldφ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas))
    (tailψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  HorizonExtension.zeroExtend a T haT hBmeas oldφ + tailψ

/-- Its actual representative is the sum of the zero-extended old class and the tail class. -/
theorem combined_coeFn (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (oldφ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas))
    (tailψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(combined a T haT hBmeas oldφ tailψ) =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
      fun z => (HorizonExtension.band a).indicator ⇑oldφ z + tailψ z := by
  filter_upwards [Lp.coeFn_add (HorizonExtension.zeroExtend a T haT hBmeas oldφ) tailψ,
    HorizonExtension.zeroExtend_coeFn a T haT hBmeas oldφ] with z hz he
  change ((HorizonExtension.zeroExtend a T haT hBmeas oldφ + tailψ :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) : ℝ≥0 × Ω → ℝ) z = _
  rw [hz, Pi.add_apply, he]

/-- Common-event equality of the actual combined continuous Itô process with its two pieces. -/
theorem continuousMod_combined (hB : IsPreBrownianReal B μ)
    (a T : ℝ≥0) (haT : a ≤ T) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (oldφ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas))
    (tailψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      itoContinuousMod T hBmeas (combined a T haT hBmeas oldφ tailψ) t ω =
        itoContinuousMod a hBmeas oldφ (min t a) ω +
          itoContinuousMod T hBmeas tailψ t ω := by
  filter_upwards [ContinuousItoAlgebra.add_on_horizon hB T hBmeas hBcont
      (HorizonExtension.zeroExtend a T haT hBmeas oldφ) tailψ,
    HorizonExtension.itoContinuousMod_zeroExtend hB a T haT hBmeas hBcont oldφ]
    with ω hadd hext t ht
  change itoContinuousMod T hBmeas
    (HorizonExtension.zeroExtend a T haT hBmeas oldφ + tailψ) t ω = _
  rw [hadd t ht, hext t ht]

/-- Join the two pathwise equations into one common-event equation with a single
 actual finite-horizon Itô class. Coefficient identification is not assumed or concluded. -/
theorem equation_of_past_and_tail (hB : IsPreBrownianReal B μ)
    (a T : ℝ≥0) (haT : a ≤ T) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (oldφ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas))
    (tailψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (x₀ : ℝ) (b : ℝ → ℝ) (X U : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a → X t ω = x₀ +
      (∫ s, b (X s ω) ∂timeMeasure_T t) + itoContinuousMod a hBmeas oldφ t ω)
    (hU : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → U t ω = X (min t a) ω +
      (∫ s, if a < s then b (U s ω) else 0 ∂timeMeasure_T t) +
        itoContinuousMod T hBmeas tailψ t ω)
    (hagree : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a → U t ω = X t ω)
    (hint : ∀ᵐ ω ∂μ, Integrable (fun s => b (U s ω)) (timeMeasure_T T)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → U t ω = x₀ +
      (∫ s, b (U s ω) ∂timeMeasure_T t) +
        itoContinuousMod T hBmeas (combined a T haT hBmeas oldφ tailψ) t ω := by
  have hjoin := TailEquationGluing.equation_of_past_and_tail a T x₀ b X U
    (itoContinuousMod a hBmeas oldφ) (itoContinuousMod T hBmeas tailψ) hX hU hagree hint
  filter_upwards [hjoin, continuousMod_combined hB a T haT hBmeas hBcont oldφ tailψ]
    with ω hj hn t ht
  rw [hn t ht]
  exact hj t ht

end ItoPort.HorizonNoiseGluing
