import MathFin.Foundations.ItoIntegralProcessContinuousModification
import BrownianMotion.Gaussian.StochasticProcesses

/-!
# Common-event additivity of the actual continuous Itô representative

The L² integral is linear, but its pointwise continuous representative is chosen
separately for each input. Fixed-time modification identities and continuity
on the compact time interval give a common probability-one event on which
additivity holds at every horizon time. This is the process identity needed to
join a past integral and a new tail integral.
-/

noncomputable section

namespace ItoPort.ContinuousItoAlgebra

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

theorem add_at (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω => itoContinuousMod T hBmeas (φ + ψ) t ω) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ t ω + itoContinuousMod T hBmeas ψ t ω := by
  have hs := itoContinuousMod_modification hB T hBmeas hBcont (φ + ψ) ht
  rw [map_add] at hs
  filter_upwards [hs, itoContinuousMod_modification hB T hBmeas hBcont φ ht,
    itoContinuousMod_modification hB T hBmeas hBcont ψ ht,
    Lp.coeFn_add (itoProcessCLM hB T t hBmeas φ) (itoProcessCLM hB T t hBmeas ψ)]
    with ω hs hφ hψ ha
  rw [hs, ha, Pi.add_apply, hφ, hψ]

theorem add_on_horizon (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → itoContinuousMod T hBmeas (φ + ψ) t ω =
      itoContinuousMod T hBmeas φ t ω + itoContinuousMod T hBmeas ψ t ω := by
  have hc₁ : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T =>
      itoContinuousMod T hBmeas (φ + ψ) t ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont (φ + ψ)] with ω hc
    exact hc.comp_continuous continuous_subtype_val (fun t => t.property)
  have hc₂ : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T =>
      itoContinuousMod T hBmeas φ t ω + itoContinuousMod T hBmeas ψ t ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont φ,
      itoContinuousMod_continuousOn hB T hBmeas hBcont ψ] with ω hφ hψ
    exact (hφ.comp_continuous continuous_subtype_val (fun t => t.property)).add
      (hψ.comp_continuous continuous_subtype_val (fun t => t.property))
  have he := indistinguishable_of_modification hc₁ hc₂
    (fun t : Icc (0 : ℝ≥0) T => add_at hB T hBmeas hBcont φ ψ t.property.2)
  filter_upwards [he] with ω hω t ht
  exact hω ⟨t, bot_le, ht⟩

end ItoPort.ContinuousItoAlgebra
