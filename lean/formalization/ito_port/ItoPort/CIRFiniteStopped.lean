import ItoPort.FiniteHorizonContinuation
import ItoPort.CIRLocalStopped

/-!
# Actual exit-stopped clipped CIR solutions on every prescribed finite horizon

Finite continuation constructs an actual globally clipped CIR solution on the
specified horizon. Its continuous, augmented-adapted representative and actual
raw L² diffusion class supply the inputs of the existing exit-stopping theorem.
The result includes the literal stopped CIR coefficient, the actual stopped
Itô decomposition, integrability, and the first-moment bound `E[U stopped] ≤ x₀+T`.

The horizon is supplied in advance and need not satisfy a small-time contraction
condition. No stopped decomposition or expectation bound is assumed. The result
still stops a clipped solution at its actual exit from `[a,b]`; compatibility
between different clipping levels and a global unclipped CIR construction are
not asserted here. The zero horizon is included.
-/

noncomputable section

namespace ItoPort.CIRFiniteStopped

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open CIRExitTimes CIRLocalCoefficients
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- On any prescribed finite horizon, the actual clipped construction gives the
 literal exit-stopped CIR coefficient and equation, and its derived first-moment bound. -/
theorem exists_stopped_clipped_solution (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (T : ℝ≥0) {F a b x₀ : ℝ} (hF : 0 < F) (ha : 0 < a) (hx₀ : x₀ ∈ Icc a b) :
    ∃ U : ℝ≥0 → Ω → ℝ, ∃ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas),
      (∀ ω, Continuous (fun t => U t ω)) ∧
      StronglyAdapted (augFiltration (μ := μ) hBmeas) U ∧
      (∀ ω, U 0 ω = x₀) ∧
      (⇑ψ =ᵐ[(timeMeasure_T T).prod μ] fun z =>
        CIRPredictable.stoppingMask (exitTime a b U) z.1 z.2 *
          diffusion F (stoppedState a b U z.1 z.2)) ∧
      (∀ᵐ ω ∂μ, stoppedState a b U T ω = x₀ + CIRStoppedMean.stoppedDrift a b U T ω +
        itoIntegralCLM_T hB T hBmeas ψ ω) ∧
      Integrable (stoppedState a b U T) μ ∧
      (∫ ω, stoppedState a b U T ω ∂μ) ≤ x₀ + T := by
  obtain ⟨S⟩ := FiniteHorizonContinuation.exists_clipped_solution hB hBmeas hBcont x₀ T
    hF ha (hx₀.1.trans hx₀.2)
  have hinit : ∀ ω, S.process 0 ω ∈ Icc a b := fun ω => (S.initial ω).symm ▸ hx₀
  have heq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → S.process t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) t, clippedDrift a b (S.process s ω) ∂timeMeasure) +
      itoContinuousMod T hBmeas S.diffusion t ω := by
    filter_upwards [S.equation] with ω hω t ht
    simpa only [timeMeasure_T] using hω t ht
  refine ⟨S.process,
    CIRLocalStopped.exitClass a b hBmeas S.adapted S.continuous T S.diffusion,
    S.continuous, S.adapted, S.initial,
    CIRLocalStopped.exitClass_coe F a b hBmeas S.adapted S.continuous hinit T
      S.diffusion S.coefficient,
    CIRLocalStopped.stopped_decomposition hB T hBmeas hBcont S.adapted S.continuous
      hinit S.diffusion heq, ?_⟩
  exact CIRLocalStopped.stopped_integrable_and_mean_le hB T hBmeas hBcont ha
    S.adapted S.continuous hinit S.diffusion heq

end ItoPort.CIRFiniteStopped
