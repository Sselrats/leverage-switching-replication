import ItoPort.FiniteHorizonSolution
import ItoPort.AugmentedStoppedIto
import ItoPort.StoppedDrift

/-!
# Stopping an actual finite-horizon solution at an augmented stopping time

The common-event equation stored in `FiniteHorizonSolution.Solution` is
evaluated at `cap t ρ`, for `t ≤ T`. Continuity of the solution and the
Lipschitz drift prove pathwise drift integrability before the deterministic
stopping identity is used. The augmented stopping theorem then identifies
the noise with the actual terminal Itô CLM applied to a stopped raw L² class.

No stopped decomposition or centering assumption is an input. The stopping
time may depend on another process as well as this solution: it is required
only to be a stopping time of the existing measurable-null augmentation.
This module does not assert equality of two stopped solutions, remove
clipping, or enlarge the filtration to an arbitrary usual filtration.
-/

noncomputable section

namespace ItoPort.FiniteSolutionStopping

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessGeneral
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open AugmentedStoppedIntegrand
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
  {b σ : ℝ → ℝ} {x₀ : ℝ}
  (S : FiniteHorizonSolution.Solution (μ := μ) T hBmeas b σ x₀)

/-- The actual stopped integrand in the original full-horizon raw L² space. -/
def stoppedDiffusion (t : ℝ≥0) (ρ : Ω → WithTop ℝ≥0)
    (hρ : IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  augStopLp T hBmeas (StoppingApproximation.cap t ρ)
    (StoppingApproximation.cap_isStoppingTime (augFiltration (μ := μ) hBmeas) t hρ)
    S.diffusion

/-- The stopped raw class represents the literal capped diffusion coefficient
under ordinary time × probability measure. -/
theorem stoppedDiffusion_coe (t : ℝ≥0) (ρ : Ω → WithTop ℝ≥0)
    (hρ : IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ) :
    ⇑(stoppedDiffusion T hBmeas S t ρ hρ) =ᵐ[(timeMeasure_T T).prod μ] fun z =>
      (if z.1 ≤ StoppingApproximation.cap t ρ z.2 then (1 : ℝ) else 0) *
        σ (S.process z.1 z.2) := by
  filter_upwards [coeFn_augStopLp T hBmeas (StoppingApproximation.cap t ρ)
    (StoppingApproximation.cap_isStoppingTime (augFiltration (μ := μ) hBmeas) t hρ)
    S.diffusion, S.coefficient] with z hz hσz
  change (augStopLp T hBmeas _ _ S.diffusion) z = _
  rw [hz, hσz, StoppedIntegrandLimit.mask_eq_if]

/-- Actual continuity on each compact time interval proves integrability.
This is independent of the possibly totalized real integral in an equation. -/
theorem drift_integrable {Lb : ℝ≥0} (hb : LipschitzWith Lb b) (t : ℝ≥0) (ω : Ω) :
    Integrable (fun s => b (S.process s ω)) (timeMeasure_T t) := by
  have hc := hb.continuous.comp (S.continuous ω)
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The masked drift is integrable path by path, even without a stopping-time
assumption on the random bound. -/
theorem masked_drift_integrable {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    (t : ℝ≥0) (ρ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Integrable (fun s => CIRPredictable.stoppingMask ρ s ω * b (S.process s ω))
      (timeMeasure_T t) :=
  StoppedDrift.integrable_mask t ρ (drift_integrable T hBmeas S hb t ω) ω

/-- Evaluate the actual solution equation on its common event and rewrite the
drift. The stochastic process here is still evaluated at the capped time. -/
theorem process_equation_at_cap {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    (t : ℝ≥0) (ht : t ≤ T) (ρ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂μ, S.process (StoppingApproximation.cap t ρ ω) ω = x₀ +
      (∫ s, CIRPredictable.stoppingMask ρ s ω * b (S.process s ω) ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas S.diffusion (StoppingApproximation.cap t ρ ω) ω := by
  apply StoppedDrift.ae_equation_at_cap t x₀ ρ S.process
    (fun s ω => itoContinuousMod T hBmeas S.diffusion s ω) b
  · exact ae_of_all μ (drift_integrable T hBmeas S hb t)
  · filter_upwards [S.equation] with ω hω s hs
    simpa only [timeMeasure_T] using hω s (hs.trans ht)

/-- The actual stopped equation follows from the solution equation and the
proved augmented Itô stopping identity, with no stopped-equation premise. -/
theorem stopped_equation (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun s => B s ω))
    {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    (t : ℝ≥0) (ht : t ≤ T) (ρ : Ω → WithTop ℝ≥0)
    (hρ : IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ) :
    ∀ᵐ ω ∂μ, S.process (StoppingApproximation.cap t ρ ω) ω = x₀ +
      (∫ s, CIRPredictable.stoppingMask ρ s ω * b (S.process s ω) ∂timeMeasure_T t) +
      itoIntegralCLM_T hB T hBmeas (stoppedDiffusion T hBmeas S t ρ hρ) ω := by
  have hd := process_equation_at_cap T hBmeas S hb t ht ρ
  have hn := AugmentedStoppedIto.integral_augStopLp hB T hBmeas hBcont
    (StoppingApproximation.cap_isStoppingTime (augFiltration (μ := μ) hBmeas) t hρ)
    (fun ω => (StoppingApproximation.cap_le t ρ ω).trans ht) S.diffusion
  filter_upwards [hd, hn] with ω hd hn
  rw [hd]
  exact congrArg (fun z => x₀ +
    (∫ s, CIRPredictable.stoppingMask ρ s ω * b (S.process s ω) ∂timeMeasure_T t) + z)
    hn.symm

/-- The noise in the stopped equation is integrable and centered because it
is an actual Itô CLM output, not because centering was assumed for an equation. -/
theorem stopped_noise_integrable_centered (hB : IsPreBrownianReal B μ)
    (t : ℝ≥0) (ρ : Ω → WithTop ℝ≥0)
    (hρ : IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ) :
    Integrable (fun ω =>
      itoIntegralCLM_T hB T hBmeas (stoppedDiffusion T hBmeas S t ρ hρ) ω) μ ∧
      (∫ ω, itoIntegralCLM_T hB T hBmeas
        (stoppedDiffusion T hBmeas S t ρ hρ) ω ∂μ) = 0 := by
  refine ⟨(Lp.memLp _).integrable (by norm_num), ?_⟩
  exact integral_itoIntegralCLM_T hB T hBmeas _

end ItoPort.FiniteSolutionStopping
