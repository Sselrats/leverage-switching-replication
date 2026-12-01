import ItoPort.AugmentedStoppedIto
import ItoPort.StoppedDrift
import ItoPort.CIRStoppedCoefficients

/-!
# Actual exit-stopped local CIR equations and first moments

The constructed clipped solution has an everywhere-continuous version adapted
to the measurable-null-augmented natural filtration. Its actual first exit is
therefore a stopping time for the augmented stopping theorem. The stochastic
and deterministic stopping identities remove the stopping-decomposition input
from the local first-moment result.

The existence result is on a strictly positive small deterministic horizon.
It is not a global CIR construction or an Itô formula for a nonlinear function.
-/

noncomputable section

namespace ItoPort.CIRLocalStopped

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open CIRExitTimes CIRLocalCoefficients AugmentedStoppedIntegrand
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The actual predictable L² class stopped at the capped exit of the repaired process. -/
def exitClass (a b : ℝ) (hBmeas : ∀ t, Measurable (B t))
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  augStopLp T hBmeas (StoppingApproximation.cap T (exitTime a b X))
    (StoppingApproximation.cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T
      (exitTime_isStoppingTime a b hX hcont)) φ

/-- The class agrees with the literal stopped, unclipped CIR diffusion in product measure. -/
theorem exitClass_coe (F a b : ℝ) (hBmeas : ∀ t, Measurable (B t))
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hφ : ⇑φ =ᵐ[(timeMeasure_T T).prod μ] fun z => clippedDiffusion F a b (X z.1 z.2)) :
    ⇑(exitClass a b hBmeas hX hcont T φ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => CIRPredictable.stoppingMask (exitTime a b X) z.1 z.2 *
        diffusion F (stoppedState a b X z.1 z.2) := by
  have ht : ∀ᵐ t ∂timeMeasure_T T, t ∈ Ioc (0 : ℝ≥0) T :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [coeFn_augStopLp T hBmeas (StoppingApproximation.cap T (exitTime a b X))
      (StoppingApproximation.cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T
        (exitTime_isStoppingTime a b hX hcont)) φ,
    hφ, Measure.quasiMeasurePreserving_fst.ae ht] with z hz hφz htz
  change (augStopLp T hBmeas _ _ φ) z = _
  rw [hz, hφz, StoppedIntegrandLimit.mask_eq_if,
    ← StoppedDrift.stoppingMask_eq_capMask T (exitTime a b X) z.2 htz.2]
  exact CIRStoppedCoefficients.masked_clippedDiffusion_eq F hcont hinit z.1 z.2

/-- Stopping the actual common-event equation yields the exact stopped equation. -/
theorem stopped_decomposition (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {a b x₀ : ℝ} (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (hinit : ∀ ω, X 0 ω ∈ Icc a b)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (heq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) t, clippedDrift a b (X s ω) ∂timeMeasure) +
      itoContinuousMod T hBmeas φ t ω) :
    ∀ᵐ ω ∂μ, stoppedState a b X T ω = x₀ + CIRStoppedMean.stoppedDrift a b X T ω +
      itoIntegralCLM_T hB T hBmeas (exitClass a b hBmeas hX hcont T φ) ω := by
  have hi : ∀ᵐ ω ∂μ, Integrable (fun s => clippedDrift a b (X s ω)) (timeMeasure_T T) := by
    filter_upwards with ω
    have hc := (clippedDrift_lipschitz a b).continuous.comp (hcont ω)
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd := StoppedDrift.ae_equation_at_cap T x₀ (exitTime a b X) X
    (fun t ω => itoContinuousMod T hBmeas φ t ω) (clippedDrift a b) hi heq
  have hn := AugmentedStoppedIto.integral_augStopLp_cap hB T hBmeas hBcont
    (exitTime_isStoppingTime a b hX hcont) φ
  filter_upwards [hd, hn] with ω hd hn
  rw [CIRStoppedCoefficients.stoppedState_eq_at_cap, hd,
    CIRStoppedCoefficients.integral_masked_clippedDrift_eq hcont hinit]
  exact congrArg (fun z => x₀ + CIRStoppedMean.stoppedDrift a b X T ω + z) hn.symm

theorem stopped_integrable_and_mean_le (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {a b x₀ : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (hinit : ∀ ω, X 0 ω ∈ Icc a b)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (heq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) t, clippedDrift a b (X s ω) ∂timeMeasure) +
      itoContinuousMod T hBmeas φ t ω) :
    Integrable (stoppedState a b X T) μ ∧ (∫ ω, stoppedState a b X T ω ∂μ) ≤ x₀ + T :=
  CIRStoppedMean.stopped_integrable_and_mean_le hB hBmeas ha hX hcont hinit T
    (exitClass a b hBmeas hX hcont T φ)
    (stopped_decomposition hB T hBmeas hBcont hX hcont hinit φ heq)

/-- The actual clipped Picard construction supplies every process and noise input
to the small-horizon exit-stopped CIR equation and its first-moment bound. -/
theorem exists_stopped_clipped_solution (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {F a b x₀ : ℝ} (hF : 0 < F) (ha : 0 < a) (hx₀ : x₀ ∈ Icc a b) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ U : ℝ≥0 → Ω → ℝ,
      ∃ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas),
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
  obtain ⟨T, hT, U, φ, hcont, hU, _hpred, hzero, _hfrozen, _hU2, hφ, heq⟩ :=
    CIRLocalModification.exists_clipped_solution hB hBmeas hBcont hF ha
      (hx₀.1.trans hx₀.2) x₀
  have hinit : ∀ ω, U 0 ω ∈ Icc a b := fun ω => (hzero ω).symm ▸ hx₀
  have heqT : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → U t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) t, clippedDrift a b (U s ω) ∂timeMeasure) +
      itoContinuousMod T hBmeas φ t ω := by
    filter_upwards [heq] with ω hω t ht
    simpa only [min_eq_left ht] using hω t
  refine ⟨T, hT, U, exitClass a b hBmeas hU hcont T φ, hcont, hU, hzero,
    exitClass_coe F a b hBmeas hU hcont hinit T φ hφ,
    stopped_decomposition hB T hBmeas hBcont hU hcont hinit φ heqT, ?_⟩
  exact stopped_integrable_and_mean_le hB T hBmeas hBcont ha hU hcont hinit φ heqT

end ItoPort.CIRLocalStopped
