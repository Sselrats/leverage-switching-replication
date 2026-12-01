import ItoPort.ClippedStoppedEnergy
import ItoPort.IntegralGronwall
import ItoPort.ProcessEnergyEquality
import ItoPort.ExitTimeAgreement

/-!
# Actual compatibility of different CIR clippings on a fixed horizon

Two actual solutions driven by the same Brownian motion start from the same
point in a positive common inner interval. Their coefficients may use different
outer clipping intervals. The actual common-stopped energy inequality and L¹
Grönwall imply equality of the stopped paths on one common event. In particular,
the paths agree until their common exit and their exits capped at T agree.

This is a finite-horizon localization result. It does not establish that the
exits tend to infinity as clipping is removed, or construct an all-time
unclipped positive CIR process.
-/

noncomputable section

namespace ItoPort.ClippedCompatibility

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open CIRLocalCoefficients ClippedCoefficientComparison
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {hBmeas : ∀ t, Measurable (B t)}
  {F l₁ u₁ l₂ u₂ x₀ : ℝ} (a b : ℝ)
  (S : FiniteHorizonSolution.Solution (μ := μ) T hBmeas
    (clippedDrift l₁ u₁) (clippedDiffusion F l₁ u₁) x₀)
  (R : FiniteHorizonSolution.Solution (μ := μ) T hBmeas
    (clippedDrift l₂ u₂) (clippedDiffusion F l₂ u₂) x₀)
  (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous (fun t => B t ω))
  (hF : 0 < F) (ha : 0 < a)
  (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
  (hx : x₀ ∈ Icc a b)

include hB hBcont hF ha hl₁a hbu₁ hl₂a hbu₂ hx in
theorem stopped_energy_zero :
    ∀ t ≤ T, ClippedStoppedEnergy.energy a b S R t = 0 := by
  apply IntegralGronwall.eq_zero_of_integral_le T
    (2 * ((T : ℝ) + (diffusionConstant F a : ℝ) ^ 2))
    (ClippedStoppedEnergy.energy a b S R)
    (ClippedStoppedEnergy.energy_integrable a b S R hx T)
  · exact fun t _ => ClippedStoppedEnergy.energy_nonneg a b S R t
  · exact fun _ ht => ClippedStoppedEnergy.energy_le a b S R
      hl₁a hbu₁ hl₂a hbu₂ hx hB hBcont hF ha ht

include hB hBcont hF ha hl₁a hbu₁ hl₂a hbu₂ hx in
/-- The common-stopped processes agree simultaneously throughout the horizon. -/
theorem stopped_eq_on_horizon :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      stoppedProcess S.process (commonExit a b S.process R.process) t ω =
        stoppedProcess R.process (commonExit a b S.process R.process) t ω := by
  apply ProcessEnergyEquality.eq_on_horizon T
  · exact ae_of_all μ fun ω => (ClippedStoppedEnergy.stoppedProcess_continuous
      S.continuous (commonExit a b S.process R.process) ω).continuousOn
  · exact ae_of_all μ fun ω => (ClippedStoppedEnergy.stoppedProcess_continuous
      R.continuous (commonExit a b S.process R.process) ω).continuousOn
  · exact fun t _ => ClippedStoppedEnergy.difference_slice_memLp a b S R hx t
  · exact stopped_energy_zero a b S R hB hBcont hF ha hl₁a hbu₁ hl₂a hbu₂ hx

include hB hBcont hF ha hl₁a hbu₁ hl₂a hbu₂ hx in
/-- The original paths coincide until the common exit, including its endpoint. -/
theorem eq_until_commonExit :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      (t : WithTop ℝ≥0) ≤ commonExit a b S.process R.process ω →
      S.process t ω = R.process t ω := by
  filter_upwards [stopped_eq_on_horizon a b S R hB hBcont hF ha hl₁a hbu₁ hl₂a hbu₂ hx]
    with ω hω t ht hρ
  simpa only [stoppedProcess_eq_before hρ] using hω t ht

include hB hBcont hF ha hl₁a hbu₁ hl₂a hbu₂ hx in
/-- The two actual exits from the common inner interval have equal finite caps. -/
theorem capped_exit_eq :
    StoppingApproximation.cap T (CIRExitTimes.exitTime a b S.process) =ᵐ[μ]
      StoppingApproximation.cap T (CIRExitTimes.exitTime a b R.process) :=
  ExitTimeAgreement.cap_exitTime_ae_eq_of_stopped_eq S.continuous R.continuous T
    (stopped_eq_on_horizon a b S R hB hBcont hF ha hl₁a hbu₁ hl₂a hbu₂ hx)

end ItoPort.ClippedCompatibility
