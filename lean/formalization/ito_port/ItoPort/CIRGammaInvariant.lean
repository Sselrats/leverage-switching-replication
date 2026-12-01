import ItoPort.CIRTransitionSemigroup
import ItoPort.CIRTwoPointCycles

/-!
# Gamma invariance of the actual CIR transition action

Actual alternating threshold cycles supply the deterministic-time expected
occupation limit. The proved Markov expectation and bounded time-shift
estimate then identify Gamma as invariant for the actual Feller transition
action on every bounded continuous positive-state test. No stationary-law,
renewal, or Markov conclusion is assumed as an input.
-/

noncomputable section
namespace ItoPort.CIRGammaInvariant
open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoLocalMartingale
open scoped NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) (F : ℝ) (hF : 1 < F)

theorem occupation_eq_reward (x : CIRFeller.State) (f : CIRFeller.State →ᵇ ℝ)
    (T : ℝ≥0) (ω : Ω) :
    CIRCycleOccupation.primitive
      (CIRRegenerativeMarks.rate (ActualCIRControl.solution hB hcont hnull F x hF x.property).process f)
      T ω = CIRExpectedAverages.reward
        (ActualCIRControl.solution hB hcont hnull F x hF x.property) f T ω := by
  apply integral_congr_ae
  exact ae_of_all _ fun t => CIRGammaState.lift_eq f
    (CIRExpectedAverages.positiveProcess
      (ActualCIRControl.solution hB hcont hnull F x hF x.property) t ω)

/-- Actual expected occupation from every deterministic positive initial
state converges to its Gamma mean, by genuine iid two-threshold cycles. -/
theorem expected_reward_tendsto (x : CIRFeller.State) (f : CIRFeller.State →ᵇ ℝ) :
    Tendsto (fun T : ℝ =>
      (∫ ω, CIRExpectedAverages.reward
        (ActualCIRControl.solution hB hcont hnull F x hF x.property) f T.toNNReal ω ∂μ) / T)
      atTop (𝓝 (∫ y, f y ∂CIRGammaState.law F)) := by
  have h := (CIRTwoPointCycles.expected_reward_tendsto hB hcont hnull F x hF x.property
    (a := 1) (b := 2) (by norm_num) (by norm_num) f).2
  simpa only [occupation_eq_reward] using h

include hB hcont hnull in
/-- Gamma is invariant for the genuine CIR transition action. The tested
operators are the actual constructed diffusion's marginal expectations. -/
theorem integral_transition (t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) :
    (∫ y, CIRFeller.transition F hF t f y ∂CIRGammaState.law F) =
      ∫ y, f y ∂CIRGammaState.law F := by
  exact CIRTransitionSemigroup.integral_invariant_of_reward_limit hB hcont hnull F hF
    ⟨1, by norm_num⟩ (expected_reward_tendsto hB hcont hnull F hF ⟨1, by norm_num⟩) t f

include hB hcont hnull in
/-- The same invariant integral identity for the original real Gamma law.
The positive-state lift changes only its null nonpositive part. -/
theorem integral_transition_real (t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) :
    (∫ y, CIRGammaState.lift (CIRFeller.transition F hF t f) y
      ∂Switching.GammaMeasure.law F) =
      ∫ y, CIRGammaState.lift f y ∂Switching.GammaMeasure.law F := by
  simpa only [CIRGammaState.integral_law] using
    integral_transition hB hcont hnull F hF t f

end ItoPort.CIRGammaInvariant
