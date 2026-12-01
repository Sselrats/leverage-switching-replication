import ItoPort.CIRMarkov
import ItoPort.CIRExpectedAverages
import ItoPort.CIRGammaState

/-!
# The actual CIR transition semigroup and its Cesàro invariance bridge

The semigroup identity is derived from the proved Markov expectation of the
constructed diffusion and the canonical transition's law identification.
The final theorem in this module is explicitly conditional on a separately
proved regenerative reward limit; it does not itself assert that limit or
completion of the Gamma invariance argument.
-/

noncomputable section
namespace ItoPort.CIRTransitionSemigroup
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open scoped NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) (F : ℝ) (hF : 1 < F)

include hB hcont hnull in
/-- Actual transition semigroup identity, not a stipulated operator law. -/
theorem transition_add (s t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) :
    CIRFeller.transition F hF (s + t) f =
      CIRFeller.transition F hF s (CIRFeller.transition F hF t f) := by
  ext x
  have he := CIRMarkov.actual_integral hB F x hF x.property hcont hnull s t f
  have hleft := CIRFeller.constructed_expectation
    (ActualCIRControl.driver_filtered hB hcont hnull).toIsPreBrownianReal
    (ActualCIRControl.driver_measurable hB) ActualCIRControl.driver_continuous
    F hF (s+t) f x
  have hright := CIRFeller.constructed_expectation
    (ActualCIRControl.driver_filtered hB hcont hnull).toIsPreBrownianReal
    (ActualCIRControl.driver_measurable hB) ActualCIRControl.driver_continuous
    F hF s (CIRFeller.transition F hF t f) x
  exact hleft.symm.trans (he.trans hright)

variable (x : CIRFeller.State)
local notation "A" => ActualCIRControl.solution hB hcont hnull F x hF x.property

/-- The actual Markov expectation in precisely the real-time marginal form
used by the deterministic Cesàro argument. -/
theorem mean_markov (t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) {s : ℝ} (hs : 0 ≤ s) :
    CIRExpectedAverages.mean A (CIRFeller.transition F hF t f) s =
      CIRExpectedAverages.mean A f (s + (t : ℝ)) := by
  dsimp only [CIRExpectedAverages.mean, CIRExpectedAverages.positiveProcess]
  rw [Real.toNNReal_add hs t.coe_nonneg, Real.toNNReal_coe]
  exact (CIRMarkov.actual_integral hB F x hF x.property hcont hnull s.toNNReal t f).symm

/-- Explicit intermediate consumer: the actual Markov equation, Feller
property, and all finite-time integrability are discharged here. Only the
separately established actual regenerative reward limit remains to be passed
by the final Gamma-invariance theorem. -/
theorem integral_invariant_of_reward_limit
    (hlim : ∀ f : CIRFeller.State →ᵇ ℝ,
      Tendsto (fun T : ℝ => (∫ ω, CIRExpectedAverages.reward A f T.toNNReal ω ∂μ) / T)
        atTop (𝓝 (∫ y, f y ∂CIRGammaState.law F)))
    (t : ℝ≥0) (f : CIRFeller.State →ᵇ ℝ) :
    (∫ y, CIRFeller.transition F hF t f y ∂CIRGammaState.law F) =
      ∫ y, f y ∂CIRGammaState.law F := by
  have hmean (g : CIRFeller.State →ᵇ ℝ) :
      CesaroInvariance.mean (CIRExpectedAverages.marginal A) g =
        CIRExpectedAverages.mean A g :=
    funext (CIRExpectedAverages.mean_marginal A g)
  apply CesaroInvariance.integral_invariant (CIRExpectedAverages.marginal A)
    (CIRFeller.transition F hF) (CIRGammaState.law F)
  · intro g a b
    simpa only [hmean] using
      CIRExpectedAverages.mean_intervalIntegrable A g a b
  · intro u g s hs
    simpa only [hmean] using
      mean_markov hB hcont hnull F hF x u g hs
  · intro g
    simpa only [hmean] using
      CIRExpectedAverages.average_tendsto_of_reward A g (hlim g)

end ItoPort.CIRTransitionSemigroup
