import ItoPort.ActualCIRControl
import ItoPort.CanonicalUpwardHittingMean
import ItoPort.CanonicalDownwardHittingMean

/-!
# Actual Green first-hit expectations on the supplied Brownian basis

The same repaired CIR solution used by the control theorems has finite
integrable first hitting times of every positive target. The two Green
formulas are selected by the initial state's position relative to the target.
The hitting time is also a stopping time in the original supplied filtration.
-/

noncomputable section
namespace ItoPort.ActualCIRHittingMean
open Switching MeasureTheory ProbabilityTheory Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

def firstHit (b : ℝ) : Ω → WithTop ℝ≥0 := hittingAfter (S).process {b} 0

def greenMean (F x b : ℝ) : ℝ :=
  if x ≤ b then GreenPoisson.upward F b x else GreenPoisson.downward F b x

theorem firstHit_isStoppingTime (b : ℝ) :
    IsStoppingTime 𝓕 (firstHit hBF hcont hnull F x hF hx b) := by
  have h := ThresholdHittingPolicy.hitAfterStopping_isStoppingTime
    («X» := (S).process) (A := {b}) isClosed_singleton
    (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
    (isStoppingTime_const 𝓕 (0 : ℝ≥0))
  have he : ThresholdHittingPolicy.hitAfterStopping (S).process {b}
      (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) = firstHit hBF hcont hnull F x hF hx b := by
    funext ω
    exact ThresholdHittingPolicy.hitAfterStopping_of_coe {b} rfl
  rwa [he] at h

theorem firstHit_finite_mean (b : ℝ) (hb : 0 < b) :
    (∀ᵐ ω ∂μ, firstHit hBF hcont hnull F x hF hx b ω ≠ ⊤) ∧
    Integrable (StoppingTimeFiniteMean.realTime (firstHit hBF hcont hnull F x hF hx b)) μ ∧
    (∫ ω, StoppingTimeFiniteMean.realTime (firstHit hBF hcont hnull F x hF hx b) ω ∂μ) =
      greenMean F x b := by
  rcases lt_trichotomy x b with hxb | rfl | hbx
  · rw [greenMean, ite_eq_left hxb.le]
    exact CanonicalUpwardHittingMean.firstHit_finite_mean
      (ActualCIRControl.driver_filtered hBF hcont hnull).toIsPreBrownianReal
      (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
      F x hF hx b hxb
  · have he : firstHit hBF hcont hnull F x hF hx x = fun _ => 0 := by
      funext ω
      apply le_antisymm
      · exact hittingAfter_le_of_mem bot_le (by exact (S).initial ω)
      · exact bot_le
    rw [he]
    simp [StoppingTimeFiniteMean.realTime, greenMean, GreenPoisson.upward]
    change Integrable (fun _ : Ω => (0 : ℝ)) μ
    exact integrable_const 0
  · have he : CanonicalDownwardHittingMean.firstHit (S).process b =
        firstHit hBF hcont hnull F x hF hx b :=
      CanonicalDownwardHittingMean.firstHit_eq_singleton (b := b) (S).continuous
      (fun ω => by rw [(S).initial]; exact hbx.le)
    rw [greenMean, ite_eq_right hbx.not_ge, ← he]
    have hh := CanonicalDownwardHittingMean.firstHit_finite_mean
      (ActualCIRControl.driver_filtered hBF hcont hnull).toIsPreBrownianReal
      (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
      F x hF hx b hb hbx
    exact hh

theorem firstHit_lintegral_eq (b : ℝ) (hb : 0 < b) :
    (∫⁻ ω, firstHit hBF hcont hnull F x hF hx b ω ∂μ) = ENNReal.ofReal (greenMean F x b) := by
  obtain ⟨hf, hi, he⟩ := firstHit_finite_mean hBF hcont hnull F x hF hx b hb
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (StoppingTimeFiniteMean.realTime_nonneg _))]
  apply lintegral_congr_ae
  filter_upwards [hf] with ω hω
  exact (ENNReal.ofReal_toReal hω).symm

end ItoPort.ActualCIRHittingMean
