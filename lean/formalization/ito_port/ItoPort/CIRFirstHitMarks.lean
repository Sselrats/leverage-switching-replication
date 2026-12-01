import ItoPort.CIRGammaState
import ItoPort.CIRCycleOccupation

/-!
# Actual first-hit length, reward, and variation marks

The reference mark is a literal integral along the constructed CIR path up
to its first hit of a positive target. It is measurable in the supplied
stopped past. Its genuine first moments are the proved Green occupation
moments, and its variation coordinate dominates the absolute reward on every
path. This module does not assume or assert independence of successive marks.
-/

noncomputable section
namespace ItoPort.CIRFirstHitMarks
open Switching MeasureTheory ProbabilityTheory Set
open MathFin.ItoLocalMartingale MathFin.ItoIntegralCLM
open scoped NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hB hcont hnull F x hF hx
local notation "τ" => ActualCIRHittingMean.firstHit hB hcont hnull F x hF hx

/-- The three coordinates are duration, actual signed reward, and its
pathwise variation bound. The mark uses the same actual first-hit process
and the same null-path representative as the Green occupation theorem. -/
def firstMark (b : ℝ) (f : CIRFeller.State →ᵇ ℝ) (ω : Ω) : ℝ × ℝ × ℝ :=
  (StoppingTimeFiniteMean.realTime (τ b) ω,
    CIRGreenOccupation.rewardIntegral hB hcont hnull F x hF hx b
      (CIRGammaState.lift f) ω,
    ‖f‖ * StoppingTimeFiniteMean.realTime (τ b) ω)

theorem reward_process_adapted (f : CIRFeller.State →ᵇ ℝ) :
    StronglyAdapted 𝓕 (fun t ω => CIRGammaState.lift f ((S).process t ω)) := by
  intro t
  exact ((CIRGammaState.lift_measurable f).comp
    ((ActualCIRControl.solution_adapted hB hcont hnull F x hF hx) t).measurable).stronglyMeasurable

theorem reward_process_continuous (f : CIRFeller.State →ᵇ ℝ) (ω : Ω) :
    Continuous (fun t => CIRGammaState.lift f ((S).process t ω)) :=
  CIRGammaState.lift_comp_continuous f ((S).continuous ω) (fun t => (S).positive t ω)

theorem rewardIntegral_eq_atStop (b : ℝ) (f : CIRFeller.State →ᵇ ℝ) :
    CIRGreenOccupation.rewardIntegral hB hcont hnull F x hF hx b (CIRGammaState.lift f) =
      CIRCycleOccupation.atStop (fun t ω => CIRGammaState.lift f ((S).process t ω)) (τ b) := by
  funext ω
  exact (CIRCycleOccupation.atStop_eq_integral
    (fun t ω => CIRGammaState.lift f ((S).process t ω)) (τ b) ω).symm

/-- Strict measurability in the original supplied stopped sigma-algebra. -/
theorem firstMark_stopped_measurable (b : ℝ) (f : CIRFeller.State →ᵇ ℝ) :
    Measurable[(ActualCIRHittingMean.firstHit_isStoppingTime
      hB hcont hnull F x hF hx b).measurableSpace]
      (firstMark hB hcont hnull F x hF hx b f) := by
  have hτ := ActualCIRHittingMean.firstHit_isStoppingTime hB hcont hnull F x hF hx b
  have htime : Measurable[hτ.measurableSpace] (StoppingTimeFiniteMean.realTime (τ b)) :=
    (hτ.measurable.untopD 0).coe_nnreal_real
  have hr : Measurable[hτ.measurableSpace]
      (CIRGreenOccupation.rewardIntegral hB hcont hnull F x hF hx b (CIRGammaState.lift f)) := by
    rw [rewardIntegral_eq_atStop]
    exact CIRCycleOccupation.atStop_measurable
      (reward_process_adapted hB hcont hnull F x hF hx f)
      (reward_process_continuous hB hcont hnull F x hF hx f) hτ
  exact htime.prodMk (hr.prodMk (measurable_const.mul htime))

theorem firstMark_measurable (b : ℝ) (f : CIRFeller.State →ᵇ ℝ) :
    Measurable (firstMark hB hcont hnull F x hF hx b f) :=
  (firstMark_stopped_measurable hB hcont hnull F x hF hx b f).mono
    (ActualCIRHittingMean.firstHit_isStoppingTime hB hcont hnull F x hF hx b).measurableSpace_le
    le_rfl

theorem length_nonneg (b : ℝ) (f : CIRFeller.State →ᵇ ℝ) (ω : Ω) :
    0 ≤ (firstMark hB hcont hnull F x hF hx b f ω).1 :=
  StoppingTimeFiniteMean.realTime_nonneg _ ω

/-- The actual partial integral is dominated by norm times actual duration;
this remains true on the exceptional infinite-hit paths, where both are zero. -/
theorem reward_abs_le_variation (b : ℝ) (f : CIRFeller.State →ᵇ ℝ) (ω : Ω) :
    |(firstMark hB hcont hnull F x hF hx b f ω).2.1| ≤
      (firstMark hB hcont hnull F x hF hx b f ω).2.2 := by
  have hbnd : ∀ t ω, |CIRGammaState.lift f ((S).process t ω)| ≤ ‖f‖ := by
    intro t ω
    simpa only [Real.norm_eq_abs] using CIRGammaState.lift_norm_le f ((S).process t ω)
  have h := CIRCycleOccupation.primitive_increment_bound
    (reward_process_continuous hB hcont hnull F x hF hx f) hbnd
    (s := 0) (t := (τ b ω).untopD 0) bot_le ω
  rw [CIRCycleOccupation.primitive_zero, sub_zero] at h
  simpa only [sub_zero, NNReal.coe_zero,
    CIRCycleOccupation.primitive, firstMark, CIRGreenOccupation.rewardIntegral,
    StoppingTimeFiniteMean.realTime] using h

theorem mean_length (b : ℝ) (hb : 0 < b) (f : CIRFeller.State →ᵇ ℝ) :
    (∫ ω, (firstMark hB hcont hnull F x hF hx b f ω).1 ∂μ) =
      ActualCIRHittingMean.greenMean F x b :=
  (ActualCIRHittingMean.firstHit_finite_mean hB hcont hnull F x hF hx b hb).2.2

/-- Genuine Bochner integrability of the whole mark, derived before using
any expectation or law comparison for it. -/
theorem firstMark_integrable (b : ℝ) (hb : 0 < b) (f : CIRFeller.State →ᵇ ℝ) :
    Integrable (firstMark hB hcont hnull F x hF hx b f) μ := by
  have hl := (ActualCIRHittingMean.firstHit_finite_mean hB hcont hnull F x hF hx b hb).2.1
  have hv := hl.const_mul ‖f‖
  have hr : Integrable (fun ω => (firstMark hB hcont hnull F x hF hx b f ω).2.1) μ := by
    apply hv.mono' ((firstMark_measurable hB hcont hnull F x hF hx b f).snd.fst.aestronglyMeasurable)
    exact ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs, firstMark] using
        reward_abs_le_variation hB hcont hnull F x hF hx b f ω
  exact hl.prodMk (hr.prodMk hv)

theorem mean_reward_upward (b : ℝ) (hxb : x ≤ b) (f : CIRFeller.State →ᵇ ℝ) :
    (∫ ω, (firstMark hB hcont hnull F x hF hx b f ω).2.1 ∂μ) =
      ∫ y, CIRGammaState.lift f y ∂GreenOccupationKernel.upwardMeasure F x b := by
  rw [GreenOccupationKernel.integral_upward hF hx hxb (CIRGammaState.lift_integrable hF f)]
  exact (CIRGreenOccupation.expected_reward_upward hB hcont hnull F x hF hx b hxb
    (CIRGammaState.lift_integrable hF f)).2.2

theorem mean_reward_downward (b : ℝ) (hb : 0 < b) (hbx : b ≤ x)
    (f : CIRFeller.State →ᵇ ℝ) :
    (∫ ω, (firstMark hB hcont hnull F x hF hx b f ω).2.1 ∂μ) =
      ∫ y, CIRGammaState.lift f y ∂GreenOccupationKernel.downwardMeasure F b x := by
  rw [GreenOccupationKernel.integral_downward hF hb hbx (CIRGammaState.lift_integrable hF f)]
  exact (CIRGreenOccupation.expected_reward_downward hB hcont hnull F x hF hx b hb hbx
    (CIRGammaState.lift_integrable hF f)).2.2

theorem mean_variation (b : ℝ) (hb : 0 < b) (f : CIRFeller.State →ᵇ ℝ) :
    (∫ ω, (firstMark hB hcont hnull F x hF hx b f ω).2.2 ∂μ) =
      ‖f‖ * ActualCIRHittingMean.greenMean F x b := by
  change (∫ ω, ‖f‖ * StoppingTimeFiniteMean.realTime (τ b) ω ∂μ) = _
  rw [integral_const_mul]
  exact congrArg (‖f‖ * ·) (mean_length hB hcont hnull F x hF hx b hb f)

end ItoPort.CIRFirstHitMarks
