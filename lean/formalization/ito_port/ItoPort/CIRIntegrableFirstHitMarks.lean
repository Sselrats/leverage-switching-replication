import ItoPort.CIRFirstHitMarks

/-!
Actual first-hit marks with the literal absolute reward integral as variation.
Gamma-integrable sources may be unbounded; in particular every affine running
reward of a finite menu is covered. No independence or regeneration is assumed.
-/

noncomputable section
namespace ItoPort.CIRIntegrableFirstHitMarks
open Switching MeasureTheory ProbabilityTheory Set
open MathFin.ItoLocalMartingale MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω)) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "τ" => ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx
local notation "R" => CIRGreenOccupation.rewardIntegral hBF hcont hnull F x hF hx

def firstMark (b : ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ × ℝ × ℝ :=
  (StoppingTimeFiniteMean.realTime (τ b) ω, R b f ω, R b (fun y => |f y|) ω)

def greenReward (F x b : ℝ) (f : ℝ → ℝ) : ℝ :=
  if x ≤ b then ∫ y, f y ∂GreenOccupationKernel.upwardMeasure F x b
  else ∫ y, f y ∂GreenOccupationKernel.downwardMeasure F b x

theorem reward_integrable_mean (b : ℝ) (hb : 0 < b) {f : ℝ → ℝ}
    (hf : Integrable f (GammaMeasure.law F)) :
    Integrable (R b f) μ ∧ (∫ ω, R b f ω ∂μ) = greenReward F x b f := by
  by_cases hxb : x ≤ b
  · have he := CIRGreenOccupation.expected_reward_upward hBF hcont hnull F x hF hx b hxb hf
    refine ⟨he.2.1, ?_⟩
    rw [greenReward, ite_eq_left hxb, GreenOccupationKernel.integral_upward hF hx hxb hf]
    exact he.2.2
  · have he := CIRGreenOccupation.expected_reward_downward hBF hcont hnull F x hF hx b hb
      (le_of_not_ge hxb) hf
    refine ⟨he.2.1, ?_⟩
    rw [greenReward, ite_eq_right hxb,
      GreenOccupationKernel.integral_downward hF hb (le_of_not_ge hxb) hf]
    exact he.2.2

theorem variation_nonneg (b : ℝ) (f : ℝ → ℝ) (ω : Ω) :
    0 ≤ (firstMark hBF hcont hnull F x hF hx b f ω).2.2 :=
  integral_nonneg fun _ => abs_nonneg _

theorem reward_abs_le_variation (b : ℝ) (f : ℝ → ℝ) (ω : Ω) :
    |(firstMark hBF hcont hnull F x hF hx b f ω).2.1| ≤
      (firstMark hBF hcont hnull F x hF hx b f ω).2.2 := by
  simpa only [firstMark, CIRGreenOccupation.rewardIntegral, Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (fun t => f ((S).process t ω))
      (μ := timeMeasure_T ((τ b ω).untopD 0)))

theorem firstMark_integrable (b : ℝ) (hb : 0 < b) {f : ℝ → ℝ}
    (hf : Integrable f (GammaMeasure.law F)) :
    Integrable (firstMark hBF hcont hnull F x hF hx b f) μ := by
  exact (ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F x hF hx b hb).2.1.prodMk
    ((reward_integrable_mean hBF hcont hnull F x hF hx b hb hf).1.prodMk
      (reward_integrable_mean hBF hcont hnull F x hF hx b hb hf.abs).1)

theorem firstMark_means (b : ℝ) (hb : 0 < b) {f : ℝ → ℝ}
    (hf : Integrable f (GammaMeasure.law F)) :
    (∫ ω, (firstMark hBF hcont hnull F x hF hx b f ω).1 ∂μ) =
        ActualCIRHittingMean.greenMean F x b ∧
      (∫ ω, (firstMark hBF hcont hnull F x hF hx b f ω).2.1 ∂μ) = greenReward F x b f ∧
      (∫ ω, (firstMark hBF hcont hnull F x hF hx b f ω).2.2 ∂μ) =
        greenReward F x b (fun y => |f y|) :=
  ⟨(ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F x hF hx b hb).2.2,
    (reward_integrable_mean hBF hcont hnull F x hF hx b hb hf).2,
    (reward_integrable_mean hBF hcont hnull F x hF hx b hb hf.abs).2⟩

theorem reward_measurable_at_hit (b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable[(ActualCIRHittingMean.firstHit_isStoppingTime hBF hcont hnull F x hF hx b).measurableSpace]
      (R b f) := by
  have he : R b f = CIRCycleOccupation.atStop (fun t ω => f ((S).process t ω)) (τ b) := by
    funext ω
    exact (CIRCycleOccupation.atStop_eq_integral (fun t ω => f ((S).process t ω)) (τ b) ω).symm
  rw [he]
  apply CIRCycleOccupation.atStop_measurable
  · exact fun t => (hf.measurable.comp
      ((ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) t).measurable).stronglyMeasurable
  · exact fun ω => hf.comp ((S).continuous ω)

theorem firstMark_stopped_measurable (b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable[(ActualCIRHittingMean.firstHit_isStoppingTime hBF hcont hnull F x hF hx b).measurableSpace]
      (firstMark hBF hcont hnull F x hF hx b f) := by
  have ht := ActualCIRHittingMean.firstHit_isStoppingTime hBF hcont hnull F x hF hx b
  exact (ht.measurable.untopD 0).coe_nnreal_real.prodMk
    ((reward_measurable_at_hit hBF hcont hnull F x hF hx b hf).prodMk
      (reward_measurable_at_hit hBF hcont hnull F x hF hx b hf.abs))

theorem affine_firstMark_integrable (b : ℝ) (hb : 0 < b) (c d : ℝ) :
    Integrable (firstMark hBF hcont hnull F x hF hx b (fun y => c+d*y)) μ := by
  have := GammaMeasure.law_isProbabilityMeasure hF
  exact firstMark_integrable hBF hcont hnull F x hF hx b hb
    ((integrable_const c).add ((GammaMeasure.integrable_id_law hF).const_mul d))

end ItoPort.CIRIntegrableFirstHitMarks
