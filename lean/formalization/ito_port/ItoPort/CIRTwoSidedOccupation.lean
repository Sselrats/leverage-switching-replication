import ItoPort.CIRBranchedCycleMeans
import ItoPort.CIRIntegrableRestartEvent

/-! Actual occupation up to a two-sided CIR exit. The signed and absolute
means follow from the actual first-upper-hit Green theorem and the conditional
post-exit Green reward. Neither an exit reward nor integrability is assumed. -/
noncomputable section
namespace ItoPort.CIRTwoSidedOccupation
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale MathFin.ItoIntegralCLM
open CIRBranchedCycleTimes CIRIntegrableRegenerativeMarks CIRIntegrableFirstHitMarks
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F gamma z beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
    (hgz : gamma < z) (hzb : z < beta)

local notation "hz" => lt_trans hg hgz
local notation "hb" => lt_trans (lt_trans hg hgz) hzb
local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz
local notation "hS" => ActualCIRControl.solution_adapted hBF hcont hnull F z hF hz
local notation "τ" => exitTime (CIRConstructedProcess.Solution.process S) gamma beta
local notation "A" => lowerEvent (CIRConstructedProcess.Solution.process S) gamma beta
include hzb

/-- The actual beta hit after the first boundary exit is the original first beta hit. -/
theorem upper_after_exit :
    ThresholdHittingPolicy.hitAfterStopping (S).process {beta} τ =
      ActualCIRHittingMean.firstHit hBF hcont hnull F z hF hz beta := by
  apply CIRBranchedCycleMeans.hitAfter_eq_first (S).continuous beta τ
  intro ω
  rw [exit_eq_twoSided hBF hcont hnull F gamma z beta hF hg hgz hzb]
  exact CIRTwoSidedExit.time_le_firstHit hBF hcont hnull F z hF hz gamma beta ω

/-- The actual remaining occupation from the exit until first beta has its
endpoint-conditioned mean, with the successful branch contributing zero. -/
theorem remainder_mean (f : ℝ → ℝ) (hf : Continuous f)
    (hi : Integrable f (GammaMeasure.law F)) :
    Integrable (fun ω => (mark (S).process f τ
      (ThresholdHittingPolicy.hitAfterStopping (S).process {beta} τ) ω).2.1) μ ∧
      (∫ ω, (mark (S).process f τ
        (ThresholdHittingPolicy.hitAfterStopping (S).process {beta} τ) ω).2.1 ∂μ) =
        μ.real A * greenReward F gamma beta f := by
  have ht := exit_stopping hS (S).continuous gamma beta
  have hfin := (exit_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb).mono fun _ h => h.1
  have hA := lowerEvent_measurable hS (S).continuous gamma beta
  have hs := exit_state_on_branches hBF hcont hnull F gamma z beta hF hg hgz hzb
  have hL := CIRIntegrableRestartEvent.reward_on_event hBF hcont hnull F z hF hz
    ht hfin hg hb f hf hi hA (hs.mono fun _ h => h.1)
  have hU := CIRIntegrableRestartEvent.reward_on_event hBF hcont hnull F z hF hz
    ht hfin hb hb f hf hi hA.compl (hs.mono fun _ h => h.2)
  let Y := fun ω => (mark (S).process f τ
    (ThresholdHittingPolicy.hitAfterStopping (S).process {beta} τ) ω).2.1
  have he : Y = fun ω => (A).indicator Y ω + Aᶜ.indicator Y ω := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h]
  have hzero : greenReward F beta beta f = 0 := by
    rw [greenReward, ite_eq_left le_rfl, GreenOccupationKernel.integral_upward hF hb le_rfl hi]
    simp
  refine ⟨(hL.1.add hU.1).congr (ae_of_all _ fun ω => congrFun he.symm ω), ?_⟩
  change (∫ ω, Y ω ∂μ) = _
  calc
    _ = (∫ ω, (A).indicator Y ω + Aᶜ.indicator Y ω ∂μ) := congrArg (fun v => ∫ ω, v ω ∂μ) he
    _ = _ := by rw [integral_add hL.1 hU.1, hL.2, hU.2, hzero, mul_zero, add_zero]

/-- Genuine signed exit occupation and its Green formula. Applying the same
theorem to `abs ∘ f` supplies the actual variation bound in L1. -/
theorem integrable_mean (f : ℝ → ℝ) (hf : Continuous f)
    (hi : Integrable f (GammaMeasure.law F)) :
    Integrable (CIRCycleOccupation.atStop (rate (S).process f) τ) μ ∧
      (∫ ω, CIRCycleOccupation.atStop (rate (S).process f) τ ω ∂μ) =
        greenReward F z beta f - μ.real A * greenReward F gamma beta f := by
  have hR := remainder_mean hBF hcont hnull F gamma z beta hF hg hgz hzb f hf hi
  have hH := reward_integrable_mean hBF hcont hnull F z hF hz beta hb hi
  let H := ActualCIRHittingMean.firstHit hBF hcont hnull F z hF hz beta
  let Y := CIRCycleOccupation.atStop (rate (S).process f) H
  let D := fun ω => (mark (S).process f τ
    (ThresholdHittingPolicy.hitAfterStopping (S).process {beta} τ) ω).2.1
  have hY : Y = CIRGreenOccupation.rewardIntegral hBF hcont hnull F z hF hz beta f := by
    funext ω
    exact CIRCycleOccupation.atStop_eq_integral (rate (S).process f) H ω
  have he : CIRCycleOccupation.atStop (rate (S).process f) τ = fun ω => Y ω - D ω := by
    funext ω
    dsimp only [D, mark]
    rw [upper_after_exit hBF hcont hnull F gamma z beta hF hg hgz hzb]
    change _ = Y ω - (Y ω - _)
    ring
  have hYi : Integrable Y μ := hY.symm ▸ hH.1
  refine ⟨(hYi.sub hR.1).congr (ae_of_all _ fun ω => congrFun he.symm ω), ?_⟩
  rw [he, integral_sub hYi hR.1, hR.2, hY, hH.2]

end ItoPort.CIRTwoSidedOccupation
