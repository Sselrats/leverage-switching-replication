import ItoPort.CIRTwoSidedOccupation

/-! Genuine L1 rewards of the two-sided, endpoint-branched return cycle.
The rates may be any continuous Gamma-integrable sources. The lower and upper
branch rewards remain correlated with the corresponding exit event. -/
noncomputable section
namespace ItoPort.CIRBranchedCycleRewards
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open CIRBranchedCycleTimes CIRIntegrableRegenerativeMarks CIRIntegrableFirstHitMarks
open scoped NNReal ENNReal Topology

/-- Signed occupation increment on a specified actual segment. -/
def increment {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ)
    (τ σ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ := (mark X f τ σ ω).2.1

/-- Select the branch rate without discarding dependence on the exit event. -/
def selectedIncrement {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (A : Set Ω)
    (fLower fUpper : ℝ → ℝ) (τ σ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  (A).indicator (increment X fLower τ σ) ω + Aᶜ.indicator (increment X fUpper τ σ) ω

def reward {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (gamma z beta dLower dUpper : ℝ)
    (fMiddle fLower fUpper fLastLower fLastUpper : ℝ → ℝ) (ω : Ω) : ℝ :=
  let τ := exitTime X gamma beta
  let σ := waypointTime X gamma beta dLower dUpper
  let ρ := returnTime X gamma z beta dLower dUpper
  let A := lowerEvent X gamma beta
  CIRCycleOccupation.atStop (rate X fMiddle) τ ω +
    selectedIncrement X A fLower fUpper τ σ ω +
    selectedIncrement X A fLastLower fLastUpper σ ρ ω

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

/-- First post-exit segment, including genuine L1 of each selected branch. -/
theorem waypoint_mean (dLower dUpper : ℝ) (hdL : 0 < dLower) (hdU : 0 < dUpper)
    (fLower fUpper : ℝ → ℝ) (hfL : Continuous fLower) (hfU : Continuous fUpper)
    (hiL : Integrable fLower (GammaMeasure.law F)) (hiU : Integrable fUpper (GammaMeasure.law F)) :
    Integrable (selectedIncrement (S).process A fLower fUpper τ
      (waypointTime (S).process gamma beta dLower dUpper)) μ ∧
    (∫ ω, selectedIncrement (S).process A fLower fUpper τ
      (waypointTime (S).process gamma beta dLower dUpper) ω ∂μ) =
      μ.real A * greenReward F gamma dLower fLower +
        μ.real Aᶜ * greenReward F beta dUpper fUpper := by
  have ht := exit_stopping hS (S).continuous gamma beta
  have hfin := (exit_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb).mono fun _ h => h.1
  have hA := lowerEvent_measurable hS (S).continuous gamma beta
  have hs := exit_state_on_branches hBF hcont hnull F gamma z beta hF hg hgz hzb
  have hL := CIRIntegrableRestartEvent.reward_on_event hBF hcont hnull F z hF hz
    ht hfin hg hdL fLower hfL hiL hA (hs.mono fun _ h => h.1)
  have hU := CIRIntegrableRestartEvent.reward_on_event hBF hcont hnull F z hF hz
    ht hfin hb hdU fUpper hfU hiU hA.compl (hs.mono fun _ h => h.2)
  have he : selectedIncrement (S).process A fLower fUpper τ
      (waypointTime (S).process gamma beta dLower dUpper) = fun ω =>
      (A).indicator (increment (S).process fLower τ
        (ThresholdHittingPolicy.hitAfterStopping (S).process {dLower} τ)) ω +
      Aᶜ.indicator (increment (S).process fUpper τ
        (ThresholdHittingPolicy.hitAfterStopping (S).process {dUpper} τ)) ω := by
    funext ω
    by_cases h : ω ∈ A
    · simp only [selectedIncrement, indicator_of_mem h,
        indicator_of_notMem (show ω ∉ Aᶜ from fun hn => hn h), add_zero]
      dsimp only [increment, mark]
      simp only [CIRCycleOccupation.atStop_eq_integral]
      rw [waypoint_of_lower (S).process gamma beta dLower dUpper h]
    · simp only [selectedIncrement, indicator_of_notMem h,
        indicator_of_mem (show ω ∈ Aᶜ from h), zero_add]
      dsimp only [increment, mark]
      simp only [CIRCycleOccupation.atStop_eq_integral]
      rw [waypoint_of_not_lower (S).process gamma beta dLower dUpper h]
  rw [he]
  exact ⟨hL.1.add hU.1, (integral_add hL.1 hU.1).trans (congrArg₂ (· + ·) hL.2 hU.2)⟩

/-- The final return uses the original branch event in the waypoint past. -/
theorem return_mean (dLower dUpper : ℝ) (hdL : 0 < dLower) (hdU : 0 < dUpper)
    (fLower fUpper : ℝ → ℝ) (hfL : Continuous fLower) (hfU : Continuous fUpper)
    (hiL : Integrable fLower (GammaMeasure.law F)) (hiU : Integrable fUpper (GammaMeasure.law F)) :
    Integrable (selectedIncrement (S).process A fLower fUpper
      (waypointTime (S).process gamma beta dLower dUpper)
      (returnTime (S).process gamma z beta dLower dUpper)) μ ∧
    (∫ ω, selectedIncrement (S).process A fLower fUpper
      (waypointTime (S).process gamma beta dLower dUpper)
      (returnTime (S).process gamma z beta dLower dUpper) ω ∂μ) =
      μ.real A * greenReward F dLower z fLower + μ.real Aᶜ * greenReward F dUpper z fUpper := by
  have he := exit_stopping hS (S).continuous gamma beta
  have hs := waypoint_stopping hS (S).continuous gamma beta dLower dUpper
  have hm := waypoint_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb dLower dUpper hdL hdU
  have hf := hm.mono fun _ h => h.1
  have hA : MeasurableSet[hs.measurableSpace] A := he.measurableSpace_mono hs
    (exit_le_waypoint _ _ _ _ _) _ (lowerEvent_measurable hS (S).continuous gamma beta)
  have hL := CIRIntegrableRestartEvent.reward_on_event hBF hcont hnull F z hF hz
    hs hf hdL hz fLower hfL hiL hA (hm.mono fun _ h => h.2.1)
  have hU := CIRIntegrableRestartEvent.reward_on_event hBF hcont hnull F z hF hz
    hs hf hdU hz fUpper hfU hiU hA.compl (hm.mono fun _ h => h.2.2)
  exact ⟨hL.1.add hU.1, (integral_add hL.1 hU.1).trans (congrArg₂ (· + ·) hL.2 hU.2)⟩

/-- Full branch-selected reward, with no mean or L1 conclusion assumed.
The same theorem with all five rates replaced by their absolute values supplies
an integrable nonnegative variation bound for unfinished cycles. -/
theorem integrable_mean (dLower dUpper : ℝ) (hdL : 0 < dLower) (hdU : 0 < dUpper)
    (fM fL fU fLL fLU : ℝ → ℝ)
    (hfM : Continuous fM) (hfL : Continuous fL) (hfU : Continuous fU)
    (hfLL : Continuous fLL) (hfLU : Continuous fLU)
    (hiM : Integrable fM (GammaMeasure.law F)) (hiL : Integrable fL (GammaMeasure.law F))
    (hiU : Integrable fU (GammaMeasure.law F)) (hiLL : Integrable fLL (GammaMeasure.law F))
    (hiLU : Integrable fLU (GammaMeasure.law F)) :
    Integrable (reward (S).process gamma z beta dLower dUpper fM fL fU fLL fLU) μ ∧
    (∫ ω, reward (S).process gamma z beta dLower dUpper fM fL fU fLL fLU ω ∂μ) =
      greenReward F z beta fM - μ.real A * greenReward F gamma beta fM +
      (μ.real A * greenReward F gamma dLower fL + μ.real Aᶜ * greenReward F beta dUpper fU) +
      (μ.real A * greenReward F dLower z fLL + μ.real Aᶜ * greenReward F dUpper z fLU) := by
  have hM := CIRTwoSidedOccupation.integrable_mean hBF hcont hnull F gamma z beta hF hg hgz hzb fM hfM hiM
  have hW := waypoint_mean hBF hcont hnull F gamma z beta hF hg hgz hzb
    dLower dUpper hdL hdU fL fU hfL hfU hiL hiU
  have hR := return_mean hBF hcont hnull F gamma z beta hF hg hgz hzb
    dLower dUpper hdL hdU fLL fLU hfLL hfLU hiLL hiLU
  refine ⟨(hM.1.add hW.1).add hR.1, ?_⟩
  exact (integral_add (hM.1.add hW.1) hR.1).trans
    (congrArg₂ (· + ·) ((integral_add hM.1 hW.1).trans (congrArg₂ (· + ·) hM.2 hW.2)) hR.2)

end ItoPort.CIRBranchedCycleRewards
