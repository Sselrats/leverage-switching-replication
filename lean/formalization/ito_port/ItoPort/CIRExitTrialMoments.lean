import ItoPort.CIRExitTrialMarks
import ItoPort.CIRTwoSidedExit
import ItoPort.GeometricTrialReward

/-!
# Actual success probability and geometric moments of CIR exit trials

The trial's literal closed-endpoint hit is identified with the actual
open-interval exit. Its success probability is therefore the proved scale
ratio. The geometric count laws are then instantiated with the actual iid
marked trials, rather than used as a premise about the policy.
-/

noncomputable section
namespace ItoPort.CIRExitTrialMoments
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open CIRExitTrialCycles CIRExitTrialMarks
open scoped NNReal ENNReal Topology BoundedContinuousFunction

/-- Continuous paths started in the interval have the same literal first
hit of its endpoints and first exit from its interior, even at infinity. -/
theorem boundary_hit_eq_exit {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous (fun t => X t ω)) {gamma beta : ℝ} (ω : Ω)
    (hinit : X 0 ω ∈ Ioo gamma beta) :
    hittingAfter X {gamma,beta} 0 ω = CIRExitTimes.exitTime gamma beta X ω := by
  apply le_antisymm
  · cases ht : CIRExitTimes.exitTime gamma beta X ω with
    | top => exact le_top
    | coe t =>
      apply hittingAfter_le_of_mem bot_le
      simpa only [mem_insert_iff,mem_singleton_iff] using
        CIRExitTimes.finite_exit_boundary hX hinit ht
  · apply hittingAfter_apply_anti X 0 ω
    intro y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    change y ≤ gamma ∨ beta ≤ y
    rcases hy with hy | hy
    · exact Or.inl hy.le
    · exact Or.inr hy.ge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F gamma zeta beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
  (hgz : gamma < zeta) (hzb : zeta < beta)

local notation "hz" => lt_trans hg hgz
local notation "S" => ActualCIRControl.solution hBF hcont hnull F zeta hF hz
local notation "hS" => ActualCIRControl.solution_adapted hBF hcont hnull F zeta hF hz
include hzb

/-- Trial zero uses exactly the actual two-sided CIR exit. -/
theorem first_exit_eq : exits (S).process gamma zeta beta 0 =
    CIRTwoSidedExit.time hBF hcont hnull F zeta hF hz gamma beta := by
  funext ω
  rw [exits,starts_zero]
  simp only [ThresholdHittingPolicy.hitAfterStopping,WithTop.coe_ne_top,ite_false,WithTop.untopD_coe]
  exact boundary_hit_eq_exit (S).continuous ω (by rw [(S).initial]; exact ⟨hgz,hzb⟩)

/-- The complementary lower-endpoint probability of the actual exit. -/
theorem lower_probability :
    μ.real {ω | CIRTwoSidedExit.terminal hBF hcont hnull F zeta hF hz gamma beta ω = gamma} =
      (ContactArea.E F beta - ContactArea.E F zeta) /
        (ContactArea.E F beta - ContactArea.E F gamma) := by
  let U := {ω | CIRTwoSidedExit.terminal hBF hcont hnull F zeta hF hz gamma beta ω = beta}
  have hU : MeasurableSet U :=
    (CIRTwoSidedExit.terminal_measurable hBF hcont hnull F zeta hF hz gamma beta)
      (measurableSet_singleton beta)
  have he : {ω | CIRTwoSidedExit.terminal hBF hcont hnull F zeta hF hz gamma beta ω = gamma} =ᵐ[μ]
      Uᶜ := by
    filter_upwards [CIRTwoSidedExit.terminal_boundary hBF hcont hnull F zeta hF hz hgz hzb]
      with ω hω
    rcases hω with hγ | hβ
    · simp [U,hγ,(hgz.trans hzb).ne]
    · simp [U,hβ,(hgz.trans hzb).ne']
  have hp := congrArg ENNReal.toReal (measure_congr he)
  change μ.real {ω | CIRTwoSidedExit.terminal hBF hcont hnull F zeta hF hz gamma beta ω = gamma} =
    μ.real Uᶜ at hp
  rw [hp,probReal_compl_eq_one_sub hU]
  have hu := CIRTwoSidedExit.upper_probability hBF hcont hnull F zeta hF hz hg hgz hzb
  change μ.real U = _ at hu
  rw [hu]
  have hbg := CanonicalEntryClock.scale_difference_pos hF hg (hgz.trans hzb)
  field_simp [hbg.ne']
  ring

/-- The success flag's actual probability, for the same joint trial marks. -/
theorem success_probability (f : CIRFeller.State →ᵇ ℝ) :
    (GeometricTrialReward.successProbability μ (mark (S).process f gamma zeta beta) Prod.fst).toReal =
      (ContactArea.E F zeta - ContactArea.E F gamma) /
        (ContactArea.E F beta - ContactArea.E F gamma) := by
  rw [←CIRTwoSidedExit.upper_probability hBF hcont hnull F zeta hF hz hg hgz hzb]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [(exits_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb 0).mono
    (fun _ h => h.1)] with ω hω
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hω
  have he : CIRTwoSidedExit.time hBF hcont hnull F zeta hF hz gamma beta ω = (t : WithTop ℝ≥0) := by
    rw [←first_exit_eq hBF hcont hnull F gamma zeta beta hF hg hgz hzb]
    exact ht.symm
  simp only [mark,success,decide_eq_true_eq,stoppedValue,←ht,WithTop.untopA,
    WithTop.untopD_coe,CIRTwoSidedExit.terminal,he]

/-- Both success and failure have strictly positive probability. -/
theorem success_probability_mem (f : CIRFeller.State →ᵇ ℝ) :
    GeometricTrialReward.successProbability μ (mark (S).process f gamma zeta beta) Prod.fst ∈ Ioo 0 1 := by
  have hzg := CanonicalEntryClock.scale_difference_pos hF hg hgz
  have hbg := CanonicalEntryClock.scale_difference_pos hF hg (hgz.trans hzb)
  have hbz := CanonicalEntryClock.scale_difference_pos hF hz hzb
  have he := success_probability hBF hcont hnull F gamma zeta beta hF hg hgz hzb f
  have hp : 0 < (GeometricTrialReward.successProbability μ
      (mark (S).process f gamma zeta beta) Prod.fst).toReal := by rw [he]; positivity
  refine ⟨(ENNReal.toReal_pos_iff.mp hp).1,?_⟩
  apply (ENNReal.toReal_lt_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (GeometricTrialReward.successProbability_le_one _ _))
    ENNReal.one_ne_top).mp
  rw [he,ENNReal.toReal_one]
  exact (div_lt_one hbg).mpr (by linarith)

/-- The actual trial family reaches a first upper exit in finitely many trials a.e. -/
theorem first_success_ae (f : CIRFeller.State →ᵇ ℝ) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ,
      (∀ i<N, (mark (S).process f gamma zeta beta i ω).1=false) ∧
      (mark (S).process f gamma zeta beta N ω).1=true := by
  apply GeometricTrialReward.first_success_ae
    (fun n => (mark_measurable hS (S).continuous (S).positive f gamma zeta beta n).mono
      (starts_stopping hS (S).continuous gamma zeta beta (n+1)).measurableSpace_le le_rfl)
    (marks_iIndepFun hBF hcont hnull F gamma zeta beta hF hg hgz hzb f)
    (marks_identDistrib hBF hcont hnull F gamma zeta beta hF hg hgz hzb f)
    measurable_fst
  exact (success_probability_mem hBF hcont hnull F gamma zeta beta hF hg hgz hzb f).1

/-- Genuine geometric failure-count integrability and the explicit scale ratio. -/
theorem failure_count_integrable_and_integral (f : CIRFeller.State →ᵇ ℝ) :
    Integrable (fun ω => (GeometricTrialReward.failureCount
      (mark (S).process f gamma zeta beta) Prod.fst ω).toReal) μ ∧
    (∫ ω, (GeometricTrialReward.failureCount (mark (S).process f gamma zeta beta) Prod.fst ω).toReal ∂μ) =
      (ContactArea.E F beta - ContactArea.E F zeta) /
        (ContactArea.E F zeta - ContactArea.E F gamma) := by
  obtain ⟨hi,he⟩ := GeometricTrialReward.failureCount_integrable_and_integral
    (fun n => (mark_measurable hS (S).continuous (S).positive f gamma zeta beta n).mono
      (starts_stopping hS (S).continuous gamma zeta beta (n+1)).measurableSpace_le le_rfl)
    (marks_iIndepFun hBF hcont hnull F gamma zeta beta hF hg hgz hzb f)
    (marks_identDistrib hBF hcont hnull F gamma zeta beta hF hg hgz hzb f)
    measurable_fst (success_probability_mem hBF hcont hnull F gamma zeta beta hF hg hgz hzb f).1
  refine ⟨hi,he.trans ?_⟩
  rw [success_probability hBF hcont hnull F gamma zeta beta hF hg hgz hzb f]
  have hzg := CanonicalEntryClock.scale_difference_pos hF hg hgz
  have hbg := CanonicalEntryClock.scale_difference_pos hF hg (hgz.trans hzb)
  field_simp [hzg.ne',hbg.ne']
  ring

end ItoPort.CIRExitTrialMoments
