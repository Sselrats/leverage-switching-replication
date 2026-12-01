import ItoPort.CIRExitTrialMoments
import ItoPort.CIRCanonicalHittingMean

/-!
# Actual return rewards of binary CIR exit trials

Stopped-event restart supplies the mean of the literal return duration on
an endpoint event. This preserves the dependence between the success flag
and its own return reward; success returns are omitted only by the event
indicator, not by an independence assumption.
-/

noncomputable section
namespace ItoPort.CIRExitTrialReturnReward
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open CIRExitTrialCycles CIRExitTrialMarks
open scoped NNReal ENNReal Topology BoundedContinuousFunction

/-- A path observable, with the usual zero representative on infinite hits. -/
def hitTime (b : ℝ) (Y : ℝ≥0 → ℝ) : ℝ :=
  ((hittingAfter (fun t (_ : Unit) => Y t) {b} 0 ()).untopD 0 : ℝ≥0)

/-- Subtracting two finite actual times gives the shifted path's first-hit duration. -/
theorem duration_eq_shift_hit {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous (fun t => X t ω)) (τ : Ω → WithTop ℝ≥0)
    (b : ℝ) (ω : Ω) (hτ : τ ω ≠ ⊤)
    (hρ : ThresholdHittingPolicy.hitAfterStopping X {b} τ ω ≠ ⊤) :
    StoppingTimeFiniteMean.realTime (ThresholdHittingPolicy.hitAfterStopping X {b} τ) ω -
        StoppingTimeFiniteMean.realTime τ ω =
      hitTime b (fun t => X (BrownianStoppingRestartAE.finiteTime τ ω+t) ω) := by
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hτ
  have he := ThresholdCycleShift.hittingAfter_shift hX (fun _ => s)
    (A := {b}) isClosed_singleton 0 ω
  simp only [add_zero] at he
  let H := hittingAfter (ThresholdCycleShift.shift X (fun _ => s)) {b} 0 ω
  have hh : H ≠ ⊤ := by
    intro hh
    have hf := ThresholdHittingPolicy.hitAfterStopping_of_coe (X := X) {b} hs.symm
    rw [hf,he] at hρ
    exact hρ (by change (s : WithTop ℝ≥0)+H=⊤; rw [hh,add_top])
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hh
  have hr : ThresholdHittingPolicy.hitAfterStopping X {b} τ ω = ((s+t : ℝ≥0) : WithTop ℝ≥0) := by
    rw [ThresholdHittingPolicy.hitAfterStopping_of_coe {b} hs.symm,he]
    change (s : WithTop ℝ≥0)+H = _
    rw [←ht,WithTop.coe_add]
  have hv : hitTime b (fun t => X (BrownianStoppingRestartAE.finiteTime τ ω+t) ω) = (t : ℝ) := by
    unfold hitTime BrownianStoppingRestartAE.finiteTime
    rw [←hs,WithTop.untopD_coe]
    change ((H.untopD 0 : ℝ≥0) : ℝ) = _
    rw [←ht,WithTop.untopD_coe]
  rw [hv]
  unfold StoppingTimeFiniteMean.realTime
  rw [hr,←hs,WithTop.untopD_coe,WithTop.untopD_coe,NNReal.coe_add]
  ring

section Restart
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- Genuine conditional return-duration integrability and its Green mean.
Only the endpoint event, not the entire stopped state, is fixed. -/
theorem return_duration_on_event {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a b : ℝ} (ha : 0<a) (hb : 0<b)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hhit : ∀ᵐ ω ∂μ, ω∈A → (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω=a) :
    Integrable (A.indicator (fun ω =>
      StoppingTimeFiniteMean.realTime (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω-
      StoppingTimeFiniteMean.realTime τ ω)) μ ∧
    (∫ ω, A.indicator (fun ω =>
      StoppingTimeFiniteMean.realTime (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω-
      StoppingTimeFiniteMean.realTime τ ω) ω ∂μ) =
      μ.real A * ActualCIRHittingMean.greenMean F a b := by
  have hm : Measurable (fun w => hitTime b (CIRLampertiFunctional.pathMap F a hF ha w)) := by
    exact StoppingTimeFiniteMean.measurable_realTime
      (CIRRegenerativeTimes.canonicalHit_measurable F a hF ha b)
  have hi := CIRCanonicalHittingMean.finite_mean F a hF ha b hb
  have he := CIRStoppingRestartEvent.expected_functional_on_event hBF hcont hnull F x hF hx
    hτ hfinite ha hA hhit hm hi.1
  have hreturn := hitAfter_finite_on_hit hBF hcont hnull F x hF hx hτ hfinite ha b hb
  have hEq : A.indicator (fun ω =>
      StoppingTimeFiniteMean.realTime (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω-
      StoppingTimeFiniteMean.realTime τ ω) =ᵐ[μ]
      A.indicator (fun ω => hitTime b (fun t => (S).process
        (BrownianStoppingRestartAE.finiteTime τ ω+t) ω)) := by
    filter_upwards [hfinite,hreturn,hhit] with ω hf hr hh
    by_cases hω : ω∈A
    · simp only [indicator_of_mem hω]
      exact duration_eq_shift_hit (S).continuous τ b ω hf (hr (hh hω))
    · simp only [indicator_of_notMem hω]
  refine ⟨he.1.congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq,he.2]
  exact congrArg (μ.real A * ·) hi.2

end Restart

section Actual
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
local notation "ε" => exits (CIRConstructedProcess.Solution.process S) gamma zeta beta 0
local notation "ρ" => starts (CIRConstructedProcess.Solution.process S) gamma zeta beta 1
include hzb

/-- The actual return part of every completed trial has nonnegative duration. -/
theorem return_duration_nonneg (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ (mark (S).process f gamma zeta beta n ω).2.1 := by
  filter_upwards [exits_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb n,
    starts_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb (n+1)] with ω he hr
  obtain ⟨e,heq⟩ := WithTop.ne_top_iff_exists.mp he.1
  obtain ⟨r,hrq⟩ := WithTop.ne_top_iff_exists.mp hr.1
  have her := exit_le_next_start (S).process gamma zeta beta n ω
  rw [←heq,←hrq] at her
  have her' : (e:ℝ)≤(r:ℝ) := NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp her)
  change 0 ≤ StoppingTimeFiniteMean.realTime (starts (S).process gamma zeta beta (n+1)) ω-
    StoppingTimeFiniteMean.realTime (exits (S).process gamma zeta beta n) ω
  simp only [StoppingTimeFiniteMean.realTime,←heq,←hrq,WithTop.untopD_coe]
  exact sub_nonneg.mpr her'

/-- One failed return has its actual endpoint probability times the upward Green mean. -/
theorem failed_duration_integrable_and_integral (f : CIRFeller.State →ᵇ ℝ) :
    Integrable (fun ω => if (mark (S).process f gamma zeta beta 0 ω).1=false then
      (mark (S).process f gamma zeta beta 0 ω).2.1 else 0) μ ∧
    (∫ ω, if (mark (S).process f gamma zeta beta 0 ω).1=false then
      (mark (S).process f gamma zeta beta 0 ω).2.1 else 0 ∂μ) =
      ((ContactArea.E F beta-ContactArea.E F zeta)/(ContactArea.E F beta-ContactArea.E F gamma))*
        ActualCIRHittingMean.greenMean F gamma zeta := by
  let A := {ω | stoppedValue (S).process ε ω=gamma}
  have he := exits_stopping hS (S).continuous gamma zeta beta 0
  have hfinite := (exits_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb 0).mono
    (fun _ h => h.1)
  have hA : MeasurableSet[he.measurableSpace] A :=
    (measurable_stoppedValue ((hS).isStronglyProgressive_of_continuous (S).continuous) he)
      (measurableSet_singleton gamma)
  have hval : ∀ᵐ ω ∂μ, stoppedValue (S).process ε ω =
      (S).process (BrownianStoppingRestartAE.finiteTime ε ω) ω := by
    filter_upwards [hfinite] with ω hω
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hω
    simp only [stoppedValue,BrownianStoppingRestartAE.finiteTime,←ht,
      WithTop.untopA,WithTop.untopD_coe]
  have hm := return_duration_on_event hBF hcont hnull F zeta hF hz he hfinite hg hz hA
    (hval.mono (fun _ h hm => h.symm.trans hm))
  have hp : μ.real A =
      (ContactArea.E F beta-ContactArea.E F zeta)/(ContactArea.E F beta-ContactArea.E F gamma) := by
    have heq := CIRExitTrialMoments.first_exit_eq hBF hcont hnull F gamma zeta beta hF hg hgz hzb
    have hAE : A =ᵐ[μ] {ω | CIRTwoSidedExit.terminal hBF hcont hnull F zeta hF hz gamma beta ω=gamma} := by
      filter_upwards [hval] with ω hω
      apply propext
      change (stoppedValue (S).process ε ω=gamma) ↔ _
      rw [hω]
      simp only [heq,BrownianStoppingRestartAE.finiteTime,CIRTwoSidedExit.terminal]
    exact (congrArg ENNReal.toReal (measure_congr hAE)).trans
      (CIRExitTrialMoments.lower_probability hBF hcont hnull F gamma zeta beta hF hg hgz hzb)
  have hEq : (fun ω => if (mark (S).process f gamma zeta beta 0 ω).1=false then
      (mark (S).process f gamma zeta beta 0 ω).2.1 else 0) =ᵐ[μ]
      A.indicator (fun ω => StoppingTimeFiniteMean.realTime ρ ω-StoppingTimeFiniteMean.realTime ε ω) := by
    filter_upwards [exits_finite_state hBF hcont hnull F gamma zeta beta hF hg hgz hzb 0,hval]
      with ω hω hv
    rcases hω.2 with hγ | hβ
    · have hmem : ω∈A := hv.trans hγ
      have hs : success (S).process beta ε ω=false := by
        simp only [success,hv,hγ,decide_eq_false_iff_not]
        exact (hgz.trans hzb).ne
      simp only [mark,hs,ite_true,indicator_of_mem hmem,CIRRegenerativeMarks.mark]
    · have hmem : ω∉A := by simpa only [A,mem_ofPred_eq,hv,hβ] using (hgz.trans hzb).ne'
      have hs : success (S).process beta ε ω=true := by
        simp only [success,hv,hβ,decide_true]
      simp only [mark,hs,Bool.true_eq_false,ite_false,indicator_of_notMem hmem]
  refine ⟨hm.1.congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq]
  exact hm.2.trans (congrArg (· * ActualCIRHittingMean.greenMean F gamma zeta) hp)

/-- The actual geometric sum of failed return durations before the first success. -/
def accumulatedReturn {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (f : CIRFeller.State →ᵇ ℝ)
    (gamma zeta beta : ℝ) : Ω → ℝ≥0∞ :=
  GeometricTrialReward.totalReward (mark X f gamma zeta beta) Prod.fst
    (fun z => ENNReal.ofReal z.2.1)

/-- Integrability and the explicit mean of all failed return durations.
The same marked iid trials supply both the stopping rule and the rewards. -/
theorem accumulatedReturn_integrable_and_integral (f : CIRFeller.State →ᵇ ℝ) :
    Integrable (fun ω => (accumulatedReturn (S).process f gamma zeta beta ω).toReal) μ ∧
    (∫ ω, (accumulatedReturn (S).process f gamma zeta beta ω).toReal ∂μ) =
      ((ContactArea.E F beta-ContactArea.E F zeta)/(ContactArea.E F zeta-ContactArea.E F gamma))*
        ActualCIRHittingMean.greenMean F gamma zeta := by
  let X := mark (S).process f gamma zeta beta
  let V : Mark → ℝ≥0∞ := fun z => ENNReal.ofReal z.2.1
  have hX : ∀ n, Measurable (X n) := fun n =>
    (mark_measurable hS (S).continuous (S).positive f gamma zeta beta n).mono
      (starts_stopping hS (S).continuous gamma zeta beta (n+1)).measurableSpace_le le_rfl
  have hV : Measurable V := measurable_fst.comp measurable_snd |>.ennreal_ofReal
  have hm := failed_duration_integrable_and_integral hBF hcont hnull F gamma zeta beta hF hg hgz hzb f
  have hn : ∀ᵐ ω ∂μ, 0 ≤ if (X 0 ω).1=false then (X 0 ω).2.1 else 0 := by
    filter_upwards [return_duration_nonneg hBF hcont hnull F gamma zeta beta hF hg hgz hzb f 0]
      with ω hω
    split_ifs <;> linarith
  have hE : (fun ω => GeometricTrialReward.failedReward Prod.fst V (X 0 ω)) =
      fun ω => ENNReal.ofReal (if (X 0 ω).1=false then (X 0 ω).2.1 else 0) := by
    funext ω
    simp only [GeometricTrialReward.failedReward,V]
    split_ifs <;> simp
  have hvfinite : (∫⁻ ω, GeometricTrialReward.failedReward Prod.fst V (X 0 ω) ∂μ) ≠ ⊤ := by
    rw [hE]
    exact (lintegral_ofReal_ne_top_iff_integrable hm.1.aestronglyMeasurable hn).mpr hm.1
  have he := GeometricTrialReward.totalReward_integrable_and_integral hX
    (marks_iIndepFun hBF hcont hnull F gamma zeta beta hF hg hgz hzb f)
    (marks_identDistrib hBF hcont hnull F gamma zeta beta hF hg hgz hzb f)
    measurable_fst hV
    (CIRExitTrialMoments.success_probability_mem hBF hcont hnull F gamma zeta beta hF hg hgz hzb f).1
    hvfinite
  refine ⟨he.1,he.2.trans ?_⟩
  have heReal : (fun ω => (GeometricTrialReward.failedReward Prod.fst V (X 0 ω)).toReal) =ᵐ[μ]
      fun ω => if (X 0 ω).1=false then (X 0 ω).2.1 else 0 := by
    filter_upwards [hn] with ω hω
    rw [congrFun hE ω]
    exact ENNReal.toReal_ofReal hω
  rw [integral_congr_ae heReal,hm.2,
    CIRExitTrialMoments.success_probability hBF hcont hnull F gamma zeta beta hF hg hgz hzb f]
  have hbg := CanonicalEntryClock.scale_difference_pos hF hg (hgz.trans hzb)
  have hzg := CanonicalEntryClock.scale_difference_pos hF hg hgz
  field_simp [hbg.ne',hzg.ne']

end Actual
end ItoPort.CIRExitTrialReturnReward
