import ItoPort.FourThresholdTrialPath
import ItoPort.CIRExitTrialMoments

/-! # The actual four-policy failure count has its geometric trial law

The count is a finite sum over the actual policy's interventions up to the
first upper hit. It is identified with the separately proved iid trial
failure count, rather than defined by that random variable. The first
upper hit and the successful trial endpoint are also identified pathwise.
-/
set_option quotPrecheck false
noncomputable section
namespace ItoPort.FourThresholdFailureCount
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open CIRExitTrialCycles CIRExitTrialMarks
open scoped NNReal ENNReal Topology BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F gamma a zeta beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
  (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)

local notation "hz" => lt_trans hg (hga.trans haz)
local notation "S" => ActualCIRControl.solution hBF hcont hnull F zeta hF hz
local notation "H" => hittingAfter (S).process {beta} 0
local notation "τ" => FourThresholdPolicy.times (S).process gamma a zeta beta (fun _ => 1)
local notation "G" => GeometricTrialReward.failureCount
  (mark (S).process (0 : CIRFeller.State →ᵇ ℝ) gamma zeta beta) Prod.fst

include hzb

/-- Literal interventions and literal high-entry count are identified with the
actual first-success trial index on one common full-measure event. -/
theorem actual_counts_eq_geometric : ∀ᵐ ω ∂μ,
    (SwitchingCount.count τ ((H ω).untopD 0) ω : ℝ) = 1+2*(G ω).toReal ∧
    (FourThresholdTrialPath.failureCount (S).process gamma a zeta beta
      ((H ω).untopD 0) ω : ℝ) = (G ω).toReal := by
  filter_upwards [all_finite_states hBF hcont hnull F gamma zeta beta hF hg
      (hga.trans haz) hzb,
    CIRExitTrialMoments.first_success_ae hBF hcont hnull F gamma zeta beta hF hg
      (hga.trans haz) hzb (0 : CIRFeller.State →ᵇ ℝ)] with ω hstates hfirst
  obtain ⟨n,hfail,hsuccess⟩ := hfirst
  have hf : FourThresholdTrialPath.FailuresBefore (S).process gamma zeta beta n ω := by
    intro k hk
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (hstates k).2.1
    have hstate := (hstates k).2.2
    simp only [BrownianStoppingRestartAE.finiteTime,←hs,WithTop.untopD_coe] at hstate
    have hflag := hfail k hk
    simp only [mark,success,stoppedValue,←hs,WithTop.untopA,WithTop.untopD_coe,decide_eq_false_iff_not] at hflag
    exact ⟨s,hs.symm,hstate.resolve_right hflag⟩
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (hstates n).2.1
  have hβ : (S).process s ω = beta := by
    simpa only [mark,success,stoppedValue,←hs,WithTop.untopA,WithTop.untopD_coe,decide_eq_true_eq] using hsuccess
  have hH := FourThresholdTrialPath.first_upper_eq_success gamma a zeta beta hga haz hzb
    (S).continuous (by rw [(S).initial]; exact ⟨(hga.trans haz).le,hzb.le⟩) hf hs.symm hβ
  have hcount := (FourThresholdTrialPath.successful_trial_count gamma a zeta beta
    hga haz hzb (S).continuous hf hs.symm hβ).1
  have hentries := FourThresholdTrialPath.failureCount_at_success gamma a zeta beta
    hga haz hzb (S).continuous hf hs.symm hβ
  have hG := GeometricTrialReward.failureCount_eq_firstSuccess
    (mark (S).process (0 : CIRFeller.State →ᵇ ℝ) gamma zeta beta) Prod.fst ω n hfail hsuccess
  rw [hH,WithTop.untopD_coe,hcount,hentries,hG]
  simp only [ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact ⟨by ring,trivial⟩

/-- Expected number of actual lower-exit/high-entry transitions before beta. -/
theorem failure_count_integrable_and_integral :
    Integrable (fun ω => (FourThresholdTrialPath.failureCount (S).process gamma a zeta beta
      ((H ω).untopD 0) ω : ℝ)) μ ∧
    (∫ ω, (FourThresholdTrialPath.failureCount (S).process gamma a zeta beta
      ((H ω).untopD 0) ω : ℝ) ∂μ) =
      (ContactArea.E F beta-ContactArea.E F zeta)/(ContactArea.E F zeta-ContactArea.E F gamma) := by
  obtain ⟨hi,he⟩ := CIRExitTrialMoments.failure_count_integrable_and_integral
    hBF hcont hnull F gamma zeta beta hF hg (hga.trans haz) hzb (0 : CIRFeller.State →ᵇ ℝ)
  have heq := (actual_counts_eq_geometric hBF hcont hnull F gamma a zeta beta hF hg hga haz hzb).mono
    fun _ h => h.2
  exact ⟨hi.congr (Filter.EventuallyEq.symm heq),(integral_congr_ae heq).trans he⟩

/-- The actual middle-start intervention count is one success plus two
switches for each actual failed trial. -/
theorem intervention_count_integrable_and_integral :
    Integrable (fun ω => (SwitchingCount.count τ ((H ω).untopD 0) ω : ℝ)) μ ∧
    (∫ ω, (SwitchingCount.count τ ((H ω).untopD 0) ω : ℝ) ∂μ) =
      1+2*((ContactArea.E F beta-ContactArea.E F zeta)/(ContactArea.E F zeta-ContactArea.E F gamma)) := by
  obtain ⟨hi,he⟩ := CIRExitTrialMoments.failure_count_integrable_and_integral
    hBF hcont hnull F gamma zeta beta hF hg (hga.trans haz) hzb (0 : CIRFeller.State →ᵇ ℝ)
  have heq := (actual_counts_eq_geometric hBF hcont hnull F gamma a zeta beta hF hg hga haz hzb).mono
    fun _ h => h.1
  have hc : Integrable (fun ω => 1+2*(G ω).toReal) μ :=
    (integrable_const 1).add (hi.const_mul 2)
  refine ⟨hc.congr (Filter.EventuallyEq.symm heq),?_⟩
  rw [integral_congr_ae heq,integral_add (integrable_const 1) (hi.const_mul 2),
    integral_const_mul,he]
  simp

end ItoPort.FourThresholdFailureCount
