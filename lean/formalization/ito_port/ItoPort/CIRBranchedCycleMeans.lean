import ItoPort.CIRBranchedCycleTimes
import ItoPort.CIRExitTrialReturnReward
import ItoPort.CIRTwoPointCycles
import ItoPort.CanonicalMirrorClock

/-! # Genuine means of the endpoint-branched CIR cycle

Endpoint-conditioned restart supplies both return increments in L1. The first
exit mean is recovered from the actual first-beta mean, so neither an exit-time
formula nor a cycle mean is a premise. The two S4 specializations allow gamma
above the nonmirror lower waypoint and beta below the mirror upper waypoint.
-/

noncomputable section
namespace ItoPort.CIRBranchedCycleMeans
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open CIRBranchedCycleTimes
open scoped NNReal ENNReal Topology Classical

/-- Starting a singleton search before its first hit does not change that hit. -/
theorem hitAfter_eq_first {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous (fun t => X t ω)) (b : ℝ) (τ : Ω → WithTop ℝ≥0)
    (hle : ∀ ω, τ ω ≤ hittingAfter X {b} 0 ω) :
    ThresholdHittingPolicy.hitAfterStopping X {b} τ = hittingAfter X {b} 0 := by
  funext ω
  cases ht : τ ω with
  | top =>
    have hh : hittingAfter X {b} 0 ω = ⊤ := top_le_iff.mp (ht ▸ hle ω)
    simp [ThresholdHittingPolicy.hitAfterStopping, ht, hh]
  | coe s =>
    rw [ThresholdHittingPolicy.hitAfterStopping_of_coe {b} ht]
    apply le_antisymm
    · cases hh : hittingAfter X {b} 0 ω with
      | top => exact le_top
      | coe t =>
        have hst : s ≤ t := WithTop.coe_le_coe.mp (by simpa only [ht, hh] using hle ω)
        exact hittingAfter_le_of_mem hst (ThresholdHittingPolicy.finite_hittingAfter_mem
          isClosed_singleton hX hh)
    · exact hittingAfter_mono X {b} bot_le ω

theorem greenMean_up {F x y : ℝ} (hF : 1 < F) (hx : 0 < x) (hxy : x ≤ y) :
    ActualCIRHittingMean.greenMean F x y = ContactArea.A F y - ContactArea.A F x := by
  rw [ActualCIRHittingMean.greenMean, ite_eq_left hxy]
  exact (ContactArea.A_sub_eq_upward hF hx (hx.trans_le hxy)).symm

theorem greenMean_down {F x y : ℝ} (hF : 1 < F) (hy : 0 < y) (hyx : y < x) :
    ActualCIRHittingMean.greenMean F x y =
      (ContactArea.E F x - ContactArea.E F y) - (ContactArea.A F x - ContactArea.A F y) := by
  have he : ActualCIRHittingMean.greenMean F y x + ActualCIRHittingMean.greenMean F x y =
      CycleNumerator.duration F y x := by
    rw [ActualCIRHittingMean.greenMean, ite_eq_left hyx.le,
      ActualCIRHittingMean.greenMean, ite_eq_right hyx.not_ge]
    unfold GreenPoisson.upward GreenPoisson.downward CycleNumerator.duration
    rw [← intervalIntegral.integral_add
      (GreenPoisson.upwardDensity_intervalIntegrable hF hy (hy.trans hyx))
      (GreenPoisson.downwardDensity_intervalIntegrable hF hy (hy.trans hyx))]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [GreenPoisson.upwardDensity, GreenPoisson.downwardDensity, GreenPoisson.flux]
    rw [← add_div]
    simp
  rw [greenMean_up hF hy hyx.le, ← ContactArea.E_sub_eq_duration hF hy (hy.trans hyx)] at he
  linarith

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
local notation "rt" => StoppingTimeFiniteMean.realTime
include hzb

/-- Actual waypoint increment, with correlated branch choice retained. -/
theorem waypoint_increment (dLower dUpper : ℝ) (hdL : 0 < dLower) (hdU : 0 < dUpper) :
    Integrable (fun ω => rt (waypointTime (S).process gamma beta dLower dUpper) ω - rt τ ω) μ ∧
    (∫ ω, rt (waypointTime (S).process gamma beta dLower dUpper) ω - rt τ ω ∂μ) =
      μ.real A * ActualCIRHittingMean.greenMean F gamma dLower +
        μ.real Aᶜ * ActualCIRHittingMean.greenMean F beta dUpper := by
  have ht := exit_stopping hS (S).continuous gamma beta
  have hf := (exit_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb).mono fun _ h => h.1
  have hA := lowerEvent_measurable hS (S).continuous gamma beta
  have hs := exit_state_on_branches hBF hcont hnull F gamma z beta hF hg hgz hzb
  have hL := CIRExitTrialReturnReward.return_duration_on_event hBF hcont hnull F z hF hz
    ht hf hg hdL hA (hs.mono fun _ h => h.1)
  have hU := CIRExitTrialReturnReward.return_duration_on_event hBF hcont hnull F z hF hz
    ht hf hb hdU hA.compl (hs.mono fun _ h => h.2)
  have he : (fun ω => rt (waypointTime (S).process gamma beta dLower dUpper) ω - rt τ ω) =
      fun ω => (A).indicator (fun ω => rt (ThresholdHittingPolicy.hitAfterStopping
        (S).process {dLower} τ) ω - rt τ ω) ω +
        Aᶜ.indicator (fun ω => rt (ThresholdHittingPolicy.hitAfterStopping
          (S).process {dUpper} τ) ω - rt τ ω) ω := by
    funext ω
    by_cases h : ω ∈ A
    · have hr : rt (waypointTime (S).process gamma beta dLower dUpper) ω =
          rt (ThresholdHittingPolicy.hitAfterStopping (S).process {dLower} τ) ω :=
        congrArg (fun t : WithTop ℝ≥0 => ((t.untopD 0 : ℝ≥0) : ℝ))
          (waypoint_of_lower (S).process gamma beta dLower dUpper h)
      rw [hr, indicator_of_mem h, indicator_of_notMem (show ω ∉ Aᶜ from fun hn => hn h), add_zero]
    · have hr : rt (waypointTime (S).process gamma beta dLower dUpper) ω =
          rt (ThresholdHittingPolicy.hitAfterStopping (S).process {dUpper} τ) ω :=
        congrArg (fun t : WithTop ℝ≥0 => ((t.untopD 0 : ℝ≥0) : ℝ))
          (waypoint_of_not_lower (S).process gamma beta dLower dUpper h)
      rw [hr, indicator_of_notMem h, indicator_of_mem (show ω ∈ Aᶜ from h), zero_add]
  rw [he]
  exact ⟨hL.1.add hU.1, by rw [integral_add hL.1 hU.1, hL.2, hU.2]⟩

/-- The final z-return uses the same endpoint event, now known at the waypoint. -/
theorem return_increment (dLower dUpper : ℝ) (hdL : 0 < dLower) (hdU : 0 < dUpper) :
    Integrable (fun ω => rt (returnTime (S).process gamma z beta dLower dUpper) ω -
      rt (waypointTime (S).process gamma beta dLower dUpper) ω) μ ∧
    (∫ ω, rt (returnTime (S).process gamma z beta dLower dUpper) ω -
      rt (waypointTime (S).process gamma beta dLower dUpper) ω ∂μ) =
      μ.real A * ActualCIRHittingMean.greenMean F dLower z +
        μ.real Aᶜ * ActualCIRHittingMean.greenMean F dUpper z := by
  have he := exit_stopping hS (S).continuous gamma beta
  have hs := waypoint_stopping hS (S).continuous gamma beta dLower dUpper
  have hm := waypoint_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb dLower dUpper hdL hdU
  have hf := hm.mono fun _ h => h.1
  have hA : MeasurableSet[hs.measurableSpace] A := he.measurableSpace_mono hs
    (exit_le_waypoint _ _ _ _ _) _ (lowerEvent_measurable hS (S).continuous gamma beta)
  have hL := CIRExitTrialReturnReward.return_duration_on_event hBF hcont hnull F z hF hz
    hs hf hdL hz hA (hm.mono fun _ h => h.2.1)
  have hU := CIRExitTrialReturnReward.return_duration_on_event hBF hcont hnull F z hF hz
    hs hf hdU hz hA.compl (hm.mono fun _ h => h.2.2)
  have heq : (fun ω => rt (returnTime (S).process gamma z beta dLower dUpper) ω -
      rt (waypointTime (S).process gamma beta dLower dUpper) ω) =
      fun ω => (A).indicator (fun ω => rt (returnTime (S).process gamma z beta dLower dUpper) ω -
        rt (waypointTime (S).process gamma beta dLower dUpper) ω) ω +
      Aᶜ.indicator (fun ω => rt (returnTime (S).process gamma z beta dLower dUpper) ω -
        rt (waypointTime (S).process gamma beta dLower dUpper) ω) ω := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h]
  refine ⟨(hL.1.add hU.1).congr (ae_of_all _ fun ω => congrFun heq.symm ω), ?_⟩
  rw [heq]
  exact (integral_add hL.1 hU.1).trans (congrArg₂ (· + ·) hL.2 hU.2)

theorem exit_integrable : Integrable (rt τ) μ := by
  have hm := (exit_stopping hS (S).continuous gamma beta).measurable.mono
    (exit_stopping hS (S).continuous gamma beta).measurableSpace_le le_rfl
  have hf : (∫⁻ ω, τ ω ∂μ) ≠ ⊤ := by
    rw [exit_eq_twoSided hBF hcont hnull F gamma z beta hF hg hgz hzb]
    exact CIRTwoSidedExit.time_finite_mean hBF hcont hnull F z hF hz gamma beta hb
  exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf

theorem exit_mean : (∫ ω, rt τ ω ∂μ) =
    ActualCIRHittingMean.greenMean F z beta - μ.real A * ActualCIRHittingMean.greenMean F gamma beta := by
  have hw := waypoint_increment hBF hcont hnull F gamma z beta hF hg hgz hzb beta beta hb hb
  have he : waypointTime (S).process gamma beta beta beta =
      ActualCIRHittingMean.firstHit hBF hcont hnull F z hF hz beta := by
    have hh : waypointTime (S).process gamma beta beta beta =
        ThresholdHittingPolicy.hitAfterStopping (S).process {beta} τ := by
      funext ω
      simp only [waypointTime, waypointFrom, piecewise_same]
      rfl
    rw [hh]
    apply hitAfter_eq_first (S).continuous beta τ
    intro ω
    rw [exit_eq_twoSided hBF hcont hnull F gamma z beta hF hg hgz hzb]
    exact CIRTwoSidedExit.time_le_firstHit hBF hcont hnull F z hF hz gamma beta ω
  have hm := ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F z hF hz beta hb
  have hw' := hw.2
  rw [he, integral_sub hm.2.1 (exit_integrable hBF hcont hnull F gamma z beta hF hg hgz hzb),
    hm.2.2, greenMean_up hF hb le_rfl, sub_self, mul_zero, add_zero] at hw'
  linarith

/-- Genuine L1 and the full branch-weighted Green duration, all on the original path. -/
theorem duration_mean (dLower dUpper : ℝ) (hdL : 0 < dLower) (hdU : 0 < dUpper) :
    Integrable (rt (returnTime (S).process gamma z beta dLower dUpper)) μ ∧
    (∫ ω, rt (returnTime (S).process gamma z beta dLower dUpper) ω ∂μ) =
      ActualCIRHittingMean.greenMean F z beta - μ.real A * ActualCIRHittingMean.greenMean F gamma beta +
      μ.real A * (ActualCIRHittingMean.greenMean F gamma dLower + ActualCIRHittingMean.greenMean F dLower z) +
      μ.real Aᶜ * (ActualCIRHittingMean.greenMean F beta dUpper + ActualCIRHittingMean.greenMean F dUpper z) := by
  have hE := exit_integrable hBF hcont hnull F gamma z beta hF hg hgz hzb
  have hW := waypoint_increment hBF hcont hnull F gamma z beta hF hg hgz hzb dLower dUpper hdL hdU
  have hR := return_increment hBF hcont hnull F gamma z beta hF hg hgz hzb dLower dUpper hdL hdU
  have he : rt (returnTime (S).process gamma z beta dLower dUpper) =
      fun ω => (rt τ ω + (rt (waypointTime (S).process gamma beta dLower dUpper) ω - rt τ ω)) +
        (rt (returnTime (S).process gamma z beta dLower dUpper) ω -
          rt (waypointTime (S).process gamma beta dLower dUpper) ω) := by
    funext ω
    ring
  refine ⟨((hE.add hW.1).add hR.1).congr (ae_of_all _ fun ω => congrFun he.symm ω), ?_⟩
  have hEW : Integrable (fun ω => rt τ ω +
      (rt (waypointTime (S).process gamma beta dLower dUpper) ω - rt τ ω)) μ := hE.add hW.1
  rw [he]
  dsimp only
  rw [integral_add hEW hR.1, integral_add hE hW.1,
    exit_mean hBF hcont hnull F gamma z beta hF hg hgz hzb, hW.2, hR.2]
  ring

/-- Nonmirror S4: gamma and a need not be ordered. -/
theorem nonmirror_mean (a : ℝ) (ha : 0 < a) (haz : a < z) :
    Integrable (rt (returnTime (S).process gamma z beta z a)) μ ∧
    (∫ ω, rt (returnTime (S).process gamma z beta z a) ω ∂μ) =
      CanonicalEntryClock.entryJump F gamma a z beta := by
  have hm := duration_mean hBF hcont hnull F gamma z beta hF hg hgz hzb z a hz ha
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [lower_probability hBF hcont hnull F gamma z beta hF hg hgz hzb,
    upper_probability hBF hcont hnull F gamma z beta hF hg hgz hzb,
    greenMean_up hF hz hzb.le, greenMean_up hF hg (hgz.trans hzb).le,
    greenMean_up hF hg hgz.le, greenMean_up hF hz le_rfl,
    greenMean_down hF ha (haz.trans hzb), greenMean_up hF ha haz.le]
  have hd := CanonicalEntryClock.scale_difference_pos hF hg (hgz.trans hzb)
  unfold CanonicalEntryClock.entryJump CanonicalEntryClock.coefficient
  field_simp [hd.ne']
  ring

/-- Mirror S4: b and beta need not be ordered. -/
theorem mirror_mean (b : ℝ) (hzb' : z < b) :
    Integrable (rt (returnTime (S).process gamma z beta b z)) μ ∧
    (∫ ω, rt (returnTime (S).process gamma z beta b z) ω ∂μ) =
      CanonicalMirrorClock.entryJump F gamma z b beta := by
  have hm := duration_mean hBF hcont hnull F gamma z beta hF hg hgz hzb b z (lt_trans hz hzb') hz
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [lower_probability hBF hcont hnull F gamma z beta hF hg hgz hzb,
    upper_probability hBF hcont hnull F gamma z beta hF hg hgz hzb,
    greenMean_up hF hz hzb.le, greenMean_up hF hg (hgz.trans hzb).le,
    greenMean_up hF hg (hgz.trans hzb').le, greenMean_down hF hz hzb',
    greenMean_down hF hz hzb, greenMean_up hF hz le_rfl,
    CanonicalMirrorClock.entryJump, ite_eq_left hg]
  have hd := CanonicalEntryClock.scale_difference_pos hF hg (hgz.trans hzb)
  field_simp [hd.ne']
  ring

end ItoPort.CIRBranchedCycleMeans
