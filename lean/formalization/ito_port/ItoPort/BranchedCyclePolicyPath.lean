import ItoPort.RelaxedFourThresholdCyclePath
import ItoPort.CIRBranchedCycleTimes

/-! Actual middle-start weak-order policies and their endpoint-branched first
cycles. The raw branch clock is identified with actual intervention indices,
labels and counts. Finite-return hypotheses here are pathwise and are supplied
almost surely by the separate CIR hitting-time producer. -/
noncomputable section
namespace ItoPort.BranchedCyclePolicyPath
open MeasureTheory Set
open FourThresholdPolicy
open scoped NNReal

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

section Policy
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The literal policy starts in the middle label, with no charged artificial
initialization. Its first cycle is exactly the supplement's excursion. -/
def middlePolicy (gamma a z beta : ℝ) (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) :
    CIRSwitchingControl.Policy (μ:=μ) 𝓕 (1 : Fin 3) where
  times := times X gamma a z beta (fun _=>1)
  labels := labels X gamma a z beta (fun _=>1)
  initial_time := times_zero gamma a z beta _
  initial_label := fun _=>rfl
  stopping := fun n _=>times_isStoppingTime gamma a z beta _ hX hcont measurable_const n
  label_measurable := fun n _=>labels_measurable_at gamma a z beta _ hX hcont measurable_const n
  ordered := ae_of_all μ (fun ω _ _ hnm=>times_mono gamma a z beta _ ω (Nat.add_le_add_right hnm 1))
  no_accumulation := ae_of_all μ (RelaxedFourThresholdPolicy.noAccumulation
    gamma a z beta _ hgz haz hzb hcont)
  changes_label := by
    apply ae_of_all
    intro ω n hn
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hn.ne
    exact (RelaxedFourThresholdPolicy.switch_transition gamma a z beta _ hgz hzb hcont ht.symm).changes

@[simp] theorem middlePolicy_process (gamma a z beta : ℝ)
    (hgz : gamma<z) (haz : a<z) (hzb : z<beta)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t=>X t ω)) :
    (middlePolicy (μ:=μ) gamma a z beta hgz haz hzb X hX hcont).process =
      process X gamma a z beta (fun _=>1) := rfl
end Policy

/-- Actual recursion supplies strict holding geometry from a genuine middle
entry state; there is no holding-domain premise. -/
theorem holding (gamma a z beta : ℝ) (hgz : gamma<z) (haz : a<z) (hzb : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} (hinit : X 0 ω=z) (t : ℝ≥0) :
    ContinuationOpen gamma a z beta (process X gamma a z beta (fun _=>1) t ω) (X t ω) := by
  apply RelaxedFourThresholdPolicy.occupied_region gamma a z beta (fun _=>1)
    hgz haz hzb hcont ?_ t
  rw [hinit]
  exact ⟨by simp,fun _=>⟨hgz.le,hzb.le⟩,by simp⟩

private theorem hit_congr (A : Set ℝ) {S T : Ω→WithTop ℝ≥0} {ω : Ω} (h : S ω=T ω) :
    ThresholdHittingPolicy.hitAfterStopping X A S ω = ThresholdHittingPolicy.hitAfterStopping X A T ω := by
  simp only [ThresholdHittingPolicy.hitAfterStopping,h]

theorem lowerEvent_iff (gamma beta : ℝ) {ω : Ω} {s : ℝ≥0}
    (hs : CIRBranchedCycleTimes.exitTime X gamma beta ω=(s:WithTop ℝ≥0)) :
    ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta ↔ X s ω=gamma := by
  change stoppedValue X (CIRBranchedCycleTimes.exitTime X gamma beta) ω=gamma ↔ _
  simp only [stoppedValue,hs,WithTop.untopA,WithTop.untopD_coe]

theorem return_lower (gamma a z beta : ℝ)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω}
    (hA : ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta) :
    CIRBranchedCycleTimes.returnTime X gamma z beta z a ω =
      ThresholdHittingPolicy.hitAfterStopping X {z} (CIRBranchedCycleTimes.exitTime X gamma beta) ω := by
  have he := hit_congr (X:=X) {z} (CIRBranchedCycleTimes.waypoint_of_lower X gamma beta z a hA)
  change CIRBranchedCycleTimes.returnTime X gamma z beta z a ω = _ at he
  exact he.trans (RelaxedFourThresholdCyclePath.hitAfterStopping_idem isClosed_singleton hcont _ ω)

theorem return_upper (gamma a z beta : ℝ) {ω : Ω}
    (hA : ω∉CIRBranchedCycleTimes.lowerEvent X gamma beta) :
    CIRBranchedCycleTimes.returnTime X gamma z beta z a ω =
      ThresholdHittingPolicy.hitAfterStopping X {z}
        (ThresholdHittingPolicy.hitAfterStopping X {a} (CIRBranchedCycleTimes.exitTime X gamma beta)) ω :=
  hit_congr {z} (CIRBranchedCycleTimes.waypoint_of_not_lower X gamma beta z a hA)

def cycleIndex (X : ℝ≥0→Ω→ℝ) (gamma beta : ℝ) (ω : Ω) : ℕ := by
  classical
  exact if ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta then 2 else 3

/-- Raw endpoint-dependent return is an actual second or third intervention,
with the same literal counted history and middle label at its endpoint. -/
theorem return_count (gamma a z beta : ℝ) (hgz : gamma<z) (haz : a<z) (hzb : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {R : ℝ≥0}
    (hR : CIRBranchedCycleTimes.returnTime X gamma z beta z a ω=(R:WithTop ℝ≥0)) :
    times X gamma a z beta (fun _=>1) (cycleIndex X gamma beta ω) ω=(R:WithTop ℝ≥0) ∧
    labels X gamma a z beta (fun _=>1) (cycleIndex X gamma beta ω) ω=1 ∧
    SwitchingCount.count (times X gamma a z beta (fun _=>1)) R ω=cycleIndex X gamma beta ω := by
  classical
  have hle := (CIRBranchedCycleTimes.exit_le_waypoint X gamma beta z a ω).trans
    (CIRBranchedCycleTimes.waypoint_le_return X gamma z beta z a ω)
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (hR ▸ WithTop.coe_ne_top) hle)
  have hs' : CIRBranchedCycleTimes.exitTime X gamma beta ω=(s:WithTop ℝ≥0) := hs.symm
  by_cases hA : ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta
  · simp only [cycleIndex,ite_eq_left hA]
    exact RelaxedFourThresholdCyclePath.lower_cycle_count gamma a z beta hgz haz hzb hcont
      hs' ((lowerEvent_iff gamma beta hs').mp hA)
      ((return_lower gamma a z beta hcont hA).symm.trans hR)
  · have hstate := ThresholdHittingPolicy.finite_hitAfterStopping_mem (A:={gamma,beta})
      (isClosed_singleton.union isClosed_singleton) hcont
      (S:=fun _=>((0:ℝ≥0):WithTop ℝ≥0)) (t:=s) (ω:=ω) hs'
    have hx : X s ω=beta := by
      have hm : X s ω=gamma ∨ X s ω=beta := by simpa using hstate
      exact hm.resolve_left (fun hh=>hA ((lowerEvent_iff gamma beta hs').mpr hh))
    simp only [cycleIndex,ite_eq_right hA]
    exact RelaxedFourThresholdCyclePath.upper_cycle_count gamma a z beta hgz haz hzb hcont hs' hx
      ((return_upper gamma a z beta hA).symm.trans hR)

/-- The mode on the raw first segment is the middle mode. -/
theorem before_exit (gamma a z beta : ℝ) (hgz : gamma<z) (haz : a<z) (hzb : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {t : ℝ≥0}
    (ht : (t:WithTop ℝ≥0)<CIRBranchedCycleTimes.exitTime X gamma beta ω) :
    process X gamma a z beta (fun _=>1) t ω=1 := by
  have h := RelaxedFourThresholdCyclePath.process_between gamma a z beta (fun _=>1)
    hgz haz hzb hcont (ω:=ω) (n:=0) (t:=t)
    (by rw [times_zero]; exact bot_le)
    (by rw [RelaxedFourThresholdCyclePath.first_time]; exact ht)
  exact h

def exitState (X : ℝ≥0→Ω→ℝ) (gamma beta : ℝ) (ω : Ω) : ℝ := by
  classical
  exact if ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta then gamma else beta

/-- The raw branch event gives the genuine endpoint value at every finite exit. -/
theorem exit_state (gamma beta : ℝ) (hcont : ∀ ω, Continuous (fun t=>X t ω))
    {ω : Ω} {s : ℝ≥0} (hs : CIRBranchedCycleTimes.exitTime X gamma beta ω=(s:WithTop ℝ≥0)) :
    X s ω = exitState X gamma beta ω := by
  classical
  by_cases hA : ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta
  · simpa only [exitState,ite_eq_left hA] using (lowerEvent_iff gamma beta hs).mp hA
  · have hstate := ThresholdHittingPolicy.finite_hitAfterStopping_mem (A:={gamma,beta})
      (isClosed_singleton.union isClosed_singleton) hcont
      (S:=fun _=>((0:ℝ≥0):WithTop ℝ≥0)) (t:=s) (ω:=ω) hs
    have hm : X s ω=gamma ∨ X s ω=beta := by simpa using hstate
    simpa only [exitState,ite_eq_right hA] using
      hm.resolve_left (fun hh=>hA ((lowerEvent_iff gamma beta hs).mpr hh))

def exitLabel (X : ℝ≥0→Ω→ℝ) (gamma beta : ℝ) (ω : Ω) : Fin 3 := by
  classical
  exact if ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta then 2 else 0

/-- The raw selected waypoint is exactly the second actual intervention. -/
theorem second_time_eq_waypoint (gamma a z beta : ℝ) (hgb : gamma<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {s : ℝ≥0}
    (hs : CIRBranchedCycleTimes.exitTime X gamma beta ω=(s:WithTop ℝ≥0)) :
    times X gamma a z beta (fun _=>1) 2 ω=CIRBranchedCycleTimes.waypointTime X gamma beta z a ω ∧
    labels X gamma a z beta (fun _=>1) 1 ω=exitLabel X gamma beta ω := by
  classical
  by_cases hA : ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta
  · have h := RelaxedFourThresholdCyclePath.lower_branch gamma a z beta hs
      ((lowerEvent_iff gamma beta hs).mp hA)
    exact ⟨h.2.1.trans (CIRBranchedCycleTimes.waypoint_of_lower X gamma beta z a hA).symm,
      by simpa only [exitLabel,ite_eq_left hA] using h.1⟩
  · have hx := exit_state gamma beta hcont hs
    simp only [exitState,ite_eq_right hA] at hx
    have h := RelaxedFourThresholdCyclePath.upper_branch gamma a z beta hgb hs hx
    exact ⟨h.2.1.trans (CIRBranchedCycleTimes.waypoint_of_not_lower X gamma beta z a hA).symm,
      by simpa only [exitLabel,ite_eq_right hA] using h.1⟩

/-- The genuine post-exit label is high on the lower branch and low on the
upper branch throughout the selected waypoint segment. -/
theorem between_exit_waypoint (gamma a z beta : ℝ)
    (hgz : gamma<z) (haz : a<z) (hzb : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {t : ℝ≥0}
    (hl : CIRBranchedCycleTimes.exitTime X gamma beta ω≤(t:WithTop ℝ≥0))
    (hr : (t:WithTop ℝ≥0)<CIRBranchedCycleTimes.waypointTime X gamma beta z a ω) :
    process X gamma a z beta (fun _=>1) t ω=exitLabel X gamma beta ω := by
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hl)
  have he := second_time_eq_waypoint gamma a z beta (hgz.trans hzb) hcont hs.symm
  have hp := RelaxedFourThresholdCyclePath.process_between gamma a z beta (fun _=>1)
    hgz haz hzb hcont (ω:=ω) (n:=1) (t:=t)
    (by rw [RelaxedFourThresholdCyclePath.first_time]; exact hl) (he.1 ▸ hr)
  exact hp.trans he.2

/-- The final nonempty segment is high mode. The lower branch's final
segment has zero length, as proved by actual hitting-time idempotence. -/
theorem between_waypoint_return (gamma a z beta : ℝ)
    (hgz : gamma<z) (haz : a<z) (hzb : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {t : ℝ≥0}
    (hl : CIRBranchedCycleTimes.waypointTime X gamma beta z a ω≤(t:WithTop ℝ≥0))
    (hr : (t:WithTop ℝ≥0)<CIRBranchedCycleTimes.returnTime X gamma z beta z a ω) :
    process X gamma a z beta (fun _=>1) t ω=2 := by
  classical
  by_cases hA : ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta
  · have he : CIRBranchedCycleTimes.returnTime X gamma z beta z a ω=
        CIRBranchedCycleTimes.waypointTime X gamma beta z a ω :=
      (return_lower gamma a z beta hcont hA).trans
        (CIRBranchedCycleTimes.waypoint_of_lower X gamma beta z a hA).symm
    rw [he] at hr
    exact False.elim ((not_lt_of_ge hl) hr)
  · have hex := (CIRBranchedCycleTimes.exit_le_waypoint X gamma beta z a ω).trans hl
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hex)
    have hx := exit_state gamma beta hcont hs.symm
    simp only [exitState,ite_eq_right hA] at hx
    have h := RelaxedFourThresholdCyclePath.upper_branch gamma a z beta (hgz.trans hzb) hs.symm hx
    have h2 := (second_time_eq_waypoint gamma a z beta (hgz.trans hzb) hcont hs.symm).1
    have h3 := h.2.2.2.1.trans (return_upper gamma a z beta hA).symm
    have hp := RelaxedFourThresholdCyclePath.process_between gamma a z beta (fun _=>1)
      hgz haz hzb hcont (ω:=ω) (n:=2) (t:=t) (h2 ▸ hl) (h3 ▸ hr)
    exact hp.trans h.2.2.1
end ItoPort.BranchedCyclePolicyPath
