import ItoPort.BranchedCyclePolicyPath

/-! The opposite-entry S4 cycle is the same actual reflected policy with its
extreme labels exchanged. This file identifies raw waypoints (b,z), actual
three/two-switch returns, and the original-state holding labels. -/
noncomputable section
namespace ItoPort.BranchedMirrorPolicyPath
open MeasureTheory Set
open RelaxedFourThresholdCyclePath
open scoped NNReal
variable {Ω : Type*} {X : ℝ≥0→Ω→ℝ}

def process (X : ℝ≥0→Ω→ℝ) (gamma z b beta : ℝ) (t : ℝ≥0) (ω : Ω) : Fin 3 :=
  RelaxedFourThresholdPolicy.swapMode
    (FourThresholdPolicy.process (fun t ω=>-X t ω) (-beta) (-b) (-z) (-gamma) (fun _=>1) t ω)

section Policy
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
def middlePolicy (gamma z b beta : ℝ) (hgz : gamma<z) (hzb : z<b) (hzbeta : z<beta)
    (X : ℝ≥0→Ω→ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) : CIRSwitchingControl.Policy (μ:=μ) 𝓕 (1:Fin 3) := by
  simpa only [RelaxedFourThresholdPolicy.swapMode_one] using
    RelaxedFourThresholdPolicy.swapPolicy
      (BranchedCyclePolicyPath.middlePolicy (μ:=μ) (-beta) (-b) (-z) (-gamma)
        (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz)
        (fun t ω=>-X t ω) hX.neg (fun ω=>(hcont ω).neg))

@[simp] theorem middlePolicy_process (gamma z b beta : ℝ)
    (hgz : gamma<z) (hzb : z<b) (hzbeta : z<beta)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t=>X t ω)) :
    (middlePolicy (μ:=μ) gamma z b beta hgz hzb hzbeta X hX hcont).process =
      process X gamma z b beta := rfl
end Policy

theorem holding (gamma z b beta : ℝ) (hgz : gamma<z) (hzb : z<b) (hzbeta : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} (hinit : X 0 ω=z) (t : ℝ≥0) :
    RelaxedFourThresholdPolicy.MirrorContinuationOpen gamma z b beta
      (process X gamma z b beta t ω) (X t ω) :=
  RelaxedFourThresholdPolicy.mirror_continuation_of_reflected
    (BranchedCyclePolicyPath.holding (-beta) (-b) (-z) (-gamma)
      (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz) (fun ω=>(hcont ω).neg)
      (congrArg Neg.neg hinit) t)

private theorem hit_congr (A : Set ℝ) {S T : Ω→WithTop ℝ≥0} {ω : Ω} (h : S ω=T ω) :
    ThresholdHittingPolicy.hitAfterStopping X A S ω = ThresholdHittingPolicy.hitAfterStopping X A T ω := by
  simp only [ThresholdHittingPolicy.hitAfterStopping,h]

theorem return_lower (gamma z b beta : ℝ) {ω : Ω}
    (hA : ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta) :
    CIRBranchedCycleTimes.returnTime X gamma z beta b z ω =
      ThresholdHittingPolicy.hitAfterStopping X {z}
        (ThresholdHittingPolicy.hitAfterStopping X {b} (CIRBranchedCycleTimes.exitTime X gamma beta)) ω :=
  hit_congr {z} (CIRBranchedCycleTimes.waypoint_of_lower X gamma beta b z hA)

theorem return_upper (gamma z b beta : ℝ)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω}
    (hA : ω∉CIRBranchedCycleTimes.lowerEvent X gamma beta) :
    CIRBranchedCycleTimes.returnTime X gamma z beta b z ω =
      ThresholdHittingPolicy.hitAfterStopping X {z} (CIRBranchedCycleTimes.exitTime X gamma beta) ω := by
  have he := hit_congr (X:=X) {z} (CIRBranchedCycleTimes.waypoint_of_not_lower X gamma beta b z hA)
  change CIRBranchedCycleTimes.returnTime X gamma z beta b z ω = _ at he
  exact he.trans (hitAfterStopping_idem isClosed_singleton hcont _ ω)

def cycleIndex (X : ℝ≥0→Ω→ℝ) (gamma beta : ℝ) (ω : Ω) : ℕ := by
  classical
  exact if ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta then 3 else 2

theorem return_count (gamma z b beta : ℝ) (hgz : gamma<z) (hzb : z<b) (hzbeta : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {R : ℝ≥0}
    (hR : CIRBranchedCycleTimes.returnTime X gamma z beta b z ω=(R:WithTop ℝ≥0)) :
    mirrorTimes X gamma z b beta (cycleIndex X gamma beta ω) ω=(R:WithTop ℝ≥0) ∧
    mirrorLabels X gamma z b beta (cycleIndex X gamma beta ω) ω=1 ∧
    SwitchingCount.count (mirrorTimes X gamma z b beta) R ω=cycleIndex X gamma beta ω := by
  classical
  have hle := (CIRBranchedCycleTimes.exit_le_waypoint X gamma beta b z ω).trans
    (CIRBranchedCycleTimes.waypoint_le_return X gamma z beta b z ω)
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (hR ▸ WithTop.coe_ne_top) hle)
  have hs' : CIRBranchedCycleTimes.exitTime X gamma beta ω=(s:WithTop ℝ≥0) := hs.symm
  by_cases hA : ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta
  · simp only [cycleIndex,ite_eq_left hA]
    exact mirror_lower_cycle_count gamma z beta b hgz hzb hzbeta hcont hs'
      ((BranchedCyclePolicyPath.lowerEvent_iff gamma beta hs').mp hA)
      ((return_lower gamma z b beta hA).symm.trans hR)
  · have hx := BranchedCyclePolicyPath.exit_state gamma beta hcont hs'
    simp only [BranchedCyclePolicyPath.exitState,ite_eq_right hA] at hx
    simp only [cycleIndex,ite_eq_right hA]
    exact mirror_upper_cycle_count gamma z beta b hgz hzb hzbeta hcont hs' hx
      ((return_upper gamma z b beta hcont hA).symm.trans hR)

theorem process_between (gamma z b beta : ℝ) (hgz : gamma<z) (hzb : z<b) (hzbeta : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {n : ℕ} {t : ℝ≥0}
    (hl : mirrorTimes X gamma z b beta n ω≤(t:WithTop ℝ≥0))
    (hr : (t : WithTop ℝ≥0) < mirrorTimes X gamma z b beta (n+1) ω) :
    process X gamma z b beta t ω=mirrorLabels X gamma z b beta n ω := by
  exact congrArg RelaxedFourThresholdPolicy.swapMode
    (RelaxedFourThresholdCyclePath.process_between (-beta) (-b) (-z) (-gamma) (fun _=>1)
      (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz) (fun ω=>(hcont ω).neg) hl hr)

theorem before_exit (gamma z b beta : ℝ) (hgz : gamma<z) (hzb : z<b) (hzbeta : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {t : ℝ≥0}
    (ht : (t:WithTop ℝ≥0)<CIRBranchedCycleTimes.exitTime X gamma beta ω) :
    process X gamma z b beta t ω=1 := by
  have h := process_between gamma z b beta hgz hzb hzbeta hcont (ω:=ω) (n:=0) (t:=t)
    (by rw [mirrorTimes,FourThresholdPolicy.times_zero]; exact bot_le)
    (by rw [mirror_first_time]; exact ht)
  simpa only [mirrorLabels,FourThresholdPolicy.labels_zero,RelaxedFourThresholdPolicy.swapMode_one] using h

theorem second_time_eq_waypoint (gamma z b beta : ℝ) (hgb : gamma<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {s : ℝ≥0}
    (hs : CIRBranchedCycleTimes.exitTime X gamma beta ω=(s:WithTop ℝ≥0)) :
    mirrorTimes X gamma z b beta 2 ω=CIRBranchedCycleTimes.waypointTime X gamma beta b z ω ∧
    mirrorLabels X gamma z b beta 1 ω=BranchedCyclePolicyPath.exitLabel X gamma beta ω := by
  classical
  by_cases hA : ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta
  · have h := mirror_lower_branch gamma z beta b hgb hs
      ((BranchedCyclePolicyPath.lowerEvent_iff gamma beta hs).mp hA)
    exact ⟨h.2.1.trans (CIRBranchedCycleTimes.waypoint_of_lower X gamma beta b z hA).symm,
      by simpa only [BranchedCyclePolicyPath.exitLabel,ite_eq_left hA] using h.1⟩
  · have hx := BranchedCyclePolicyPath.exit_state gamma beta hcont hs
    simp only [BranchedCyclePolicyPath.exitState,ite_eq_right hA] at hx
    have h := mirror_upper_branch gamma z beta b hs hx
    exact ⟨h.2.1.trans (CIRBranchedCycleTimes.waypoint_of_not_lower X gamma beta b z hA).symm,
      by simpa only [BranchedCyclePolicyPath.exitLabel,ite_eq_right hA] using h.1⟩

theorem between_exit_waypoint (gamma z b beta : ℝ)
    (hgz : gamma<z) (hzb : z<b) (hzbeta : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {t : ℝ≥0}
    (hl : CIRBranchedCycleTimes.exitTime X gamma beta ω≤(t:WithTop ℝ≥0))
    (hr : (t:WithTop ℝ≥0)<CIRBranchedCycleTimes.waypointTime X gamma beta b z ω) :
    process X gamma z b beta t ω=BranchedCyclePolicyPath.exitLabel X gamma beta ω := by
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hl)
  have he := second_time_eq_waypoint gamma z b beta (hgz.trans hzbeta) hcont hs.symm
  have hp := process_between gamma z b beta hgz hzb hzbeta hcont (ω:=ω) (n:=1) (t:=t)
    (by rw [mirror_first_time]; exact hl) (he.1 ▸ hr)
  exact hp.trans he.2

theorem between_waypoint_return (gamma z b beta : ℝ)
    (hgz : gamma<z) (hzb : z<b) (hzbeta : z<beta)
    (hcont : ∀ ω, Continuous (fun t=>X t ω)) {ω : Ω} {t : ℝ≥0}
    (hl : CIRBranchedCycleTimes.waypointTime X gamma beta b z ω≤(t:WithTop ℝ≥0))
    (hr : (t:WithTop ℝ≥0)<CIRBranchedCycleTimes.returnTime X gamma z beta b z ω) :
    process X gamma z b beta t ω=0 := by
  classical
  by_cases hA : ω∈CIRBranchedCycleTimes.lowerEvent X gamma beta
  · have hex := (CIRBranchedCycleTimes.exit_le_waypoint X gamma beta b z ω).trans hl
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hex)
    have h := mirror_lower_branch gamma z beta b (hgz.trans hzbeta) hs.symm
      ((BranchedCyclePolicyPath.lowerEvent_iff gamma beta hs.symm).mp hA)
    have h2 := (second_time_eq_waypoint gamma z b beta (hgz.trans hzbeta) hcont hs.symm).1
    have h3 := h.2.2.2.1.trans (return_lower gamma z b beta hA).symm
    have hp := process_between gamma z b beta hgz hzb hzbeta hcont (ω:=ω) (n:=2) (t:=t) (h2 ▸ hl) (h3 ▸ hr)
    exact hp.trans h.2.2.1
  · have he : CIRBranchedCycleTimes.returnTime X gamma z beta b z ω=
        CIRBranchedCycleTimes.waypointTime X gamma beta b z ω :=
      (return_upper gamma z b beta hcont hA).trans
        (CIRBranchedCycleTimes.waypoint_of_not_lower X gamma beta b z hA).symm
    rw [he] at hr
    exact False.elim ((not_lt_of_ge hl) hr)
end ItoPort.BranchedMirrorPolicyPath
