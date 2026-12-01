import ItoPort.FourThresholdOccupationRenewal
import ItoPort.FourThresholdTrialPath

/-! # Literal switch count of the manuscript's a-start cycle

The policy starts just after an a-level switch into the high label. Its
first high leg ends at zeta; the shifted middle-start policy then runs the
actual exit trials until beta; the next switch is the raw return to a.
A finite first-success index n therefore gives exactly 3 + 2*n actual
interventions in the complete a-to-beta-to-a cycle.
-/
noncomputable section
namespace ItoPort.FourThresholdCycleCount
open MeasureTheory Set
open scoped NNReal Topology
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
variable (gamma a zeta beta : ℝ)
local notation "τ" => FourThresholdPolicy.times X gamma a zeta beta (fun _ => 2)

/-- The high leg cannot pass the upper endpoint before its zeta target. -/
theorem first_high_le_upper
    (hzb : zeta < beta) (hX : ∀ ω, Continuous (fun t => X t ω))
    {ω : Ω} {s T : ℝ≥0} (hinit : X 0 ω ≤ zeta)
    (hs : τ 1 ω = (s : WithTop ℝ≥0))
    (hT : hittingAfter X {beta} 0 ω = (T : WithTop ℝ≥0)) : s ≤ T := by
  have hupper : X T ω = beta :=
    ThresholdHittingPolicy.finite_hittingAfter_mem isClosed_singleton hX hT
  obtain ⟨r,hr,heq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ T)
    (hX ω).continuousOn (show zeta ∈ Icc (X 0 ω) (X T ω) from
      ⟨hinit,by rw [hupper]; exact hzb.le⟩)
  have hle : τ 1 ω ≤ (T : WithTop ℝ≥0) := by
    rw [FourThresholdCycleRotation.first_time]
    rw [ThresholdHittingPolicy.hitAfterStopping_of_coe (X := X)
      (S := fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) (ω := ω) {zeta} rfl]
    exact (hittingAfter_le_of_mem hr.1 (show X r ω ∈ ({zeta} : Set ℝ) from heq)).trans
      (WithTop.coe_le_coe.mpr hr.2)
  exact WithTop.coe_le_coe.mp (hs ▸ hle)

/-- The initial high leg contributes one intervention before the actual
middle-start trial string. -/
theorem upper_count
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    {ω : Ω} {T u : ℝ≥0} {n : ℕ} (hinit : X 0 ω = a)
    (hs : τ 1 ω = (s ω : WithTop ℝ≥0))
    (hT : hittingAfter X {beta} 0 ω = (T : WithTop ℝ≥0))
    (hf : FourThresholdTrialPath.FailuresBefore (ThresholdCycleShift.shift X s)
      gamma zeta beta n ω)
    (hu : CIRExitTrialCycles.exits (ThresholdCycleShift.shift X s) gamma zeta beta n ω =
      (u : WithTop ℝ≥0))
    (hβ : ThresholdCycleShift.shift X s u ω = beta) :
    SwitchingCount.count τ T ω = 2*n+2 := by
  have hsT := first_high_le_upper gamma a zeta beta hzb hX (by rw [hinit]; exact haz.le) hs hT
  have hstate : X (s ω) ω = zeta := by
    have hh := FourThresholdPolicy.switch_boundary gamma a zeta beta (fun _ => 2) hX hs
    simpa [FourThresholdPolicy.Boundary,FourThresholdPolicy.labels_zero] using hh
  have hY := ThresholdCycleShift.shift_continuous hX s
  have hYu := FourThresholdTrialPath.first_upper_eq_success gamma a zeta beta hga haz hzb
    hY (by simpa only [ThresholdCycleShift.shift,add_zero,hstate,mem_Icc] using
      And.intro (hga.trans haz).le hzb.le) hf hu hβ
  have hshift := FourThresholdOccupationRenewal.shifted_first_hit isClosed_singleton hX s hT hsT
  have hut : u = T-s ω := WithTop.coe_injective (hYu.symm.trans hshift)
  have hsum : s ω+u=T := by rw [hut,add_tsub_cancel_of_le hsT]
  have hc := FourThresholdHistoryShift.count_shift gamma a zeta beta (fun _ => 2)
    hga haz hzb hX s 1 hs u
  rw [FourThresholdCycleRotation.first_label] at hc
  have htrial := (FourThresholdTrialPath.successful_trial_count gamma a zeta beta
    hga haz hzb hY hf hu hβ).1
  rw [hsum,htrial] at hc
  omega

/-- The literal manuscript cycle has three compulsory switches and two per
failed lower-exit trial. All times are the actual recursively constructed times. -/
theorem cycle_count
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    {ω : Ω} {T u R : ℝ≥0} {n : ℕ} (hinit : X 0 ω = a)
    (hs : τ 1 ω = (s ω : WithTop ℝ≥0))
    (hT : hittingAfter X {beta} 0 ω = (T : WithTop ℝ≥0))
    (hR : FourThresholdCycleRotation.returnTime X a beta ω = (R : WithTop ℝ≥0))
    (hf : FourThresholdTrialPath.FailuresBefore (ThresholdCycleShift.shift X s)
      gamma zeta beta n ω)
    (hu : CIRExitTrialCycles.exits (ThresholdCycleShift.shift X s) gamma zeta beta n ω =
      (u : WithTop ℝ≥0))
    (hβ : ThresholdCycleShift.shift X s u ω = beta) :
    SwitchingCount.count τ R ω = 2*n+3 := by
  have hc := upper_count gamma a zeta beta hga haz hzb hX s hinit hs hT hf hu hβ
  have ht : FourThresholdCycleRotation.upperTime X beta ω = (T : WithTop ℝ≥0) := by
    simpa only [FourThresholdCycleRotation.upperTime,ThresholdHittingPolicy.hitAfterStopping,
      WithTop.coe_ne_top,ite_false,WithTop.untopD_coe] using hT
  have hnext := FourThresholdCycleRotation.return_is_next_intervention gamma a zeta beta
    hga haz hzb hX hinit ht
  have hlast : τ (SwitchingCount.count τ T ω+1) ω = (R : WithTop ℝ≥0) := hnext.1.trans hR
  have hr := FourThresholdTrialPath.count_at_intervention gamma a zeta beta (fun _ => 2)
    hga haz hzb hX hlast
  omega



/-- Independently of the number of failures, the a-start cycle count is two
plus the actual restarted middle-policy count before its first beta hit. -/
theorem cycle_count_eq_shifted_middle
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    {ω : Ω} {T R : ℝ≥0} (hinit : X 0 ω = a)
    (hs : τ 1 ω = (s ω : WithTop ℝ≥0))
    (hT : hittingAfter X {beta} 0 ω = (T : WithTop ℝ≥0))
    (hR : FourThresholdCycleRotation.returnTime X a beta ω = (R : WithTop ℝ≥0)) :
    SwitchingCount.count τ R ω = 2 + SwitchingCount.count
      (FourThresholdPolicy.times (ThresholdCycleShift.shift X s) gamma a zeta beta (fun _ => 1))
      ((hittingAfter (ThresholdCycleShift.shift X s) {beta} 0 ω).untopD 0) ω := by
  have hsT := first_high_le_upper gamma a zeta beta hzb hX (by rw [hinit]; exact haz.le) hs hT
  have hshift := FourThresholdOccupationRenewal.shifted_first_hit isClosed_singleton hX s hT hsT
  have hc := FourThresholdHistoryShift.count_shift gamma a zeta beta (fun _ => 2)
    hga haz hzb hX s 1 hs (T-s ω)
  rw [FourThresholdCycleRotation.first_label,add_tsub_cancel_of_le hsT] at hc
  have ht : FourThresholdCycleRotation.upperTime X beta ω = (T : WithTop ℝ≥0) := by
    simpa only [FourThresholdCycleRotation.upperTime,ThresholdHittingPolicy.hitAfterStopping,
      WithTop.coe_ne_top,ite_false,WithTop.untopD_coe] using hT
  have hnext := FourThresholdCycleRotation.return_is_next_intervention gamma a zeta beta
    hga haz hzb hX hinit ht
  have hlast : τ (SwitchingCount.count τ T ω+1) ω = (R : WithTop ℝ≥0) := hnext.1.trans hR
  have hr := FourThresholdTrialPath.count_at_intervention gamma a zeta beta (fun _ => 2)
    hga haz hzb hX hlast
  rw [hshift,WithTop.untopD_coe]
  omega

end ItoPort.FourThresholdCycleCount
