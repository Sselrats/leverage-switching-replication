import ItoPort.FourThresholdCyclePath
import ItoPort.FourThresholdHistoryShift

/-! # The manuscript's a-start four-threshold cycle

The manuscript starts just after the intervention at a, in high mode. The
first subsequent beta hit is an actual mode-zero intervention, and its next
intervention is exactly the first a hit after that beta hit, in high mode.
Thus the literal a-to-beta-to-a round trip is identified with actual history
indices. Equality of expected occupation rewards under cyclic rotation is a
separate probabilistic consequence, not asserted by this pathwise module.
-/
noncomputable section
namespace ItoPort.FourThresholdCycleRotation
open MeasureTheory Set Filter
open scoped NNReal Topology
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
  (gamma a zeta beta : ℝ)
local notation "τ" => FourThresholdPolicy.times X gamma a zeta beta (fun _ => (2 : Fin 3))
local notation "ι" => FourThresholdPolicy.labels X gamma a zeta beta (fun _ => (2 : Fin 3))

def upperTime (X : ℝ≥0 → Ω → ℝ) (beta : ℝ) : Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X {beta} (fun _ => (0 : ℝ≥0))

def returnTime (X : ℝ≥0 → Ω → ℝ) (a beta : ℝ) : Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X {a} (upperTime X beta)

theorem first_time : τ 1 = ThresholdHittingPolicy.hitAfterStopping X {zeta}
    (fun _ => (0 : ℝ≥0)) := by
  funext ω
  change ThresholdHittingPolicy.hitAfterStopping X
    (FourThresholdPolicy.exitSet gamma a zeta beta 2) (fun _ => (0 : ℝ≥0)) ω = _
  rw [FourThresholdCyclePath.exitSet_two]

theorem first_label : ι 1 = fun _ => 1 := by
  funext ω
  simp [FourThresholdPolicy.labels, FourThresholdPolicy.history,
    FourThresholdPolicy.nextLabel, FourThresholdPolicy.nextMode]

theorem process_at_upper
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = a)
    {t : ℝ≥0} (ht : upperTime X beta ω = (t : WithTop ℝ≥0)) :
    FourThresholdPolicy.process X gamma a zeta beta (fun _ => 2) t ω = 0 := by
  have hstate : X t ω = beta :=
    ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton hX ht
  have hstart : FourThresholdPolicy.ContinuationClosed gamma a zeta beta 2 (X 0 ω) := by
    simpa [FourThresholdPolicy.ContinuationClosed, hinit] using haz.le
  have hh := FourThresholdPolicy.occupied_region gamma a zeta beta (fun _ => (2 : Fin 3))
    hga haz hzb hX hstart t
  by_contra hn
  by_cases h1 : FourThresholdPolicy.process X gamma a zeta beta (fun _ => 2) t ω = 1
  · have h := (hh.2.1 h1).2
    rw [hstate] at h
    exact lt_irrefl _ h
  · have h2 : FourThresholdPolicy.process X gamma a zeta beta (fun _ => 2) t ω = 2 := by omega
    have h := hh.2.2 h2
    rw [hstate] at h
    exact (not_lt_of_ge hzb.le) h

/-- The first beta hit is exactly an actual nonzero intervention index in
the a-start policy, with post-intervention mode zero. -/
theorem upper_is_actual_intervention
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = a)
    {t : ℝ≥0} (ht : upperTime X beta ω = (t : WithTop ℝ≥0)) :
    let m := SwitchingCount.count τ t ω
    1 ≤ m ∧ τ m ω = (t : WithTop ℝ≥0) ∧ ι m ω = 0 := by
  let m := SwitchingCount.count τ t ω
  have hl : ι m ω = 0 := process_at_upper gamma a zeta beta hga haz hzb hX hinit ht
  have hm : 1 ≤ m := by
    by_contra h
    have h0 : m = 0 := by omega
    rw [h0, FourThresholdPolicy.labels_zero] at hl
    norm_num at hl
  have hle : τ m ω ≤ (t : WithTop ℝ≥0) :=
    (FourThresholdHistoryShift.time_le_iff_le_count gamma a zeta beta
      (fun _ => (2 : Fin 3)) hga haz hzb hX t ω m).mpr le_rfl
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have htransition := FourThresholdPolicy.switch_transition gamma a zeta beta
    (fun _ => (2 : Fin 3)) hga haz hzb hX (show τ (k+1) ω = (u : WithTop ℝ≥0) by
      simpa only [hk] using hu.symm)
  have hk' : m = k+1 := hk
  rw [← hk', hl] at htransition
  have hstate := FourThresholdCyclePath.transition_to_zero htransition
  have hrev : upperTime X beta ω ≤ (u : WithTop ℝ≥0) :=
    (ThresholdHittingPolicy.hitAfterStopping_le_iff isClosed_singleton hX
      (fun _ => (0 : ℝ≥0)) u ω).mpr
      ⟨u, WithTop.coe_le_coe.mpr bot_le, le_rfl, hstate⟩
  rw [ht, hu] at hrev
  exact ⟨hm, le_antisymm hle hrev, hl⟩

/-- The next actual intervention after the first beta hit is precisely the
first subsequent a hit. This is the literal paper cycle endpoint. -/
theorem return_is_next_intervention
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = a)
    {t : ℝ≥0} (ht : upperTime X beta ω = (t : WithTop ℝ≥0)) :
    let m := SwitchingCount.count τ t ω
    τ (m+1) ω = returnTime X a beta ω ∧ ι (m+1) ω = 2 := by
  let m := SwitchingCount.count τ t ω
  obtain ⟨_, htime, hlabel⟩ := upper_is_actual_intervention gamma a zeta beta
    hga haz hzb hX hinit ht
  constructor
  · change ThresholdHittingPolicy.hitAfterStopping X
      (FourThresholdPolicy.exitSet gamma a zeta beta (ι m ω)) (τ m) ω = _
    rw [hlabel, FourThresholdCyclePath.exitSet_zero]
    exact ThresholdCycleShift.hitAfterStopping_congr (fun _ => rfl) {a} (htime.trans ht.symm)
  · change FourThresholdPolicy.nextMode gamma (ι m ω)
      (stoppedValue X (FourThresholdPolicy.nextTime X gamma a zeta beta (ι m) (τ m)) ω) = 2
    rw [hlabel]
    simp [FourThresholdPolicy.nextMode]

/-- Finite raw a-to-beta-to-a cycles are actual finite history cycles. No
return-time equality or cycle realization is supplied as a premise. -/
theorem exists_return_intervention
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = a)
    {t : ℝ≥0} (ht : returnTime X a beta ω = (t : WithTop ℝ≥0)) :
    ∃ n : ℕ, 1 ≤ n ∧ τ n ω = (t : WithTop ℝ≥0) ∧ ι n ω = 2 := by
  have hle : upperTime X beta ω ≤ (t : WithTop ℝ≥0) := by
    rw [← ht]
    exact ThresholdHittingPolicy.start_le_hitAfterStopping {a} (upperTime X beta) ω
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  obtain ⟨he, hl⟩ := return_is_next_intervention gamma a zeta beta hga haz hzb hX hinit hs.symm
  exact ⟨SwitchingCount.count τ s ω+1, by omega, he.trans ht, hl⟩

end ItoPort.FourThresholdCycleRotation
