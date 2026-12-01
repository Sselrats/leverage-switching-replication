import ItoPort.FourThresholdPolicy
import ItoPort.ThresholdCycleShift

/-! # Literal four-threshold policy cycles and path translation

This module concerns the actual recursive history and its counted label
process. The cycle starting at beta in mode zero first reaches a and then
ends at the first beta hit after that a hit. This endpoint is identified with
an actual finite intervention index; no cycle identity is assumed.

All results are pathwise for continuous inputs. Finite hitting premises in
these deterministic lemmas are supplied by the actual CIR hitting results
in probabilistic consumers. Labels after an infinite intervention time are
not compared: the arbitrary `stoppedValue` representative there is irrelevant
to every finite-time policy process.
-/
noncomputable section
namespace ItoPort.FourThresholdCyclePath
open MeasureTheory Set Filter
open scoped NNReal Topology

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

def downTime (X : ℝ≥0 → Ω → ℝ) (a : ℝ) : Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X {a} (fun _ => (0 : ℝ≥0))

def returnTime (X : ℝ≥0 → Ω → ℝ) (a beta : ℝ) : Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X {beta} (downTime X a)

variable (gamma a zeta beta : ℝ)
local notation "τ" => FourThresholdPolicy.times X gamma a zeta beta (fun _ => (0 : Fin 3))
local notation "ι" => FourThresholdPolicy.labels X gamma a zeta beta (fun _ => (0 : Fin 3))

theorem exitSet_zero : FourThresholdPolicy.exitSet gamma a zeta beta 0 = {a} := by
  ext y
  simp [FourThresholdPolicy.exitSet, FourThresholdPolicy.Boundary]

theorem exitSet_one : FourThresholdPolicy.exitSet gamma a zeta beta 1 = {gamma, beta} := by
  ext y
  simp [FourThresholdPolicy.exitSet, FourThresholdPolicy.Boundary]

theorem exitSet_two : FourThresholdPolicy.exitSet gamma a zeta beta 2 = {zeta} := by
  ext y
  simp [FourThresholdPolicy.exitSet, FourThresholdPolicy.Boundary]

theorem first_time : τ 1 = downTime X a := by
  funext ω
  change ThresholdHittingPolicy.hitAfterStopping X
    (FourThresholdPolicy.exitSet gamma a zeta beta 0) (fun _ => (0 : ℝ≥0)) ω = _
  rw [exitSet_zero]
  rfl

theorem first_label : ι 1 = fun _ => 2 := by
  funext ω
  simp [FourThresholdPolicy.labels, FourThresholdPolicy.history,
    FourThresholdPolicy.nextLabel, FourThresholdPolicy.nextMode]

theorem second_time : τ 2 =
    ThresholdHittingPolicy.hitAfterStopping X {zeta} (downTime X a) := by
  rw [FourThresholdPolicy.times_succ, first_label, first_time]
  funext ω
  change ThresholdHittingPolicy.hitAfterStopping X
    (FourThresholdPolicy.exitSet gamma a zeta beta 2) (downTime X a) ω = _
  rw [exitSet_two]

theorem second_label : ι 2 = fun _ => 1 := by
  rw [FourThresholdPolicy.labels_succ, first_label]
  funext ω
  simp only [FourThresholdPolicy.nextLabel, FourThresholdPolicy.nextMode]
  norm_num

theorem third_time : τ 3 =
    ThresholdHittingPolicy.hitAfterStopping X {gamma, beta} (τ 2) := by
  rw [FourThresholdPolicy.times_succ, second_label]
  funext ω
  change ThresholdHittingPolicy.hitAfterStopping X
    (FourThresholdPolicy.exitSet gamma a zeta beta 1) (τ 2) ω = _
  rw [exitSet_one]

omit gamma a zeta beta in
/-- Returning to mode zero is exactly a beta intervention. -/
theorem transition_to_zero {gamma a zeta beta y : ℝ} {k : Fin 3}
    (h : FourThresholdPolicy.Transition gamma a zeta beta k 0 y) : y = beta := by
  rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact h

/-- Every finite positive-index intervention that returns to mode zero occurs
at or after the raw post-a beta hit. -/
theorem return_le_of_label_zero
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {n : ℕ}
    (hn : 1 ≤ n) {t : ℝ≥0} (ht : τ n ω = (t : WithTop ℝ≥0))
    (hl : ι n ω = 0) : returnTime X a beta ω ≤ (t : WithTop ℝ≥0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have htransition := FourThresholdPolicy.switch_transition gamma a zeta beta
    (fun _ => (0 : Fin 3)) hga haz hzb hcont ht
  rw [hl] at htransition
  have hstate := transition_to_zero htransition
  apply (ThresholdHittingPolicy.hitAfterStopping_le_iff isClosed_singleton hcont
    (downTime X a) t ω).mpr
  refine ⟨t, ?_, le_rfl, hstate⟩
  rw [← first_time gamma a zeta beta, ← ht]
  exact FourThresholdPolicy.times_mono gamma a zeta beta (fun _ => (0 : Fin 3)) ω hn

/-- At the raw return endpoint, the actual occupied label is zero. -/
theorem process_at_return
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : X 0 ω = beta) {t : ℝ≥0}
    (ht : returnTime X a beta ω = (t : WithTop ℝ≥0)) :
    FourThresholdPolicy.process X gamma a zeta beta (fun _ => 0) t ω = 0 := by
  have hstate : X t ω = beta :=
    ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton hcont ht
  have hstart : FourThresholdPolicy.ContinuationClosed gamma a zeta beta 0 (X 0 ω) := by
    simp only [FourThresholdPolicy.ContinuationClosed, hinit]
    norm_num
    exact (haz.trans hzb).le
  have hh := FourThresholdPolicy.occupied_region gamma a zeta beta (fun _ => (0 : Fin 3))
    hga haz hzb hcont hstart t
  by_contra hn
  by_cases h1 : FourThresholdPolicy.process X gamma a zeta beta (fun _ => 0) t ω = 1
  · have h := (hh.2.1 h1).2
    rw [hstate] at h
    exact lt_irrefl _ h
  · have h2 : FourThresholdPolicy.process X gamma a zeta beta (fun _ => 0) t ω = 2 := by omega
    have h := hh.2.2 h2
    rw [hstate] at h
    exact (not_lt_of_ge hzb.le) h

/-- The actual switch count at the raw return is a nonzero cycle-end index,
and its intervention time is exactly the raw down/up round-trip endpoint. -/
theorem return_is_actual_intervention
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : X 0 ω = beta) {t : ℝ≥0}
    (ht : returnTime X a beta ω = (t : WithTop ℝ≥0)) :
    let m := SwitchingCount.count τ t ω
    1 ≤ m ∧ τ m ω = (t : WithTop ℝ≥0) ∧ ι m ω = 0 := by
  let m := SwitchingCount.count τ t ω
  have hm : Monotone (fun n => τ (n+1) ω) := fun _ _ h =>
    FourThresholdPolicy.times_mono gamma a zeta beta (fun _ => (0 : Fin 3)) ω
      (Nat.add_le_add_right h 1)
  have hn := FourThresholdPolicy.noAccumulation gamma a zeta beta
    (fun _ => (0 : Fin 3)) hga haz hzb hcont ω
  have h1 : 1 ∈ SwitchingCount.indices τ t ω := by
    refine ⟨le_rfl, ?_⟩
    rw [first_time, ← ht]
    exact ThresholdHittingPolicy.start_le_hitAfterStopping {beta} (downTime X a) ω
  rw [SwitchingCount.indices_eq_Ioc hm hn t] at h1
  have hpos : 1 ≤ m := h1.2
  have hmle : τ m ω ≤ (t : WithTop ℝ≥0) := by
    have hmem : m ∈ SwitchingCount.indices τ t ω := by
      rw [SwitchingCount.indices_eq_Ioc hm hn t]
      exact ⟨by omega, le_rfl⟩
    exact hmem.2
  have hl : ι m ω = 0 := process_at_return gamma a zeta beta hga haz hzb hcont hinit ht
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hmle)
  have hrev := return_le_of_label_zero gamma a zeta beta hga haz hzb hcont hpos hs.symm hl
  rw [ht, hs] at hrev
  refine ⟨hpos, le_antisymm hmle hrev, hl⟩

/-- No earlier finite intervention after the initial label can already be a
return to mode zero. -/
theorem label_ne_zero_before_return
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {n : ℕ}
    (hn : 1 ≤ n) (hbefore : τ n ω < returnTime X a beta ω) : ι n ω ≠ 0 := by
  intro hl
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hbefore)
  have hrev := return_le_of_label_zero gamma a zeta beta hga haz hzb hcont hn hs.symm hl
  rw [hs] at hrev
  exact (not_lt_of_ge hrev) hbefore

end ItoPort.FourThresholdCyclePath
