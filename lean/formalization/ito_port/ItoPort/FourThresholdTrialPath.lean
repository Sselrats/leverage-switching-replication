import ItoPort.CIRExitTrialCycles
import ItoPort.FourThresholdCyclePath
import ItoPort.FourThresholdHistoryShift

/-! # Literal exit trials inside the actual four-threshold history

Before the first upper exit, the middle-start policy alternates the actual
raw exit/return trials. Each lower exit contributes two indexed switches;
the first upper exit contributes one. These are identities of the recursive
hitting times and labels, not an assumed renewal representation. Finiteness
of the supplied failed exits is explicit here; the actual CIR producer
`CIRExitTrialCycles.all_finite_states` supplies it simultaneously.
-/
noncomputable section
namespace ItoPort.FourThresholdTrialPath
open MeasureTheory Set
open scoped NNReal Topology
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
variable (gamma a zeta beta : ℝ)

local notation "τ" => FourThresholdPolicy.times X gamma a zeta beta (fun _ => 1)
local notation "ι" => FourThresholdPolicy.labels X gamma a zeta beta (fun _ => 1)
local notation "starts" => CIRExitTrialCycles.starts X gamma zeta beta
local notation "exits" => CIRExitTrialCycles.exits X gamma zeta beta

/-- The first `n` literal exit trials have failed at the lower endpoint. -/
def FailuresBefore (X : ℝ≥0 → Ω → ℝ) (gamma zeta beta : ℝ) (n : ℕ) (ω : Ω) : Prop :=
  ∀ k < n, ∃ s : ℝ≥0, CIRExitTrialCycles.exits X gamma zeta beta k ω =
    (s : WithTop ℝ≥0) ∧ X s ω = gamma

private theorem time_after_middle {n : ℕ} {ω : Ω}
    (ht : τ (2*n) ω = starts n ω) (hl : ι (2*n) ω = 1) :
    τ (2*n+1) ω = exits n ω := by
  change ThresholdHittingPolicy.hitAfterStopping X
    (FourThresholdPolicy.exitSet gamma a zeta beta (ι (2*n) ω)) (τ (2*n)) ω = _
  rw [hl, FourThresholdCyclePath.exitSet_one]
  exact ThresholdCycleShift.hitAfterStopping_congr (fun _ => rfl) {gamma,beta} ht

/-- The actual even-index state equals the literal trial start, with middle
label, after any specified finite string of lower exits. -/
theorem history_at_start {n : ℕ} {ω : Ω}
    (hfail : FailuresBefore X gamma zeta beta n ω) :
    τ (2*n) ω = starts n ω ∧ ι (2*n) ω = 1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have ih' := ih (fun k hk => hfail k (by omega))
    obtain ⟨s,hs,hγ⟩ := hfail n (by omega)
    have he := time_after_middle gamma a zeta beta ih'.1 ih'.2
    have he' : τ (2*n+1) ω = (s : WithTop ℝ≥0) := he.trans hs
    have hl : ι (2*n+1) ω = 2 := by
      rw [FourThresholdPolicy.labels_succ,
        FourThresholdPolicy.nextLabel_of_finite gamma a zeta beta
          (ι (2*n)) (S := τ (2*n)) he']
      simp [FourThresholdPolicy.nextMode, ih'.2, hγ]
    have ht : τ (2*n+2) ω = starts (n+1) ω := by
      change ThresholdHittingPolicy.hitAfterStopping X
        (FourThresholdPolicy.exitSet gamma a zeta beta (ι (2*n+1) ω))
        (τ (2*n+1)) ω = _
      rw [hl, FourThresholdCyclePath.exitSet_two]
      exact ThresholdCycleShift.hitAfterStopping_congr (fun _ => rfl) {zeta} he
    have hl' : ι (2*n+2) ω = 1 := by
      change FourThresholdPolicy.nextMode gamma (ι (2*n+1) ω) _ = 1
      simp [hl,FourThresholdPolicy.nextMode]
    simpa only [Nat.mul_succ] using And.intro ht hl'

/-- Odd-index interventions are the literal two-sided trial exits. -/
theorem history_at_exit {n : ℕ} {ω : Ω}
    (hfail : FailuresBefore X gamma zeta beta n ω) :
    τ (2*n+1) ω = exits n ω :=
  time_after_middle gamma a zeta beta
    (history_at_start gamma a zeta beta hfail).1
    (history_at_start gamma a zeta beta hfail).2

theorem label_at_lower_exit {n : ℕ} {ω : Ω} {s : ℝ≥0}
    (hfail : FailuresBefore X gamma zeta beta n ω)
    (hs : exits n ω = (s : WithTop ℝ≥0)) (hγ : X s ω = gamma) :
    ι (2*n+1) ω = 2 := by
  have ht := (history_at_exit gamma a zeta beta hfail).trans hs
  rw [FourThresholdPolicy.labels_succ,
    FourThresholdPolicy.nextLabel_of_finite gamma a zeta beta (ι (2*n))
      (S := τ (2*n)) ht]
  simp [FourThresholdPolicy.nextMode, (history_at_start gamma a zeta beta hfail).2, hγ]

theorem label_at_upper_exit (hgb : gamma < beta) {n : ℕ} {ω : Ω} {s : ℝ≥0}
    (hfail : FailuresBefore X gamma zeta beta n ω)
    (hs : exits n ω = (s : WithTop ℝ≥0)) (hβ : X s ω = beta) :
    ι (2*n+1) ω = 0 := by
  have ht := (history_at_exit gamma a zeta beta hfail).trans hs
  rw [FourThresholdPolicy.labels_succ,
    FourThresholdPolicy.nextLabel_of_finite gamma a zeta beta (ι (2*n))
      (S := τ (2*n)) ht]
  simp [FourThresholdPolicy.nextMode, (history_at_start gamma a zeta beta hfail).2,
    hβ,not_le.mpr hgb]

/-- Every finite positive intervention is strictly followed by the next one;
there are no hidden simultaneous indices in this ordered four-threshold policy. -/
theorem next_time_gt_of_finite (L₀ : Ω → Fin 3)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {ω : Ω} {s : ℝ≥0}
    (hs : FourThresholdPolicy.times X gamma a zeta beta L₀ (n+1) ω =
      (s : WithTop ℝ≥0)) :
    (s : WithTop ℝ≥0) < FourThresholdPolicy.times X gamma a zeta beta L₀ (n+2) ω := by
  have hle : (s : WithTop ℝ≥0) ≤
      FourThresholdPolicy.times X gamma a zeta beta L₀ (n+2) ω := by
    rw [←hs]
    exact FourThresholdPolicy.times_mono gamma a zeta beta L₀ ω (by omega)
  apply lt_of_le_of_ne hle
  intro he
  exact FourThresholdPolicy.consecutive_switch_states_ne gamma a zeta beta L₀
    hga haz hzb hX hs he.symm rfl

/-- At a finite positive intervention, the literal finite count equals its
index; no index truncation or time truncation is interchanged. -/
theorem count_at_intervention (L₀ : Ω → Fin 3)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {ω : Ω} {s : ℝ≥0}
    (hs : FourThresholdPolicy.times X gamma a zeta beta L₀ (n+1) ω =
      (s : WithTop ℝ≥0)) :
    SwitchingCount.count (FourThresholdPolicy.times X gamma a zeta beta L₀) s ω = n+1 := by
  have hnext := next_time_gt_of_finite gamma a zeta beta L₀ hga haz hzb hX hs
  have hiff := FourThresholdHistoryShift.time_le_iff_le_count gamma a zeta beta L₀
    hga haz hzb hX s ω
  have hn : n+1 ≤ SwitchingCount.count
      (FourThresholdPolicy.times X gamma a zeta beta L₀) s ω :=
    (hiff (n+1)).mp hs.le
  have hn' : ¬ n+2 ≤ SwitchingCount.count
      (FourThresholdPolicy.times X gamma a zeta beta L₀) s ω :=
    fun h => (not_le.mpr hnext) ((hiff (n+2)).mpr h)
  omega

/-- A first-success trial after `n` failures is the actual `(2*n+1)`-st
intervention of the middle-start policy, with post-label zero. -/
theorem successful_trial_count
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {ω : Ω} {s : ℝ≥0}
    (hfail : FailuresBefore X gamma zeta beta n ω)
    (hs : exits n ω = (s : WithTop ℝ≥0)) (hβ : X s ω = beta) :
    SwitchingCount.count τ s ω = 2*n+1 ∧
      FourThresholdPolicy.process X gamma a zeta beta (fun _ => 1) s ω = 0 := by
  have ht := (history_at_exit gamma a zeta beta hfail).trans hs
  have hc := count_at_intervention gamma a zeta beta (fun _ => 1) hga haz hzb hX ht
  refine ⟨hc,?_⟩
  change ι (SwitchingCount.count τ s ω) ω = 0
  rw [hc]
  exact label_at_upper_exit gamma a zeta beta (hga.trans (haz.trans hzb)) hfail hs hβ



/-- Every earlier intervention in the failed-trial string has label one or
label two, never the successful upper-exit label. -/
theorem label_ne_zero_before_success {n k : ℕ} {ω : Ω}
    (hfail : FailuresBefore X gamma zeta beta n ω) (hk : k < 2*n+1) :
    ι k ω ≠ 0 := by
  have hdiv : k = 2*(k/2) + k%2 := by omega
  rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
  · have hle : k/2 ≤ n := by omega
    have hf : FailuresBefore X gamma zeta beta (k/2) ω :=
      fun j hj => hfail j (by omega)
    have hl := (history_at_start gamma a zeta beta hf).2
    rw [show k = 2*(k/2) by omega,hl]
    decide
  · have hlt : k/2 < n := by omega
    have hf : FailuresBefore X gamma zeta beta (k/2) ω :=
      fun j hj => hfail j (by omega)
    obtain ⟨t,ht,hγ⟩ := hfail (k/2) hlt
    have hl := label_at_lower_exit gamma a zeta beta hf ht hγ
    rw [show k = 2*(k/2)+1 by omega,hl]
    decide

/-- The successful trial is the first beta hit of the original path, not
merely a later return to the same level. -/
theorem first_upper_eq_success
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {ω : Ω} {s : ℝ≥0}
    (hinit : X 0 ω ∈ Icc gamma beta)
    (hfail : FailuresBefore X gamma zeta beta n ω)
    (hs : exits n ω = (s : WithTop ℝ≥0)) (hβ : X s ω = beta) :
    hittingAfter X {beta} 0 ω = (s : WithTop ℝ≥0) := by
  have hle : hittingAfter X {beta} 0 ω ≤ (s : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem bot_le hβ
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have hstate : X t ω = beta := ThresholdHittingPolicy.finite_hittingAfter_mem
    isClosed_singleton hX ht.symm
  have hreg := FourThresholdPolicy.occupied_region gamma a zeta beta (fun _ => 1)
    hga haz hzb hX (ω := ω)
    (by simpa [FourThresholdPolicy.ContinuationClosed] using hinit) t
  have hlabel : FourThresholdPolicy.process X gamma a zeta beta (fun _ => 1) t ω = 0 := by
    rcases h : FourThresholdPolicy.process X gamma a zeta beta (fun _ => 1) t ω with ⟨k,hk⟩
    interval_cases k
    · rfl
    · have hh := hreg.2.1 h
      rw [hstate] at hh
      exact False.elim (lt_irrefl _ hh.2)
    · have hh := hreg.2.2 h
      rw [hstate] at hh
      exact False.elim (not_lt.mpr hzb.le hh)
  have hm : 2*n+1 ≤ SwitchingCount.count τ t ω := by
    by_contra hh
    exact label_ne_zero_before_success gamma a zeta beta hfail (by omega) hlabel
  have hts := (FourThresholdHistoryShift.time_le_iff_le_count gamma a zeta beta
    (fun _ => 1) hga haz hzb hX t ω (2*n+1)).mpr hm
  rw [history_at_exit gamma a zeta beta hfail,hs] at hts
  exact le_antisymm hle (ht ▸ hts)

/-- Literal count of interventions whose post-label is the high label.
For the middle-start pre-success history these are exactly the lower exits. -/
def failureCount (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ) (T : ℝ≥0) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range (SwitchingCount.count
    (FourThresholdPolicy.times X gamma a zeta beta (fun _ => 1)) T ω),
    if FourThresholdPolicy.labels X gamma a zeta beta (fun _ => 1) (k+1) ω = 2 then 1 else 0

private theorem sum_failed_entries {n : ℕ} {ω : Ω}
    (hfail : FailuresBefore X gamma zeta beta n ω) :
    (∑ k ∈ Finset.range (2*n), if ι (k+1) ω = 2 then (1 : ℕ) else 0) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf : FailuresBefore X gamma zeta beta n ω := fun k hk => hfail k (by omega)
    obtain ⟨s,hs,hγ⟩ := hfail n (by omega)
    have hl := label_at_lower_exit gamma a zeta beta hf hs hγ
    have hl' := (history_at_start gamma a zeta beta hfail).2
    rw [show 2*(n+1) = (2*n+1)+1 by omega,Finset.sum_range_succ,
      Finset.sum_range_succ,ih hf,hl]
    have hl'' : ι (2*n+1+1) ω = 1 := by simpa only [Nat.mul_succ,Nat.add_assoc] using hl'
    simp [hl'']

/-- The number of actual failed transitions equals the first-success trial
index; zero failures and immediate success are included. -/
theorem failureCount_at_success
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {ω : Ω} {s : ℝ≥0}
    (hfail : FailuresBefore X gamma zeta beta n ω)
    (hs : exits n ω = (s : WithTop ℝ≥0)) (hβ : X s ω = beta) :
    failureCount X gamma a zeta beta s ω = n := by
  unfold failureCount
  rw [(successful_trial_count gamma a zeta beta hga haz hzb hX hfail hs hβ).1,
    Finset.sum_range_succ,sum_failed_entries gamma a zeta beta hfail,
    label_at_upper_exit gamma a zeta beta (hga.trans (haz.trans hzb)) hfail hs hβ]
  simp

end ItoPort.FourThresholdTrialPath
