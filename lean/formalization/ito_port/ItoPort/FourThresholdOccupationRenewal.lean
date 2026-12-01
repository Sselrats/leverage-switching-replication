import ItoPort.FourThresholdOccupationPath
import ItoPort.FourThresholdCyclePath
import ItoPort.FourThresholdCycleRotation

/-! # High occupation until the first upper hit

`untilUpper` is the actual high-label occupation up to the first beta hit,
using time zero on the exceptional infinite-hit event. On finite-hit paths
its renewal identities follow from the literal history restart and ordinary
integral splitting. No expected renewal relation is a premise.

Cross-sample-space path congruence lets the same quantity be used as a genuine
functional of the entire state path in the proved stopping-restart theorem.
-/
noncomputable section
namespace ItoPort.FourThresholdOccupationRenewal
open MeasureTheory Set Filter
open scoped NNReal Topology

variable {Ω Λ : Type*} {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Λ → ℝ}

/-- Literal first hits depend only on the evaluated state path. -/
theorem hittingAfter_path_congr {ω : Ω} {v : Λ} (hXY : ∀ t, X t ω = Y t v)
    (A : Set ℝ) (a : ℝ≥0) : hittingAfter X A a ω = hittingAfter Y A a v := by
  have he : (∃ t, a ≤ t ∧ X t ω ∈ A) = (∃ t, a ≤ t ∧ Y t v ∈ A) := by
    apply propext
    exact exists_congr fun t => by rw [hXY t]
  unfold hittingAfter
  rw [he]
  split_ifs
  · congr 2
    ext t
    change (a ≤ t ∧ X t ω ∈ A) ↔ (a ≤ t ∧ Y t v ∈ A)
    rw [hXY t]
  · rfl

theorem hitAfterStopping_path_congr {ω : Ω} {v : Λ} (hXY : ∀ t, X t ω = Y t v)
    (A : Set ℝ) {S : Ω → WithTop ℝ≥0} {T : Λ → WithTop ℝ≥0} (hST : S ω = T v) :
    ThresholdHittingPolicy.hitAfterStopping X A S ω =
      ThresholdHittingPolicy.hitAfterStopping Y A T v := by
  unfold ThresholdHittingPolicy.hitAfterStopping
  rw [hST]
  split_ifs
  · rfl
  · exact hittingAfter_path_congr hXY A _

variable (gamma a zeta beta : ℝ)

theorem history_path_congr {L₀ : Ω → Fin 3} {K₀ : Λ → Fin 3}
    {ω : Ω} {v : Λ} (hXY : ∀ t, X t ω = Y t v) (hLK : L₀ ω = K₀ v) (n : ℕ) :
    FourThresholdPolicy.times X gamma a zeta beta L₀ n ω =
      FourThresholdPolicy.times Y gamma a zeta beta K₀ n v ∧
    FourThresholdPolicy.labels X gamma a zeta beta L₀ n ω =
      FourThresholdPolicy.labels Y gamma a zeta beta K₀ n v := by
  induction n with
  | zero => exact ⟨rfl, hLK⟩
  | succ n ih =>
    have ht : FourThresholdPolicy.times X gamma a zeta beta L₀ (n+1) ω =
        FourThresholdPolicy.times Y gamma a zeta beta K₀ (n+1) v := by
      change ThresholdHittingPolicy.hitAfterStopping X
        (FourThresholdPolicy.exitSet gamma a zeta beta
          (FourThresholdPolicy.labels X gamma a zeta beta L₀ n ω))
        (FourThresholdPolicy.times X gamma a zeta beta L₀ n) ω =
        ThresholdHittingPolicy.hitAfterStopping Y
        (FourThresholdPolicy.exitSet gamma a zeta beta
          (FourThresholdPolicy.labels Y gamma a zeta beta K₀ n v))
        (FourThresholdPolicy.times Y gamma a zeta beta K₀ n) v
      rw [ih.2]
      exact hitAfterStopping_path_congr hXY _ ih.1
    refine ⟨ht, ?_⟩
    change FourThresholdPolicy.nextMode gamma
      (FourThresholdPolicy.labels X gamma a zeta beta L₀ n ω)
      (X (FourThresholdPolicy.times X gamma a zeta beta L₀ (n+1) ω).untopA ω) =
      FourThresholdPolicy.nextMode gamma
      (FourThresholdPolicy.labels Y gamma a zeta beta K₀ n v)
      (Y (FourThresholdPolicy.times Y gamma a zeta beta K₀ (n+1) v).untopA v)
    rw [ih.2, ht, hXY]

theorem process_path_congr {L₀ : Ω → Fin 3} {K₀ : Λ → Fin 3}
    {ω : Ω} {v : Λ} (hXY : ∀ t, X t ω = Y t v) (hLK : L₀ ω = K₀ v) (t : ℝ≥0) :
    FourThresholdPolicy.process X gamma a zeta beta L₀ t ω =
      FourThresholdPolicy.process Y gamma a zeta beta K₀ t v := by
  have he : SwitchingCount.indices (FourThresholdPolicy.times X gamma a zeta beta L₀) t ω =
      SwitchingCount.indices (FourThresholdPolicy.times Y gamma a zeta beta K₀) t v := by
    ext n
    change (1 ≤ n ∧ _ ≤ _) ↔ (1 ≤ n ∧ _ ≤ _)
    rw [(history_path_congr gamma a zeta beta hXY hLK n).1]
  have hc : SwitchingCount.count (FourThresholdPolicy.times X gamma a zeta beta L₀) t ω =
      SwitchingCount.count (FourThresholdPolicy.times Y gamma a zeta beta K₀) t v := by
    unfold SwitchingCount.count
    rw [he]
  change FourThresholdPolicy.labels X gamma a zeta beta L₀
    (SwitchingCount.count (FourThresholdPolicy.times X gamma a zeta beta L₀) t ω) ω = _
  rw [hc]
  exact (history_path_congr gamma a zeta beta hXY hLK _).2

theorem occupation_path_congr {L₀ : Ω → Fin 3} {K₀ : Λ → Fin 3}
    {ω : Ω} {v : Λ} (hXY : ∀ t, X t ω = Y t v) (hLK : L₀ ω = K₀ v) (t : ℝ≥0) :
    FourThresholdOccupationPath.occupation X gamma a zeta beta L₀ t ω =
      FourThresholdOccupationPath.occupation Y gamma a zeta beta K₀ t v := by
  apply intervalIntegral.integral_congr
  intro r _
  unfold FourThresholdOccupationPath.rate
  change (if FourThresholdPolicy.process X gamma a zeta beta L₀ r.toNNReal ω = 2 then (1 : ℝ) else 0) =
    (if FourThresholdPolicy.process Y gamma a zeta beta K₀ r.toNNReal v = 2 then 1 else 0)
  rw [process_path_congr gamma a zeta beta hXY hLK]

/-- Finite representative of actual high occupation before the first beta hit. -/
def untilUpper (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (ω : Ω) : ℝ := FourThresholdOccupationPath.occupation X gamma a zeta beta L₀
      ((hittingAfter X {beta} 0 ω).untopD 0) ω

theorem untilUpper_bounds (L₀ : Ω → Fin 3) (ω : Ω) :
    0 ≤ untilUpper X gamma a zeta beta L₀ ω ∧
      untilUpper X gamma a zeta beta L₀ ω ≤ (((hittingAfter X {beta} 0 ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) :=
  FourThresholdOccupationPath.occupation_bounds gamma a zeta beta L₀ _ ω

theorem untilUpper_path_congr {L₀ : Ω → Fin 3} {K₀ : Λ → Fin 3}
    {ω : Ω} {v : Λ} (hXY : ∀ t, X t ω = Y t v) (hLK : L₀ ω = K₀ v) :
    untilUpper X gamma a zeta beta L₀ ω = untilUpper Y gamma a zeta beta K₀ v := by
  unfold untilUpper
  rw [hittingAfter_path_congr hXY {beta} 0]
  exact occupation_path_congr gamma a zeta beta hXY hLK _

/-- An explicit whole-path functional, usable in stopping-time independence. -/
def functional (gamma a zeta beta : ℝ) (k : Fin 3) (w : ℝ≥0 → ℝ) : ℝ :=
  untilUpper (fun (t : ℝ≥0) (_ : Unit) => w t) gamma a zeta beta (fun _ => k) ()

theorem functional_eq (k : Fin 3) (ω : Ω) :
    functional gamma a zeta beta k (fun t => X t ω) =
      untilUpper X gamma a zeta beta (fun _ => k) ω :=
  untilUpper_path_congr gamma a zeta beta (fun _ => rfl) rfl

omit gamma a zeta beta in
/-- Starting before a finite first hit does not change its endpoint. -/
theorem hittingAfter_eq_first {A : Set ℝ} (hA : IsClosed A)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {s T : ℝ≥0}
    (hT : hittingAfter X A 0 ω = (T : WithTop ℝ≥0)) (hs : s ≤ T) :
    hittingAfter X A s ω = (T : WithTop ℝ≥0) := by
  have hstate := ThresholdHittingPolicy.finite_hittingAfter_mem hA hX hT
  have hle : hittingAfter X A s ω ≤ (T : WithTop ℝ≥0) := hittingAfter_le_of_mem hs hstate
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have hstate' := ThresholdHittingPolicy.finite_hittingAfter_mem hA hX ht.symm
  have hrev : hittingAfter X A 0 ω ≤ (t : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem bot_le hstate'
  rw [hT, ht] at hrev
  exact le_antisymm hle hrev

omit gamma a zeta beta in
/-- The remaining finite first-hit duration is the literal first hit on the
translated path. -/
theorem shifted_first_hit {A : Set ℝ} (hA : IsClosed A)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0) {ω : Ω} {T : ℝ≥0}
    (hT : hittingAfter X A 0 ω = (T : WithTop ℝ≥0)) (hs : s ω ≤ T) :
    hittingAfter (ThresholdCycleShift.shift X s) A 0 ω = ((T-s ω : ℝ≥0) : WithTop ℝ≥0) := by
  have he := ThresholdCycleShift.hittingAfter_shift hX s hA 0 ω
  simp only [add_zero] at he
  rw [hittingAfter_eq_first hA hX hT hs] at he
  apply WithTop.add_left_cancel (x := (s ω : WithTop ℝ≥0)) WithTop.coe_ne_top
  rw [← he, ← WithTop.coe_add, add_tsub_cancel_of_le hs]

/-- The actual first-switch renewal identity stopped at the actual first
upper hit. No desired occupation equality is assumed. -/
theorem first_switch_renewal (L₀ : Ω → Fin 3)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0) {ω : Ω} {T : ℝ≥0}
    (hs : FourThresholdPolicy.times X gamma a zeta beta L₀ 1 ω = (s ω : WithTop ℝ≥0))
    (hT : hittingAfter X {beta} 0 ω = (T : WithTop ℝ≥0)) (hsT : s ω ≤ T) :
    untilUpper X gamma a zeta beta L₀ ω = (if L₀ ω = 2 then (s ω : ℝ) else 0) +
      untilUpper (ThresholdCycleShift.shift X s) gamma a zeta beta
        (FourThresholdPolicy.labels X gamma a zeta beta L₀ 1) ω := by
  have hshift := shifted_first_hit isClosed_singleton hX s hT hsT
  have hi := FourThresholdOccupationPath.first_switch_split gamma a zeta beta L₀
    hga haz hzb hX s hs (T-s ω)
  simpa only [untilUpper, hT, hshift, WithTop.untopD_coe, add_tsub_cancel_of_le hsT] using hi

/-- The first middle-mode intervention is the literal two-sided hit. -/
theorem first_middle_time (ω : Ω) :
    FourThresholdPolicy.times X gamma a zeta beta (fun _ => 1) 1 ω =
      hittingAfter X {gamma,beta} 0 ω := by
  change ThresholdHittingPolicy.hitAfterStopping X
    (FourThresholdPolicy.exitSet gamma a zeta beta 1) (fun _ => (0 : ℝ≥0)) ω = _
  rw [FourThresholdCyclePath.exitSet_one]
  exact ThresholdHittingPolicy.hitAfterStopping_of_coe _ rfl

private theorem first_middle_le_upper (ω : Ω) :
    FourThresholdPolicy.times X gamma a zeta beta (fun _ => 1) 1 ω ≤
      hittingAfter X {beta} 0 ω := by
  rw [first_middle_time]
  apply hittingAfter_apply_anti X 0 ω
  intro y hy
  simp only [mem_singleton_iff] at hy
  simp [hy]

/-- Successful first upper exit spends no time in the high label. -/
theorem middle_success
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {s : ℝ≥0}
    (hs : FourThresholdPolicy.times X gamma a zeta beta (fun _ => 1) 1 ω =
      (s : WithTop ℝ≥0)) (hupper : X s ω = beta) :
    untilUpper X gamma a zeta beta (fun _ => 1) ω = 0 := by
  have hle : hittingAfter X {beta} 0 ω ≤ (s : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem bot_le hupper
  have hrev := first_middle_le_upper (X := X) gamma a zeta beta ω
  rw [hs] at hrev
  have hH := le_antisymm hle hrev
  unfold untilUpper
  rw [hH, WithTop.untopD_coe,
    FourThresholdOccupationPath.occupation_first gamma a zeta beta (fun _ => 1)
      hga haz hzb hX hs]
  norm_num

/-- On a lower first exit, the remaining high occupation is exactly that of
the actual restarted high-mode policy. -/
theorem middle_failure
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0) {ω : Ω} {T : ℝ≥0}
    (hs : FourThresholdPolicy.times X gamma a zeta beta (fun _ => 1) 1 ω =
      (s ω : WithTop ℝ≥0)) (hlower : X (s ω) ω = gamma)
    (hT : hittingAfter X {beta} 0 ω = (T : WithTop ℝ≥0)) :
    untilUpper X gamma a zeta beta (fun _ => 1) ω =
      untilUpper (ThresholdCycleShift.shift X s) gamma a zeta beta (fun _ => 2) ω := by
  have hle := first_middle_le_upper (X := X) gamma a zeta beta ω
  rw [hs, hT] at hle
  have hsT := WithTop.coe_le_coe.mp hle
  have hl : FourThresholdPolicy.labels X gamma a zeta beta (fun _ => 1) 1 ω = 2 := by
    change FourThresholdPolicy.nextLabel X gamma a zeta beta (fun _ => 1)
      (fun _ => (0 : ℝ≥0)) ω = 2
    rw [FourThresholdPolicy.nextLabel_of_finite gamma a zeta beta (fun _ => 1)
      (S := fun _ => (0 : ℝ≥0)) hs]
    simp [FourThresholdPolicy.nextMode, hlower]
  have hi := first_switch_renewal gamma a zeta beta (fun _ => 1)
    hga haz hzb hX s hs hT hsT
  have hi' : untilUpper X gamma a zeta beta (fun _ => 1) ω =
      untilUpper (ThresholdCycleShift.shift X s) gamma a zeta beta
        (FourThresholdPolicy.labels X gamma a zeta beta (fun _ => 1) 1) ω := by
    simpa using hi
  exact hi'.trans (untilUpper_path_congr gamma a zeta beta (fun _ => rfl) hl)

/-- The first high-mode leg contributes its literal upward hitting duration;
its continuation is the actual restarted middle-mode policy. -/
theorem high_restart
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0) {ω : Ω} {T : ℝ≥0}
    (hinit : X 0 ω ≤ zeta)
    (hs : FourThresholdPolicy.times X gamma a zeta beta (fun _ => 2) 1 ω =
      (s ω : WithTop ℝ≥0))
    (hT : hittingAfter X {beta} 0 ω = (T : WithTop ℝ≥0)) :
    untilUpper X gamma a zeta beta (fun _ => 2) ω = (s ω : ℝ) +
      untilUpper (ThresholdCycleShift.shift X s) gamma a zeta beta (fun _ => 1) ω := by
  have hupper : X T ω = beta :=
    ThresholdHittingPolicy.finite_hittingAfter_mem isClosed_singleton hX hT
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ T)
    (hX ω).continuousOn (show zeta ∈ Icc (X 0 ω) (X T ω) from
      ⟨hinit, by rw [hupper]; exact hzb.le⟩)
  have hle : FourThresholdPolicy.times X gamma a zeta beta (fun _ => 2) 1 ω ≤
      (T : WithTop ℝ≥0) := by
    rw [FourThresholdCycleRotation.first_time]
    rw [ThresholdHittingPolicy.hitAfterStopping_of_coe (X := X)
      (S := fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) (ω := ω) {zeta} rfl]
    exact (hittingAfter_le_of_mem hr.1 (show X r ω ∈ ({zeta} : Set ℝ) from heq)).trans
      (WithTop.coe_le_coe.mpr hr.2)
  rw [hs] at hle
  have hi := first_switch_renewal gamma a zeta beta (fun _ => 2)
    hga haz hzb hX s hs hT (WithTop.coe_le_coe.mp hle)
  simpa only [ite_true, FourThresholdCycleRotation.first_label] using hi

section Measurability
variable {mΩ : MeasurableSpace Ω}

theorem untilUpper_measurable (L₀ : Ω → Fin 3)
    (hH : Measurable (hittingAfter X {beta} 0))
    (hτ : ∀ n, 1 ≤ n → Measurable (FourThresholdPolicy.times X gamma a zeta beta L₀ n))
    (hι : ∀ n, Measurable (FourThresholdPolicy.labels X gamma a zeta beta L₀ n)) :
    Measurable (untilUpper X gamma a zeta beta L₀) :=
  FourThresholdOccupationPath.occupation_measurable gamma a zeta beta L₀ (hH.untopD 0) hτ hι

end Measurability
end ItoPort.FourThresholdOccupationRenewal
