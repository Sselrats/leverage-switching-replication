import ItoPort.ThresholdHittingPolicy

/-!
# Exact shift identities for sequential threshold cycles

These are pathwise identities for the existing extended hitting-time
recursion. Infinity remains absorbing. No recurrence, restart law or
independence assumption is used in these deterministic identities.
-/

noncomputable section
namespace ItoPort.ThresholdCycleShift
open MeasureTheory Set
open scoped NNReal

variable {Ω : Type*} {X Y : ℝ≥0 → Ω → ℝ}

/-- Translate each path by a finite, possibly random, start. -/
def shift (X : ℝ≥0 → Ω → ℝ) (s : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X (s ω + t) ω

theorem shift_continuous (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) (ω : Ω) : Continuous (fun t => shift X s t ω) :=
  (hX ω).comp (continuous_const.add continuous_id)

/-- Equality of whole paths gives equality of their literal first hits. -/
theorem hittingAfter_congr {ω : Ω} (hXY : ∀ t, X t ω = Y t ω)
    (A : Set ℝ) (a : ℝ≥0) : hittingAfter X A a ω = hittingAfter Y A a ω := by
  have he : (∃ j, a ≤ j ∧ X j ω ∈ A) = (∃ j, a ≤ j ∧ Y j ω ∈ A) := by
    apply propext
    exact exists_congr fun j => by rw [hXY j]
  unfold hittingAfter
  rw [he]
  split_ifs
  · congr 2
    ext t
    change (a ≤ t ∧ X t ω ∈ A) ↔ (a ≤ t ∧ Y t ω ∈ A)
    rw [hXY t]
  · rfl

/-- The exceptional value infinity is preserved under path translation. -/
theorem hittingAfter_shift_top_iff (s : Ω → ℝ≥0) (A : Set ℝ)
    (a : ℝ≥0) (ω : Ω) :
    hittingAfter X A (s ω + a) ω = ⊤ ↔ hittingAfter (shift X s) A a ω = ⊤ := by
  rw [hittingAfter_eq_top_iff, hittingAfter_eq_top_iff]
  constructor
  · intro h t hat
    exact h (s ω + t) (by gcongr)
  · intro h t hat
    have hst : s ω ≤ t := (le_add_of_nonneg_right (bot_le : (0 : ℝ≥0) ≤ a)).trans hat
    have ha : a ≤ t - s ω := (le_tsub_iff_left hst).mpr hat
    simpa only [shift, add_tsub_cancel_of_le hst] using h (t - s ω) ha

/-- Literal first-hit translation for continuous paths and closed targets. -/
theorem hittingAfter_shift (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) {A : Set ℝ} (hA : IsClosed A) (a : ℝ≥0) (ω : Ω) :
    hittingAfter X A (s ω + a) ω =
      (s ω : WithTop ℝ≥0) + hittingAfter (shift X s) A a ω := by
  by_cases ht : hittingAfter X A (s ω + a) ω = ⊤
  · rw [ht, (hittingAfter_shift_top_iff s A a ω).mp ht, add_top]
  have hv : hittingAfter (shift X s) A a ω ≠ ⊤ :=
    fun h => ht ((hittingAfter_shift_top_iff s A a ω).mpr h)
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp ht
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hv
  have hsa : s ω + a ≤ u := WithTop.coe_le_coe.mp (by
    rw [hu]; exact le_hittingAfter ω)
  have hsu : s ω ≤ u := (le_add_of_nonneg_right (bot_le : (0 : ℝ≥0) ≤ a)).trans hsa
  have hav : a ≤ v := WithTop.coe_le_coe.mp (by
    rw [hv]; exact le_hittingAfter ω)
  have hXu : X u ω ∈ A := ThresholdHittingPolicy.finite_hittingAfter_mem hA hX hu.symm
  have hXv : X (s ω + v) ω ∈ A :=
    ThresholdHittingPolicy.finite_hittingAfter_mem hA (shift_continuous hX s) hv.symm
  have huv : u ≤ s ω + v := WithTop.coe_le_coe.mp (by
    rw [hu]
    exact hittingAfter_le_of_mem (by gcongr) hXv)
  have hvu : v ≤ u - s ω := WithTop.coe_le_coe.mp (by
    rw [hv]
    apply hittingAfter_le_of_mem ((le_tsub_iff_left hsu).mpr hsa)
    simpa only [shift, add_tsub_cancel_of_le hsu] using hXu)
  have heu : u = s ω + v := le_antisymm huv ((le_tsub_iff_left hsu).mp hvu)
  rw [← hu, ← hv, heu, WithTop.coe_add]

/-- Both the start and path of a sequential hit may be replaced by equal values. -/
theorem hitAfterStopping_congr {ω : Ω} (hXY : ∀ t, X t ω = Y t ω)
    (A : Set ℝ) {S T : Ω → WithTop ℝ≥0} (hST : S ω = T ω) :
    ThresholdHittingPolicy.hitAfterStopping X A S ω =
      ThresholdHittingPolicy.hitAfterStopping Y A T ω := by
  unfold ThresholdHittingPolicy.hitAfterStopping
  rw [hST]
  split_ifs
  · rfl
  · exact hittingAfter_congr hXY A _

/-- Whole-path equality propagates through every actual sequential target. -/
theorem timesFrom_congr {ω : Ω} (hXY : ∀ t, X t ω = Y t ω)
    (z : ℕ → ℝ) {S T : Ω → WithTop ℝ≥0} (hST : S ω = T ω) (n : ℕ) :
    ThresholdHittingPolicy.timesFrom X z S n ω =
      ThresholdHittingPolicy.timesFrom Y z T n ω := by
  induction n with
  | zero => exact hST
  | succ n ih => exact hitAfterStopping_congr hXY {z n} ih

/-- Every sequential hit after a finite start is that start plus the same
recursion on the shifted path, including paths whose later hit is infinite. -/
theorem timesFrom_shift (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) (z : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    ThresholdHittingPolicy.timesFrom X z (fun ω => (s ω : WithTop ℝ≥0)) n ω =
      (s ω : WithTop ℝ≥0) + ThresholdHittingPolicy.times (shift X s) z n ω := by
  induction n with
  | zero =>
    change (s ω : WithTop ℝ≥0) = (s ω : WithTop ℝ≥0) + ((0 : ℝ≥0) : WithTop ℝ≥0)
    rw [← WithTop.coe_add, add_zero]
  | succ n ih =>
    change ThresholdHittingPolicy.hitAfterStopping X {z n}
      (ThresholdHittingPolicy.timesFrom X z (fun ω => (s ω : WithTop ℝ≥0)) n) ω =
      (s ω : WithTop ℝ≥0) + ThresholdHittingPolicy.hitAfterStopping (shift X s) {z n}
        (ThresholdHittingPolicy.times (shift X s) z n) ω
    cases ht : ThresholdHittingPolicy.times (shift X s) z n ω with
    | top =>
      have hp : ThresholdHittingPolicy.timesFrom X z
          (fun ω => (s ω : WithTop ℝ≥0)) n ω = ⊤ := by rw [ih, ht, add_top]
      rw [ThresholdHittingPolicy.hitAfterStopping_of_top {z n} hp,
        ThresholdHittingPolicy.hitAfterStopping_of_top {z n} ht, add_top]
    | coe u =>
      have hp : ThresholdHittingPolicy.timesFrom X z
          (fun ω => (s ω : WithTop ℝ≥0)) n ω = ((s ω + u : ℝ≥0) : WithTop ℝ≥0) := by
        rw [ih, ht, WithTop.coe_add]
      rw [ThresholdHittingPolicy.hitAfterStopping_of_coe {z n} hp,
        ThresholdHittingPolicy.hitAfterStopping_of_coe {z n} ht]
      exact hittingAfter_shift hX s isClosed_singleton u ω

end ItoPort.ThresholdCycleShift
