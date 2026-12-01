import Switching.CalibratedFeedback
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# A measurable calibrated selector with a fixed tie order

Unlike the arbitrary-choice selector in `CalibratedFeedback`, this rule scans
a fixed finite list and selects the first saturated target. Its state sections
are measurable, and with a finite discrete label space the full stationary
rule is jointly measurable. A sorted enumeration gives the least saturated
label, as in v5.5 Supplement Lemma `lem:feedback` (a).

The strip, continuity, and positive cost remain explicit assumptions. This
module does not construct stochastic switching times or prove expected-count
integrability or CIR optimality.
-/

namespace Switching.MeasurableFeedback

open Set CalibratedFeedback

variable {ι X : Type*}

/-- Scan a fixed target order, returning the current label if none saturates. -/
noncomputable def orderedSelector (h : ι → X → ℝ) (cost : ℝ) (i : ι) :
    List ι → X → ι
  | [], _ => i
  | j :: js, x => by
      classical
      exact if h j x = h i x + cost then j else orderedSelector h cost i js x

theorem stays_of_no_saturation (h : ι → X → ℝ) (cost : ℝ) (i : ι)
    (targets : List ι) (x : X)
    (hnone : ∀ j ∈ targets, h j x ≠ h i x + cost) :
    orderedSelector h cost i targets x = i := by
  induction targets with
  | nil => rfl
  | cons j js ih =>
      rw [orderedSelector, ite_eq_right (hnone j (by simp))]
      exact ih (fun k hk => hnone k (by simp [hk]))

theorem calibrated_of_exists (h : ι → X → ℝ) (cost : ℝ) (i : ι)
    (targets : List ι) (x : X)
    (hsome : ∃ j ∈ targets, h j x = h i x + cost) :
    h (orderedSelector h cost i targets x) x = h i x + cost := by
  classical
  induction targets with
  | nil => simp at hsome
  | cons j js ih =>
      by_cases hj : h j x = h i x + cost
      · simp [orderedSelector, hj]
      · rw [orderedSelector, ite_eq_right hj]
        apply ih
        rcases hsome with ⟨k, hk, hs⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (hj hs).elim
        · exact ⟨k, hk, hs⟩

theorem calibrated_when_changed (h : ι → X → ℝ) (cost : ℝ) (i : ι)
    (targets : List ι) (x : X)
    (hne : orderedSelector h cost i targets x ≠ i) :
    h (orderedSelector h cost i targets x) x = h i x + cost := by
  classical
  by_cases hs : ∃ j ∈ targets, h j x = h i x + cost
  · exact calibrated_of_exists h cost i targets x hs
  · exact (hne (stays_of_no_saturation h cost i targets x
      (by simpa only [not_exists, not_and] using hs))).elim

theorem least_saturated [LinearOrder ι] (h : ι → X → ℝ) (cost : ℝ) (i : ι)
    (targets : List ι) (x : X) (horder : targets.Pairwise (· ≤ ·))
    {j : ι} (hj : j ∈ targets) (hsat : h j x = h i x + cost) :
    orderedSelector h cost i targets x ≤ j := by
  classical
  induction targets with
  | nil => simp at hj
  | cons k ks ih =>
      rcases List.pairwise_cons.mp horder with ⟨hfirst, htail⟩
      by_cases hk : h k x = h i x + cost
      · rw [orderedSelector, ite_eq_left hk]
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_refl _
        · exact hfirst j hj
      · rw [orderedSelector, ite_eq_right hk]
        rcases List.mem_cons.mp hj with rfl | hj
        · exact (hk hsat).elim
        · exact ih htail hj

theorem stays_on_continuation (h : ι → X → ℝ) (cost : ℝ) (i : ι)
    (targets : List ι) (x : X) (hc : InContinuation h cost x i) :
    orderedSelector h cost i targets x = i := by
  apply stays_of_no_saturation
  intro j _
  exact ne_of_lt (hc j)

theorem in_continuation (h : ι → X → ℝ) (cost : ℝ) (i : ι)
    (targets : List ι) (hcomplete : ∀ j, j ∈ targets) (x : X)
    (hcost : 0 < cost) (hstrip : Strip h cost x) :
    InContinuation h cost x (orderedSelector h cost i targets x) := by
  classical
  by_cases hs : ∃ j, h j x = h i x + cost
  · obtain ⟨j, hj⟩ := hs
    exact calibrated_enters_continuation hcost hstrip
      (calibrated_of_exists h cost i targets x ⟨j, hcomplete j, hj⟩)
  · have hc := (continuation_iff_no_saturated_target hstrip).2 hs
    rwa [stays_on_continuation h cost i targets x hc]

theorem eq_self_iff_continuation (h : ι → X → ℝ) (cost : ℝ) (i : ι)
    (targets : List ι) (hcomplete : ∀ j, j ∈ targets) (x : X)
    (hcost : 0 < cost) (hstrip : Strip h cost x) :
    orderedSelector h cost i targets x = i ↔ InContinuation h cost x i := by
  constructor
  · intro heq
    have hc := in_continuation h cost i targets hcomplete x hcost hstrip
    rwa [heq] at hc
  · exact stays_on_continuation h cost i targets x

theorem idempotent (h : ι → X → ℝ) (cost : ℝ) (i : ι)
    (targets : List ι) (hcomplete : ∀ j, j ∈ targets) (x : X)
    (hcost : 0 < cost) (hstrip : Strip h cost x) :
    orderedSelector h cost (orderedSelector h cost i targets x) targets x =
      orderedSelector h cost i targets x :=
  stays_on_continuation h cost _ targets x
    (in_continuation h cost i targets hcomplete x hcost hstrip)

theorem maximizes_when_changed (h : ι → X → ℝ) (cost : ℝ) (i : ι)
    (targets : List ι) (x : X) (hstrip : Strip h cost x)
    (hne : orderedSelector h cost i targets x ≠ i) :
    IsMaximizer h x (orderedSelector h cost i targets x) :=
  calibrated_maximizes hstrip (calibrated_when_changed h cost i targets x hne)

theorem measurable_section [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace ι]
    (h : ι → X → ℝ) (cost : ℝ) (i : ι) (targets : List ι)
    (hcont : ∀ j, Continuous (h j)) :
    Measurable (orderedSelector h cost i targets) := by
  classical
  induction targets with
  | nil => exact measurable_const
  | cons j js ih =>
      have hs : MeasurableSet {x | h j x = h i x + cost} :=
        (isClosed_eq (hcont j) ((hcont i).add continuous_const)).measurableSet
      exact Measurable.ite hs measurable_const ih

/-- Joint measurability in the state and the current (discrete) label. -/
theorem measurable_rule [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι]
    (h : ι → X → ℝ) (cost : ℝ) (targets : List ι)
    (hcont : ∀ j, Continuous (h j)) :
    Measurable (fun p : X × ι => orderedSelector h cost p.2 targets p.1) := by
  apply measurable_from_prod_countable_left
  intro i
  exact measurable_section h cost i targets hcont

theorem switching_set_isClosed [Finite ι] [TopologicalSpace X]
    (h : ι → X → ℝ) (cost : ℝ) (i : ι) (targets : List ι)
    (hcomplete : ∀ j, j ∈ targets) (hcost : 0 < cost)
    (hstrip : ∀ x, Strip h cost x) (hcont : ∀ j, Continuous (h j)) :
    IsClosed {x | orderedSelector h cost i targets x ≠ i} := by
  have heq : {x | orderedSelector h cost i targets x ≠ i} =
      {x | ¬ InContinuation h cost x i} := by
    ext x
    exact not_congr (eq_self_iff_continuation h cost i targets hcomplete x hcost (hstrip x))
  rw [heq]
  exact CalibratedFeedback.switching_set_isClosed h cost hcont i

/-- The paper's least-target rule for a finite ordered menu. -/
noncomputable def leastSelector [Fintype ι] [LinearOrder ι]
    (h : ι → X → ℝ) (cost : ℝ) (x : X) (i : ι) : ι :=
  orderedSelector h cost i (Finset.univ.sort (· ≤ ·)) x

theorem leastSelector_le_saturated [Fintype ι] [LinearOrder ι]
    (h : ι → X → ℝ) (cost : ℝ) (x : X) (i j : ι)
    (hsat : h j x = h i x + cost) : leastSelector h cost x i ≤ j := by
  apply least_saturated h cost i _ x (Finset.pairwise_sort _ _)
  · simp
  · exact hsat

theorem leastSelector_calibrated_when_changed [Fintype ι] [LinearOrder ι]
    (h : ι → X → ℝ) (cost : ℝ) (x : X) (i : ι)
    (hne : leastSelector h cost x i ≠ i) :
    h (leastSelector h cost x i) x = h i x + cost :=
  calibrated_when_changed h cost i _ x hne

theorem leastSelector_in_continuation [Fintype ι] [LinearOrder ι]
    (h : ι → X → ℝ) (cost : ℝ) (x : X) (i : ι)
    (hcost : 0 < cost) (hstrip : Strip h cost x) :
    InContinuation h cost x (leastSelector h cost x i) :=
  in_continuation h cost i _ (by simp) x hcost hstrip

theorem leastSelector_eq_self_iff [Fintype ι] [LinearOrder ι]
    (h : ι → X → ℝ) (cost : ℝ) (x : X) (i : ι)
    (hcost : 0 < cost) (hstrip : Strip h cost x) :
    leastSelector h cost x i = i ↔ InContinuation h cost x i :=
  eq_self_iff_continuation h cost i _ (by simp) x hcost hstrip

theorem leastSelector_idempotent [Fintype ι] [LinearOrder ι]
    (h : ι → X → ℝ) (cost : ℝ) (x : X) (i : ι)
    (hcost : 0 < cost) (hstrip : Strip h cost x) :
    leastSelector h cost x (leastSelector h cost x i) = leastSelector h cost x i :=
  idempotent h cost i _ (by simp) x hcost hstrip

theorem leastSelector_maximizes_when_changed [Fintype ι] [LinearOrder ι]
    (h : ι → X → ℝ) (cost : ℝ) (x : X) (i : ι)
    (hstrip : Strip h cost x) (hne : leastSelector h cost x i ≠ i) :
    IsMaximizer h x (leastSelector h cost x i) :=
  maximizes_when_changed h cost i _ x hstrip hne

theorem leastSelector_measurable [Fintype ι] [LinearOrder ι]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (h : ι → X → ℝ) (cost : ℝ) (hcont : ∀ j, Continuous (h j)) :
    Measurable (fun p : X × ι => leastSelector h cost p.1 p.2) :=
  measurable_rule h cost _ hcont

theorem leastSelector_switching_set_isClosed [Fintype ι] [LinearOrder ι]
    [TopologicalSpace X] (h : ι → X → ℝ) (cost : ℝ) (i : ι)
    (hcost : 0 < cost) (hstrip : ∀ x, Strip h cost x)
    (hcont : ∀ j, Continuous (h j)) :
    IsClosed {x | leastSelector h cost x i ≠ i} :=
  switching_set_isClosed h cost i _ (by simp) hcost hstrip hcont

end Switching.MeasurableFeedback
