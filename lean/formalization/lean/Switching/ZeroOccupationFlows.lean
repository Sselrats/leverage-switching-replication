import Switching.FlowRemoval
import Switching.CompactMeasureDetermination

/-!
# Zero occupation eliminates all incident optimal switching flows

The compact-test balance at a zero-occupation label determines equality of
its incoming and outgoing measures. Positive-state support matters here:
compact tests supported in `(0, ∞)` cannot detect boundary mass at zero.

The actual Radon–Nikodym bypass from `FlowRemoval` stays within the class
of finite, positive-state, compact-balanced flow vectors with the same
occupation. For positive flat cost, a nonzero incident measure would
strictly improve the objective. Consequently every incident edge of a
fixed-occupation optimizer vanishes as a measure.

No Gamma marginal, process realization, invariant-law theorem, or optimizer
existence theorem is assumed or asserted. In particular, the conclusion is
conditional on optimality in the stated measure-flow feasible class.
-/

noncomputable section
namespace Switching.ZeroOccupationFlows

open MeasureTheory OccupationGap FlowRemoval
open scoped BigOperators

variable {Label : Type*} [Fintype Label] [DecidableEq Label]

instance incoming_total_finite (n : Edge Label → Measure ℝ)
    [∀ e, IsFiniteMeasure (n e)] (k : Label) : IsFiniteMeasure (∑ i, incoming n k i) := by
  change IsFiniteMeasure (∑ i, matrix n i k)
  infer_instance

instance outgoing_total_finite (n : Edge Label → Measure ℝ)
    [∀ e, IsFiniteMeasure (n e)] (k : Label) : IsFiniteMeasure (∑ i, outgoing n k i) := by
  change IsFiniteMeasure (∑ i, matrix n k i)
  infer_instance

omit [Fintype Label] in
theorem matrix_positive (n : Edge Label → Measure ℝ)
    (hpos : ∀ e, ∀ᵐ x ∂n e, 0 < x) (i j : Label) :
    ∀ᵐ x ∂matrix n i j, 0 < x := by
  unfold matrix
  split_ifs with h
  · exact hpos ⟨(i, j), h⟩
  · simp

theorem incoming_positive (n : Edge Label → Measure ℝ) (k : Label)
    (hpos : ∀ e, ∀ᵐ x ∂n e, 0 < x) :
    ∀ᵐ x ∂(∑ i, incoming n k i), 0 < x := by
  rw [ae_finsetSum_measure_iff]
  exact fun i _ => matrix_positive n hpos i k

theorem outgoing_positive (n : Edge Label → Measure ℝ) (k : Label)
    (hpos : ∀ e, ∀ᵐ x ∂n e, 0 < x) :
    ∀ᵐ x ∂(∑ i, outgoing n k i), 0 < x := by
  rw [ae_finsetSum_measure_iff]
  exact fun i _ => matrix_positive n hpos k i

/-- Equality of the actual incident measures is derived from C² compact-test
balance and zero occupation, rather than supplied as a separate assumption. -/
theorem incident_measures_eq (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)] (k : Label)
    (hm : m k = 0) (hpos : ∀ e, ∀ᵐ x ∂n e, 0 < x)
    (hbalance : CompactBalance.Satisfies F m n) :
    (∑ i, incoming n k i) = ∑ i, outgoing n k i := by
  apply CompactMeasureDetermination.measure_eq_of_compact_tests
    (incoming_positive n k hpos) (outgoing_positive n k hpos)
  exact incident_test_equality F m n k hm hbalance

/-- The concrete modified vector is finite, has positive-state support,
satisfies the original compact balance, and removes every incident edge.
The occupation vector `m` itself is unchanged. -/
theorem bypass_feasible (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)] (k : Label)
    (hm : m k = 0) (hpos : ∀ e, ∀ᵐ x ∂n e, 0 < x)
    (hbalance : CompactBalance.Satisfies F m n) :
    let n' := modified n k (∑ i, incoming n k i)
    (∀ e, IsFiniteMeasure (n' e)) ∧
      (∀ e, ∀ᵐ x ∂n' e, 0 < x) ∧ CompactBalance.Satisfies F m n' ∧
        (∀ e, e.val.1 = k ∨ e.val.2 = k → n' e = 0) := by
  have heq := incident_measures_eq F m n k hm hpos hbalance
  exact ⟨modified_finite n k _ rfl heq.symm,
    modified_positive n k _ rfl heq.symm hpos,
    satisfies_preserved F m n k _ rfl heq.symm hbalance,
    modified_incident_zero n k _ rfl heq.symm⟩

/-- A nonzero incident edge at a zero-occupation label provides an actual
feasible switching vector with strictly larger objective. -/
theorem bypass_strictly_improves (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)] (k : Label)
    (hm : m k = 0) (hpos : ∀ e, ∀ᵐ x ∂n e, 0 < x)
    (hbalance : CompactBalance.Satisfies F m n)
    (R : Label → ℝ → ℝ) {cost : ℝ} (hcost : 0 < cost)
    (e : Edge Label) (he : e.val.1 = k ∨ e.val.2 = k) (hne : n e ≠ 0) :
    objective m n R cost < objective m (modified n k (∑ i, incoming n k i)) R cost := by
  have heq := incident_measures_eq F m n k hm hpos hbalance
  have ha : (∑ i, incoming n k i) ≠ 0 := by
    intro hz
    exact hne (incident_zero_of_common_zero n k hz (heq.symm.trans hz) e he)
  exact objective_strictly_improves m n k _ rfl heq.symm R hcost ha

/-- In the explicitly stated feasible measure-flow class, zero occupation
forces every incoming and outgoing switching measure to vanish. -/
theorem optimizer_incident_zero (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)] (k : Label)
    (hm : m k = 0) (hpos : ∀ e, ∀ᵐ x ∂n e, 0 < x)
    (hbalance : CompactBalance.Satisfies F m n)
    (R : Label → ℝ → ℝ) {cost : ℝ} (hcost : 0 < cost)
    (hoptimal : ∀ n' : Edge Label → Measure ℝ, (∀ e, IsFiniteMeasure (n' e)) →
      (∀ e, ∀ᵐ x ∂n' e, 0 < x) → CompactBalance.Satisfies F m n' →
        objective m n' R cost ≤ objective m n R cost) :
    ∀ e, e.val.1 = k ∨ e.val.2 = k → n e = 0 := by
  have heq := incident_measures_eq F m n k hm hpos hbalance
  have ha := supported_optimizer_common_measure_zero F m n k
    (∑ i, incoming n k i) rfl heq.symm R hcost hpos hbalance hoptimal
  exact incident_zero_of_common_zero n k ha (heq.symm.trans ha)

end Switching.ZeroOccupationFlows
end
