import Switching.GammaStationarity
import Switching.OccupationGap

/-!
# Compact-test occupation balance

This file states the manuscript's labelwise weak balance using the actual
CIR differential operator and finite switching measures. Summing the
balances cancels all internal flows and proves weak stationarity of the
total occupation measure. Distinct compact tests also give the summed
bias-difference formula with the correct direction of each edge.

Weak stationarity is not uniqueness of the stationary measure, and this
file does not identify the marginal with the Gamma law or derive balance
from a stochastic policy. Extending the tests to compact C1,1 biases is a
separate analytic step.
-/

noncomputable section
namespace Switching.CompactBalance
open MeasureTheory Set
open scoped BigOperators

structure TestFunction where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ 2 toFun
  compact : HasCompactSupport toFun
  positive : tsupport toFun ⊆ Ioi 0

instance : CoeFun TestFunction (fun _ => ℝ → ℝ) := ⟨TestFunction.toFun⟩

theorem TestFunction.integrable (φ : TestFunction) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable φ μ := φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact

theorem TestFunction.generator_integrable (φ : TestFunction) (F : ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (GeneratorIdentity.generator F φ) μ :=
  (GammaStationarity.generator_continuous F φ.smooth).integrable_of_hasCompactSupport
    (GammaStationarity.generator_hasCompactSupport F φ.compact)

variable {Label : Type*} [Fintype Label] [DecidableEq Label]

def labelBalance (F : ℝ) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ) (i : Label) (φ : ℝ → ℝ) : ℝ :=
  (∫ x, GeneratorIdentity.generator F φ x ∂m i) +
    (∑ e, if e.val.2 = i then ∫ x, φ x ∂n e else 0) -
    (∑ e, if e.val.1 = i then ∫ x, φ x ∂n e else 0)

def Satisfies (F : ℝ) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ) : Prop :=
  ∀ i (φ : TestFunction), labelBalance F m n i φ = 0

/-- Each directed edge contributes target minus source after summing labels. -/
theorem sum_labelBalance (F : ℝ) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ) (h : Label → ℝ → ℝ)
    (hh : ∀ e i, Integrable (h i) (n e)) :
    (∑ i, labelBalance F m n i (h i)) =
      (∑ i, ∫ x, GeneratorIdentity.generator F (h i) x ∂m i) +
      (∑ e, ∫ x, OccupationGap.biasDifference h e x ∂n e) := by
  have hi : (∑ i, ∑ e, if e.val.2 = i then ∫ x, h i x ∂n e else 0) =
      ∑ e, ∫ x, h e.val.2 x ∂n e := by
    rw [Finset.sum_comm]
    simp
  have ho : (∑ i, ∑ e, if e.val.1 = i then ∫ x, h i x ∂n e else 0) =
      ∑ e, ∫ x, h e.val.1 x ∂n e := by
    rw [Finset.sum_comm]
    simp
  have hd : (∑ e, ∫ x, OccupationGap.biasDifference h e x ∂n e) =
      (∑ e, ∫ x, h e.val.2 x ∂n e) - (∑ e, ∫ x, h e.val.1 x ∂n e) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    exact integral_sub (hh e e.val.2) (hh e e.val.1)
  simp only [labelBalance, Finset.sum_sub_distrib, Finset.sum_add_distrib, hi, ho, hd]
  ring

theorem summed_tests (F : ℝ) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (hbalance : Satisfies F m n) (φ : Label → TestFunction) :
    (∑ i, ∫ x, GeneratorIdentity.generator F (φ i) x ∂m i) +
      (∑ e, ∫ x, OccupationGap.biasDifference (fun i => (φ i).toFun) e x ∂n e) = 0 := by
  rw [← sum_labelBalance F m n (fun i => (φ i).toFun)
    (fun e i => (φ i).integrable (n e))]
  exact Finset.sum_eq_zero fun i _ => hbalance i (φ i)

/-- Summing compact balance gives the weak stationary equation for the actual
total occupation measure, without an assumed invariant-law identification. -/
theorem marginal_weak_stationary (F : ℝ) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ)
    [∀ i, IsFiniteMeasure (m i)] [∀ e, IsFiniteMeasure (n e)]
    (hbalance : Satisfies F m n) (φ : TestFunction) :
    (∫ x, GeneratorIdentity.generator F φ x ∂(∑ i, m i)) = 0 := by
  rw [integral_finsetSum_measure (fun i _ => φ.generator_integrable F (m i))]
  have h := summed_tests F m n hbalance (fun _ => φ)
  simpa only [OccupationGap.biasDifference, sub_self, integral_zero, Finset.sum_const_zero,
    add_zero] using h

end Switching.CompactBalance
end
