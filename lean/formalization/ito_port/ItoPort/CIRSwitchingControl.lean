import ItoPort.CIRConstructedProcess
import ItoPort.SwitchingPolicyRepair
import ItoPort.SwitchingRewardIntegrability

/-!
# The actual CIR switching-control class and expected long-run objective

Policies are stopping times in the supplied filtration with labels measurable
at those times. Ordering and nonaccumulation are almost-sure requirements.
Positive indices include time-zero and simultaneous interventions, each
charged once. The initial label is specified separately from those switches.

The state is an actual `CIRConstructedProcess.Solution`. The objective uses
the one-sided extended expectation, so policies with infinite expected switch
count are retained and assigned their actual minus-infinite payoff.
This module defines the full stochastic optimization problem; it does not
assert an upper verification theorem or attainment.
-/

noncomputable section
namespace ItoPort.CIRSwitchingControl

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [MeasurableSpace Label]

/-- The manuscript's admissible class, without a finite expected-count
restriction. Index zero is the fixed initial condition, never a charged switch. -/
structure Policy (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Label) where
  times : ℕ → Ω → WithTop ℝ≥0
  labels : ℕ → Ω → Label
  initial_time : ∀ ω, times 0 ω = 0
  initial_label : ∀ ω, labels 0 ω = initialLabel
  stopping : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (times n)
  label_measurable : ∀ n (hn : 1 ≤ n),
    Measurable[(stopping n hn).measurableSpace] (labels n)
  ordered : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => times (n + 1) ω)
  no_accumulation : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation times ω
  changes_label : ∀ᵐ ω ∂μ, ∀ n : ℕ, times (n + 1) ω < ⊤ →
    labels (n + 1) ω ≠ labels n ω

namespace Policy

variable {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : Label}
  (p : Policy (μ := μ) 𝓕 initialLabel)

theorem initial_measurable : Measurable[𝓕 0] (p.labels 0) := by
  have he : p.labels 0 = fun _ => initialLabel := funext p.initial_label
  rw [he]
  exact measurable_const

theorem times_measurable (n : ℕ) (hn : 1 ≤ n) : Measurable (p.times n) :=
  (p.stopping n hn).measurable'

theorem labels_measurable (n : ℕ) : Measurable (p.labels n) := by
  cases n with
  | zero => exact p.initial_measurable.mono (𝓕.le 0) le_rfl
  | succ n =>
    exact (p.label_measurable (n + 1) (by omega)).mono
      (p.stopping (n + 1) (by omega)).measurableSpace_le le_rfl

def process : ℝ≥0 → Ω → Label := SwitchingLabel.process p.times p.labels

theorem process_measurable : Measurable (Function.uncurry p.process) :=
  SwitchingLabel.measurable_uncurry_process p.times p.labels
    p.times_measurable p.labels_measurable

theorem finite_indices (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, (SwitchingCount.indices p.times T ω).Finite :=
  p.no_accumulation.mono fun _ hω => SwitchingCount.finite_indices hω T

/-- A genuine policy that never intervenes. The label-change requirement is
vacuous because every positive intervention time is infinite. -/
def hold (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Label) : Policy (μ := μ) 𝓕 initialLabel where
  times := fun n _ => if n = 0 then 0 else ⊤
  labels := fun _ _ => initialLabel
  initial_time := by simp
  initial_label := fun _ => rfl
  stopping := by
    intro n hn t
    simp only [show n ≠ 0 by omega, ite_false, WithTop.not_top_le_coe, Set.ofPred_false]
    exact @MeasurableSet.empty Ω (𝓕 t)
  label_measurable := fun _ _ => measurable_const
  ordered := ae_of_all _ (fun _ n m _ => by simp)
  no_accumulation := ae_of_all _ (fun _ T => ⟨0, fun m _ => by
    simpa only [Nat.add_one_ne_zero, ite_false] using WithTop.coe_lt_top T⟩)
  changes_label := ae_of_all _ (fun _ n hn => by simp at hn)

theorem hold_count (𝓕 : Filtration ℝ≥0 mΩ) (i : Label) (T : ℝ≥0) (ω : Ω) :
    SwitchingCount.count (hold (μ := μ) 𝓕 i).times T ω = 0 := by
  have he : SwitchingCount.indices (hold (μ := μ) 𝓕 i).times T ω = ∅ := by
    ext n
    simp only [SwitchingCount.indices, Set.mem_ofPred_eq, hold, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hn
    simp only [show n ≠ 0 by omega, ite_false, WithTop.not_top_le_coe, not_false_eq_true]
  simp only [SwitchingCount.count, he, Set.ncard_empty]

theorem hold_process (𝓕 : Filtration ℝ≥0 mΩ) (i : Label) (t : ℝ≥0) (ω : Ω) :
    (hold (μ := μ) 𝓕 i).process t ω = i := rfl

end Policy

variable [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label]

variable {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
  {F x : ℝ} (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (level fee : Label → ℝ) (eta cost : ℝ) (hcost : 0 ≤ cost)
  {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : Label}

/-- Expected net running reward at the deterministic horizon, including all
actual positive-index interventions in the closed interval `[0,T]`. -/
def finiteGain (p : Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0) : EReal :=
  SwitchingRewardIntegrability.expectedGain level fee eta p.times p.times_measurable
    p.process S.process p.process_measurable S.measurable S.integrable_prod cost hcost T

/-- The deterministic-time liminf in the paper, with the full count class retained. -/
def gain (p : Policy (μ := μ) 𝓕 initialLabel) : EReal :=
  liminf (fun T : ℝ => finiteGain S level fee eta cost hcost p T.toNNReal / (T : EReal)) atTop

/-- Supremum over actual admissible stopping-time policies in the given filtration. -/
def value (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Label) : EReal :=
  ⨆ p : Policy (μ := μ) 𝓕 initialLabel, gain S level fee eta cost hcost p

theorem gain_le_value (p : Policy (μ := μ) 𝓕 initialLabel) :
    gain S level fee eta cost hcost p ≤ value S level fee eta cost hcost 𝓕 initialLabel :=
  le_iSup (fun p => gain S level fee eta cost hcost p) p

/-- A verification bound for every actual policy passes to the supremum. -/
theorem value_le {g : EReal}
    (h : ∀ p : Policy (μ := μ) 𝓕 initialLabel, gain S level fee eta cost hcost p ≤ g) :
    value S level fee eta cost hcost 𝓕 initialLabel ≤ g :=
  iSup_le h

omit hcost in
/-- Policies with infinite expected count at one finite horizon remain in
the class and have minus-infinite long-run gain. -/
theorem gain_eq_bot_of_infinite_count (hc : 0 < cost)
    (p : Policy (μ := μ) 𝓕 initialLabel) {T : ℝ≥0}
    (hN : (∫⁻ ω, (SwitchingCount.count p.times T ω : ℝ≥0∞) ∂μ) = ∞) :
    gain S level fee eta cost hc.le p = ⊥ :=
  SwitchingRewardIntegrability.liminf_process_expectedGain_eq_bot level fee eta
    p.times p.labels p.times_measurable p.labels_measurable p.finite_indices
    S.process S.measurable S.integrable_prod hc hN

/-- In the integrable-count branch the extended objective agrees exactly
with the ordinary expected net payoff. -/
theorem finiteGain_eq_integral (p : Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0)
    (hN : Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) :
    finiteGain S level fee eta cost hcost p T =
      ((∫ ω, SwitchingRewardIntegrability.runningReward level fee eta
        p.process S.process T ω - cost * (SwitchingCount.count p.times T ω : ℝ) ∂μ : ℝ) :
          EReal) := by
  have hR := SwitchingRewardIntegrability.runningReward_integrable level fee eta
    p.process_measurable S.measurable T (S.integrable_prod T)
  exact ExtendedPayoff.expectation_eq_integral (hR.sub (hN.const_mul cost))

end ItoPort.CIRSwitchingControl
