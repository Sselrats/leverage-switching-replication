import ItoPort.ActualCIRControl
import ItoPort.ControlCountRatePair

/-!
# Actual switching values and expected rates on an a.e.-continuous basis

The only path regularity input for the supplied filtered Brownian driver is
almost-everywhere continuity. `ActualCIRControl.solution` uses the existing
single-null-event repair, which is equal to the original driver at every time
on one probability-one event and remains Brownian in the original filtration.

The policies below are in that original filtration and control the actual
constructed positive CIR state. Actual value identities, finite-horizon count
integrability, optimal expected-average limits, and expected switching rates
are conclusions. No desired value or count limit is supplied as a premise.
These are expected count rates, not almost-sure count limits or separate
Green-formula assertions about individual cycle passage times.
-/

noncomputable section
namespace ItoPort.ActualControlRates

open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open ActualCIRControl
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

section Pair

variable {eta cost i j : ℝ}

/-- At every positive cost, the actual policy supremum agrees with the
proved analytic pair value, on the supplied Brownian filtration. -/
theorem pair_value_eq_measure
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (initial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial =
        (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta : EReal) :=
  PairControl.value_eq_measure
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hi hij hc initial

/-- A genuine admissible optimal policy exists at every positive cost, with
finite expected counts on every finite horizon and actual expected-average
convergence. Its initial-label correction is included in the charged count. -/
theorem pair_exists_optimal_policy
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (initial : Fin 2) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop
        (𝓝 (CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le 𝓕 initial)) ∧
      CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le p = CIRSwitchingControl.value S (PairBandValue.levels i j)
          (fun _ => 0) eta cost hc.le 𝓕 initial :=
  PairControl.exists_optimal_policy
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hi hij hc initial

/-- The all-cost inactivity criterion retains the extended critical cost,
including the premium regimes in which it is infinite. -/
theorem pair_value_eq_bestHolding_iff_extendedCost_le
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (initial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial =
        ((max (PairCost.meanReward eta i) (PairCost.meanReward eta j) : ℝ) : EReal) ↔
      HighPremiumPair.extendedGammaCost F eta i j ≤ ENNReal.ofReal cost :=
  PairControl.value_eq_bestHolding_iff_extendedCost_le
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hi hij hc initial

/-- Every active pair cost has the exact actual value, cost derivative, and
expected switching frequency at the same band. All stochastic premises are
discharged using the repaired driver and its constructed CIR solution. -/
theorem pair_exists_optimal_active_rate
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j)
    (initial : Fin 2) :
    ∃ g u w, g ∈ Ioo (max (PairCost.meanReward eta i) (PairCost.meanReward eta j))
        (PairArea.curve F eta i j (PairArea.peak eta i j)) ∧
      ActivePairHuber.Band F eta cost i j g u w ∧
      CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le 𝓕 initial = (g : EReal) ∧
      HasDerivAt (PairArea.area F eta i j) (-CycleNumerator.duration F u w) g ∧
      HasDerivAt (PairControl.realValue S eta i j 𝓕 initial)
        (-2 / CycleNumerator.duration F u w) cost ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        Tendsto (fun t : ℝ =>
          CIRSwitchingControl.finiteGain S (PairBandValue.levels i j) (fun _ => 0)
            eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
        CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le p = (g : EReal) ∧
        Tendsto (fun t : ℝ =>
          (∫ ω, (SwitchingCount.count p.times t.toNNReal ω : ℝ) ∂μ) / t)
          atTop (𝓝 (2 / CycleNumerator.duration F u w)) :=
  ControlCountRatePair.exists_optimal_active_rate
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hi hij hc hactive initial

end Pair

/-- Model conditions alone give an optimal adjacent policy on one positive
cost interval, with its actual expected intervention frequency. All values
and policies use the same constructed CIR state and original filtration. -/
theorem adjacent_exists_cost_interval_optimal_rate
    {N : ℕ} {eta : ℝ} {level : Fin (N + 1) → ℝ}
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      ∀ initialLabel : Fin (N + 1),
      ∃ u w δ : Fin N → ℝ, SmallCostAdjacentCriteria.Bands F eta level cost u w δ ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel,
        CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
          CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initialLabel ∧
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop
          (𝓝 (SmallCostAdjacentLower.incrementSum F eta level cost : EReal)) ∧
        (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
          (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
          (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) ∧
        Tendsto (fun t : ℝ => (∫ ω, (SwitchingCount.count p.times t.toNNReal ω : ℝ) ∂μ) / t)
          atTop (𝓝 (∑ r, 2 / CycleNumerator.duration F (u r) (w r))) :=
  ControlCountRate.exists_cost_interval_optimal_adjacent_rate
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hnonneg hlevel

end ItoPort.ActualControlRates
