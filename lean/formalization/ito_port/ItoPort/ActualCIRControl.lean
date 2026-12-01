import ItoPort.FiniteMenuControl
import ItoPort.AdjacentControlAsymptotics
import ItoPort.AdjacentPairControl

/-!
# Actual CIR control on an a.e.-continuous Brownian basis

The driver is repaired on one null event in the supplied filtration. The
canonical state below is the actual positive CIR construction driven by that
repair; its finite-horizon equations and genuine Itô coefficient classes are
fields of `CIRConstructedProcess.Solution`.

Only a.e. path continuity of the original driver is assumed. The explicit
initial null-set containment preserves the same filtration during repair.
The results concern this constructed state, rather than identifying every
other given CIR solution with it.
-/

noncomputable section
namespace ItoPort.ActualCIRControl

open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The original driver with all exceptional paths replaced on a single null event. -/
def driver (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  FilteredBrownianRepair.repair (μ := μ) B

theorem driver_measurable (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (t : ℝ≥0) : Measurable (driver (μ := μ) B t) :=
  FilteredBrownianRepair.repair_measurable hBF t

theorem driver_continuous (outcome : Ω) :
    Continuous fun t => driver (μ := μ) B t outcome :=
  FilteredBrownianRepair.repair_continuous outcome

variable (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)

include hBF hcont hnull in
theorem driver_filtered :
    IsFilteredPreBrownian (driver (μ := μ) B) 𝓕 μ :=
  FilteredBrownianRepair.repair_isFilteredPreBrownian hBF hcont hnull

include hBF hcont in
/-- A common probability-one event gives equality at every nonnegative time. -/
theorem driver_ae_eq :
    ∀ᵐ outcome ∂μ, ∀ t : ℝ≥0, driver (μ := μ) B t outcome = B t outcome :=
  FilteredBrownianRepair.repair_ae_eq hBF hcont

variable [IsProbabilityMeasure μ]

/-- The actual positive CIR state on the repaired Brownian driver. -/
def solution (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    CIRConstructedProcess.Solution (μ := μ) (driver_measurable hBF) F x :=
  CIRConstructedProcess.construct (driver_filtered hBF hcont hnull).toIsPreBrownianReal
    (driver_measurable hBF) driver_continuous F x hF hx

theorem solution_adapted (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    StronglyAdapted 𝓕 (solution hBF hcont hnull F x hF hx).process :=
  CIRConstructedProcess.adapted_to_filtered (driver_filtered hBF hcont hnull)
    (driver_measurable hBF) driver_continuous hnull F x hF hx

/-- The constructed state has all-path continuity and positivity, the prescribed
initial state, and the exact CIR mean; these are conclusions of construction. -/
theorem solution_properties (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    (∀ outcome, Continuous fun t => (solution hBF hcont hnull F x hF hx).process t outcome) ∧
    StronglyAdapted 𝓕 (solution hBF hcont hnull F x hF hx).process ∧
    (∀ outcome, (solution hBF hcont hnull F x hF hx).process 0 outcome = x) ∧
    (∀ t outcome, 0 < (solution hBF hcont hnull F x hF hx).process t outcome) ∧
    (∀ t, (∫ outcome, (solution hBF hcont hnull F x hF hx).process t outcome ∂μ) =
      1 + (x - 1) * Real.exp (-(t : ℝ))) :=
  ⟨(solution hBF hcont hnull F x hF hx).continuous,
    solution_adapted hBF hcont hnull F x hF hx,
    (solution hBF hcont hnull F x hF hx).initial,
    (solution hBF hcont hnull F x hF hx).positive,
    (solution hBF hcont hnull F x hF hx).mean⟩

variable (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {N : ℕ} {eta cost : ℝ} {level : ℕ → ℝ}

local notation "S" => solution hBF hcont hnull F x hF hx

/-- The actual finite-menu threshold equivalence on the original supplied
filtration, requiring only a.e. continuity of its Brownian driver. -/
theorem value_eq_anchor_iff_threshold_le
    (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (hc : 0 < cost)
    (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value S (fun i : Fin (N + 1) => level i)
      (fun _ => 0) eta cost hc.le 𝓕 initialLabel =
        (PairCost.meanReward eta (level 0) : EReal) ↔
      FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost :=
  FiniteMenuControl.value_eq_anchor_iff_threshold_le
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta horder hpremium hc initialLabel

section Adjacent

variable {levels : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}

/-- Actual analytic bands certify the full stochastic-control value on the
original Brownian filtration. -/
theorem value_eq_incrementSum
    (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ levels k) (hlevel : StrictMono levels)
    (hb : SmallCostAdjacentCriteria.Bands F eta levels cost u w δ)
    (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value S levels (fun _ => 0) eta cost hc.le 𝓕 initialLabel =
      (SmallCostAdjacentLower.incrementSum F eta levels cost : EReal) :=
  AdjacentControl.value_eq_incrementSum
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hc hnonneg hlevel hb initialLabel

/-- On one positive cost interval, the actual value and an attaining adjacent
policy are obtained without assuming band witnesses, finite expected counts,
or any desired value identification. Initialization switches are included. -/
theorem exists_cost_interval_value_and_attainment
    (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ levels k) (hlevel : StrictMono levels) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      ∀ initialLabel : Fin (N + 1),
      CIRSwitchingControl.value S levels (fun _ => 0) eta cost hc.le 𝓕 initialLabel =
        (SmallCostAdjacentLower.incrementSum F eta levels cost : EReal) ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel,
        CIRSwitchingControl.gain S levels (fun _ => 0) eta cost hc.le p =
          CIRSwitchingControl.value S levels (fun _ => 0) eta cost hc.le 𝓕 initialLabel ∧
        (∀ T : ℝ≥0, Integrable (fun outcome =>
          (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
        Tendsto (fun t : ℝ =>
          CIRSwitchingControl.finiteGain S levels (fun _ => 0) eta cost hc.le p t.toNNReal /
            (t : EReal)) atTop
          (𝓝 (SmallCostAdjacentLower.incrementSum F eta levels cost : EReal)) ∧
        (∀ᵐ outcome ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n outcome < ⊤ →
          (p.labels n outcome).val = (p.labels (n - 1) outcome).val + 1 ∨
          (p.labels (n - 1) outcome).val = (p.labels n outcome).val + 1) :=
  AdjacentControl.exists_cost_interval_value_and_attainment
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hnonneg hlevel

/-- One positive cost interval identifies every adjacent pair's actual finite
control value and the full-menu value with its sum of actual pair increments.
All values use this same canonical CIR and original filtration. -/
theorem exists_cost_interval_value_eq_sum_pair_values
    (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ levels k) (hlevel : StrictMono levels) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      (∀ r : Fin N, CIRSwitchingControl.value S
        (PairBandValue.levels (levels r.castSucc) (levels r.succ)) (fun _ => 0)
        eta cost hc.le 𝓕 0 =
          (SmallCostAdjacentLower.pairValue F eta levels cost r : EReal)) ∧
      (∀ initial : Fin (N + 1),
        CIRSwitchingControl.value S levels (fun _ => 0) eta cost hc.le 𝓕 initial =
          ((PairCost.meanReward eta (levels 0) +
            ∑ r : Fin N,
              ((CIRSwitchingControl.value S
                (PairBandValue.levels (levels r.castSucc) (levels r.succ)) (fun _ => 0)
                eta cost hc.le 𝓕 0).toReal - PairCost.meanReward eta (levels r.castSucc)) :
              ℝ) : EReal)) :=
  AdjacentPairControl.exists_cost_interval_value_eq_sum_pair_values
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hnonneg hlevel

/-- The actual value has the sharp four-thirds remainder. The scalar extension
uses the real part of the actual value at `max cost 0`; on the positive cost
interval above, that value is proved finite and equal to the adjacent sum. -/
theorem value_remainder_isBigO
    (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ levels k) (hlevel : StrictMono levels)
    (initialLabel : Fin (N + 1)) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun cost => AdjacentControlAsymptotics.realValue S levels eta 𝓕 initialLabel cost -
        ((∫ y, MenuFrictionlessValue.envelope eta levels y ∂GammaMeasure.law F) -
          MenuSmallCostAsymptotic.coefficient F eta levels * cost ^ (2 / 3 : ℝ)))
      (fun cost => cost ^ (4 / 3 : ℝ)) :=
  AdjacentControlAsymptotics.value_remainder_isBigO
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hnonneg hlevel initialLabel

/-- The leading two-thirds coefficient concerns the same actual policy
supremum, without a separate value-equality or asymptotic hypothesis. -/
theorem deficit_div_cost_pow_tendsto
    (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ levels k) (hlevel : StrictMono levels)
    (initialLabel : Fin (N + 1)) :
    Tendsto (fun cost =>
      ((∫ y, MenuFrictionlessValue.envelope eta levels y ∂GammaMeasure.law F) -
        AdjacentControlAsymptotics.realValue S levels eta 𝓕 initialLabel cost) /
          cost ^ (2 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (MenuSmallCostAsymptotic.coefficient F eta levels)) :=
  AdjacentControlAsymptotics.deficit_div_cost_pow_tendsto
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hnonneg hlevel initialLabel

/-- Exact local value identities give the cost derivative. This conclusion is
not obtained by differentiating the asymptotic remainder. -/
theorem exists_cost_interval_with_derivative
    (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ levels k) (hlevel : StrictMono levels)
    (initialLabel : Fin (N + 1)) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost, 0 < cost → cost < cost₀ →
      ∃ u w δ : Fin N → ℝ, SmallCostAdjacentCriteria.Bands F eta levels cost u w δ ∧
        AdjacentControlAsymptotics.realValue S levels eta 𝓕 initialLabel cost =
          SmallCostAdjacentLower.incrementSum F eta levels cost ∧
        HasDerivAt (AdjacentControlAsymptotics.realValue S levels eta 𝓕 initialLabel)
          (-(∑ r, 2 / CycleNumerator.duration F (u r) (w r))) cost ∧
        -deriv (AdjacentControlAsymptotics.realValue S levels eta 𝓕 initialLabel) cost =
          ∑ r, 2 / CycleNumerator.duration F (u r) (w r) :=
  AdjacentControlAsymptotics.exists_cost_interval_with_derivative
    (driver_filtered hBF hcont hnull) (driver_measurable hBF) driver_continuous
    hnull F x hF hx heta hnonneg hlevel initialLabel

end Adjacent

end ItoPort.ActualCIRControl
