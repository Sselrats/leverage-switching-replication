import ItoPort.CIRAffineFees
import ItoPort.ActualControlRates

/-!
# Actual CIR control with affine holding fees
The effective premium is `eta - slope`; a constant base fee subtracts `base`
from the long-run value. These wrappers apply the full actual control results
and preserve the actual optimal policies and expected switching frequencies.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.ActualAffineFees
open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open ActualCIRControl CIRSwitchingControl
open scoped NNReal ENNReal Topology BigOperators
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
variable {eta base slope cost : ℝ}

/-- Exact actual inactivity threshold with affine fees. -/
theorem value_eq_anchor_iff_threshold_le {N : ℕ} {level : ℕ → ℝ}
    (heta : 0 < eta - slope)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta - slope < (level 0 + level 1) / 2) (hc : 0 < cost)
    (initial : Fin (N + 1)) :
    value S (fun i : Fin (N + 1) => level i)
      (fun i => base + slope * level i) eta cost hc.le 𝓕 initial =
        (PairCost.meanReward (eta - slope) (level 0) : EReal) - (base : EReal) ↔
      FiniteMenuThreshold.gammaThreshold F (eta - slope) level N ≤ cost := by
  rw [CIRAffineFees.value_eq S (fun i : Fin (N + 1) => level i) eta base slope cost hc]
  have hcancel (a b : EReal) : a - (base : EReal) = b - (base : EReal) ↔ a = b := by
    constructor
    · intro h
      have he := congrArg (fun z : EReal => z + (base : EReal)) h
      simpa only [EReal.sub_add_cancel] using he
    · exact fun h => congrArg (fun z : EReal => z - (base : EReal)) h
  rw [hcancel]
  exact ActualCIRControl.value_eq_anchor_iff_threshold_le
    hBF hcont hnull F x hF hx heta horder hpremium hc initial

/-- All positive pair costs, including the high effective-premium regimes. -/
theorem pair_value_eq_measure {i j : ℝ}
    (heta : 0 < eta - slope) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (initial : Fin 2) :
    value S (PairBandValue.levels i j)
      (fun a => base + slope * PairBandValue.levels i j a) eta cost hc.le 𝓕 initial =
        (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0)
          cost (eta - slope) : EReal) - (base : EReal) := by
  rw [CIRAffineFees.value_eq S (PairBandValue.levels i j) eta base slope cost hc]
  rw [ActualControlRates.pair_value_eq_measure hBF hcont hnull F x hF hx heta hi hij hc]

/-- An actual optimal pair policy exists at every positive cost with affine fees. -/
theorem pair_exists_optimal_policy {i j : ℝ}
    (heta : 0 < eta - slope) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (initial : Fin 2) :
    ∃ p : Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      gain S (PairBandValue.levels i j)
        (fun a => base + slope * PairBandValue.levels i j a) eta cost hc.le p =
      value S (PairBandValue.levels i j)
        (fun a => base + slope * PairBandValue.levels i j a) eta cost hc.le 𝓕 initial := by
  obtain ⟨p, hN, _, hp⟩ := ActualControlRates.pair_exists_optimal_policy
    hBF hcont hnull F x hF hx heta hi hij hc initial
  exact ⟨p, hN, (CIRAffineFees.optimal_iff S (PairBandValue.levels i j)
    eta base slope cost hc p).2 hp⟩

/-- The same adjacent optimizer and its expected switching rate work with
any affine fee whose effective premium is positive. -/
theorem adjacent_exists_cost_interval_optimal_rate
    {N : ℕ} {level : Fin (N + 1) → ℝ}
    (heta : 0 < eta - slope) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      ∀ initial : Fin (N + 1),
      ∃ u w δ : Fin N → ℝ,
        SmallCostAdjacentCriteria.Bands F (eta - slope) level cost u w δ ∧
        value S level (fun i => base + slope * level i) eta cost hc.le 𝓕 initial =
          (SmallCostAdjacentLower.incrementSum F (eta - slope) level cost : EReal) -
            (base : EReal) ∧
      ∃ p : Policy (μ := μ) 𝓕 initial,
        gain S level (fun i => base + slope * level i) eta cost hc.le p =
          value S level (fun i => base + slope * level i) eta cost hc.le 𝓕 initial ∧
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
          (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
          (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) ∧
        Tendsto (fun t : ℝ => (∫ ω, (SwitchingCount.count p.times t.toNNReal ω : ℝ) ∂μ) / t)
          atTop (𝓝 (∑ r, 2 / CycleNumerator.duration F (u r) (w r))) := by
  obtain ⟨c₀, hc₀, h⟩ := ActualControlRates.adjacent_exists_cost_interval_optimal_rate
    hBF hcont hnull F x hF hx heta hnonneg hlevel
  refine ⟨c₀, hc₀, ?_⟩
  intro cost hc hsmall initial
  obtain ⟨u, w, δ, hb, p, hp, hN, _, hadj, hrate⟩ := h cost hc hsmall initial
  refine ⟨u, w, δ, hb, ?_, p, ?_, hN, hadj, hrate⟩
  · rw [CIRAffineFees.value_eq S level eta base slope cost hc,
      ActualCIRControl.value_eq_incrementSum hBF hcont hnull F x hF hx
        heta hc hnonneg hlevel hb]
  · exact (CIRAffineFees.optimal_iff S level eta base slope cost hc p).2 hp

end ItoPort.ActualAffineFees
