import Switching.SmallCostAdjacentLower
import ItoPort.AdjacentControl

/-!
# Actual stochastic pair values in the adjacent reduction

The manuscript's pair gains are stochastic control values on the same CIR
process and filtration, with initial pair label zero. The one-pair instance
of the actual adjacent theorem identifies these values with the existing
analytic pair values. A finite intersection then gives one positive cost
interval for every adjacent pair and the full menu simultaneously.
-/

noncomputable section
namespace ItoPort.AdjacentPairControl

open Switching MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem pair_levels_nonneg {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) :
    ∀ k, 0 ≤ PairBandValue.levels i j k := by
  intro k
  fin_cases k
  · exact hi
  · exact hi.trans hij.le

theorem pair_levels_strictMono {i j : ℝ} (hij : i < j) :
    StrictMono (PairBandValue.levels i j) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- With exactly one adjacent pair, the anchor terms cancel and the
increment sum is the existing actual two-label analytic value. -/
theorem incrementSum_pair (F eta cost i j : ℝ) :
    SmallCostAdjacentLower.incrementSum F eta (PairBandValue.levels i j) cost =
      BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta := by
  simp [SmallCostAdjacentLower.incrementSum, SmallCostAdjacentLower.pairValue]

section Control

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

include hnull

/-- The actual stochastic two-level supremum equals the existing analytic
pair value on a positive cost interval, on the same state process and
filtration and with prescribed initial pair label zero. -/
theorem exists_cost_interval_pair_value_eq
    {eta i j : ℝ} (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le 𝓕 0 =
          (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta :
            EReal) := by
  obtain ⟨cost₀, hc₀, he⟩ := AdjacentControl.exists_cost_interval_value_eq
    hBF hBmeas hBcont hnull F x hF hx heta (pair_levels_nonneg hi hij)
    (pair_levels_strictMono hij)
  refine ⟨cost₀, hc₀, fun cost hc hs => ?_⟩
  simpa only [incrementSum_pair] using he cost hc hs 0

variable {N : ℕ} {eta : ℝ} {level : Fin (N + 1) → ℝ}

/-- Finite intersection gives simultaneous equality for every actual
adjacent stochastic pair value. No pair-value identification is an input. -/
theorem eventually_pair_values_eq
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), ∀ hc : 0 < cost, ∀ r : Fin N,
      CIRSwitchingControl.value S
        (PairBandValue.levels (level r.castSucc) (level r.succ)) (fun _ => 0)
        eta cost hc.le 𝓕 0 =
          (SmallCostAdjacentLower.pairValue F eta level cost r : EReal) := by
  have he : ∀ r : Fin N, ∀ᶠ cost in 𝓝[>] (0 : ℝ), ∀ hc : 0 < cost,
      CIRSwitchingControl.value S
        (PairBandValue.levels (level r.castSucc) (level r.succ)) (fun _ => 0)
        eta cost hc.le 𝓕 0 =
          (SmallCostAdjacentLower.pairValue F eta level cost r : EReal) := by
    intro r
    obtain ⟨cost₀, hc₀, hpair⟩ := exists_cost_interval_pair_value_eq
      hBF hBmeas hBcont hnull F x hF hx heta (hnonneg r.castSucc)
      (hlevel Fin.castSucc_lt_succ)
    filter_upwards [(eventually_lt_nhds hc₀).filter_mono nhdsWithin_le_nhds]
      with cost hs hc
    exact hpair cost hc hs
  filter_upwards [eventually_all.mpr he] with cost hcost hc r
  exact hcost r hc

/-- The exact adjacent identity written entirely in terms of actual
stochastic control values on the same CIR and filtration. Every pair's
value is finite on this interval, as proved by `eventually_pair_values_eq`,
before its real part is used in the sum. -/
theorem eventually_value_eq_sum_pair_values
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), ∀ hc : 0 < cost, ∀ initial : Fin (N + 1),
      CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial =
        ((PairCost.meanReward eta (level 0) +
          ∑ r : Fin N,
            ((CIRSwitchingControl.value S
              (PairBandValue.levels (level r.castSucc) (level r.succ)) (fun _ => 0)
              eta cost hc.le 𝓕 0).toReal - PairCost.meanReward eta (level r.castSucc)) :
            ℝ) : EReal) := by
  obtain ⟨cost₀, hc₀, hfull⟩ := AdjacentControl.exists_cost_interval_value_eq
    hBF hBmeas hBcont hnull F x hF hx heta hnonneg hlevel
  filter_upwards [eventually_pair_values_eq hBF hBmeas hBcont hnull F x hF hx
    heta hnonneg hlevel,
    (eventually_lt_nhds hc₀).filter_mono nhdsWithin_le_nhds]
      with cost hp hs hc initial
  rw [hfull cost hc hs initial]
  congr 1
  unfold SmallCostAdjacentLower.incrementSum
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [hp hc r, EReal.toReal_coe]

/-- One positive interval simultaneously supplies the genuine stochastic
pair identifications and the manuscript's full adjacent sum formula,
uniformly over the prescribed full-menu initial label. -/
theorem exists_cost_interval_value_eq_sum_pair_values
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      (∀ r : Fin N, CIRSwitchingControl.value S
        (PairBandValue.levels (level r.castSucc) (level r.succ)) (fun _ => 0)
        eta cost hc.le 𝓕 0 =
          (SmallCostAdjacentLower.pairValue F eta level cost r : EReal)) ∧
      (∀ initial : Fin (N + 1),
        CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial =
          ((PairCost.meanReward eta (level 0) +
            ∑ r : Fin N,
              ((CIRSwitchingControl.value S
                (PairBandValue.levels (level r.castSucc) (level r.succ)) (fun _ => 0)
                eta cost hc.le 𝓕 0).toReal - PairCost.meanReward eta (level r.castSucc)) :
              ℝ) : EReal)) := by
  have hpair := eventually_pair_values_eq hBF hBmeas hBcont hnull F x hF hx
    heta hnonneg hlevel
  have hfull := eventually_value_eq_sum_pair_values hBF hBmeas hBcont hnull F x hF hx
    heta hnonneg hlevel
  obtain ⟨cost₀, hc₀, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hpair.and hfull)
  exact ⟨cost₀, hc₀, fun cost hc hsmall => ⟨(hs ⟨hc, hsmall⟩).1 hc,
    (hs ⟨hc, hsmall⟩).2 hc⟩⟩

end Control

end ItoPort.AdjacentPairControl
