import ItoPort.AdjacentControlUpper
import ItoPort.AdjacentPolicyControl

/-!
# Actual adjacent reduction and optimal-policy attainment

The upper certificate applies to all admissible policies in the given
Brownian filtration. The lower bound is the gain of the actual initialized
adjacent hitting policy, with finite expected counts and deterministic-time
expected-average convergence proved. Their equality identifies the actual
stochastic-control value with the analytic adjacent increment sum.
-/

noncomputable section
namespace ItoPort.AdjacentControl

open Switching MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

variable {N : ℕ} {eta cost : ℝ} {level : Fin (N + 1) → ℝ}
  {u w δ : Fin N → ℝ}

include hnull

/-- Exact adjacent reduction for the actual policy supremum. -/
theorem value_eq_incrementSum
    (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initialLabel =
      (SmallCostAdjacentLower.incrementSum F eta level cost : EReal) := by
  apply le_antisymm
  · exact AdjacentControlUpper.value_le_incrementSum hBF hBmeas hBcont F x hF hx
      hnull heta hc hnonneg hlevel hb initialLabel
  · obtain ⟨p, _, _, hg, _⟩ :=
      AdjacentPolicyControl.exists_attaining_adjacent hBF hBmeas hBcont hnull
        hF hx heta hc hnonneg hlevel hb initialLabel
    rw [← hg]
    exact CIRSwitchingControl.gain_le_value S level (fun _ => 0) eta cost hc.le p

/-- A genuine adjacent policy attains the actual supremum, from every
prescribed initial label, including all charged initialization switches. -/
theorem exists_optimal_adjacent
    (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (initialLabel : Fin (N + 1)) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel,
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
        CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initialLabel ∧
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) eta cost hc.le p t.toNNReal /
          (t : EReal)) atTop
        (𝓝 (SmallCostAdjacentLower.incrementSum F eta level cost : EReal)) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
        (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
        (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) := by
  obtain ⟨p, hN, hl, hg, ha⟩ :=
    AdjacentPolicyControl.exists_attaining_adjacent hBF hBmeas hBcont hnull
      hF hx heta hc hnonneg hlevel hb initialLabel
  refine ⟨p, ?_, hN, hl, ha⟩
  rw [value_eq_incrementSum hBF hBmeas hBcont hnull F x hF hx
    heta hc hnonneg hlevel hb initialLabel]
  exact hg

/-- Actual analytic band existence removes all band witnesses from the
stochastic adjacent-value theorem on a positive cost interval. -/
theorem exists_cost_interval_value_eq
    (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      ∀ initialLabel : Fin (N + 1),
      CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initialLabel =
        (SmallCostAdjacentLower.incrementSum F eta level cost : EReal) := by
  obtain ⟨cost₀, hc₀, hbands⟩ :=
    SmallCostAdjacentCriteria.exists_cost_interval hF heta hnonneg hlevel
  refine ⟨cost₀, hc₀, fun cost hc hsmall initialLabel => ?_⟩
  obtain ⟨u, w, δ, hb⟩ := hbands cost hc hsmall
  exact value_eq_incrementSum hBF hBmeas hBcont hnull F x hF hx
    heta hc hnonneg hlevel hb initialLabel

/-- The value identity and genuine adjacent attainment hold together on
one positive cost interval, uniformly over the prescribed initial label. -/
theorem exists_cost_interval_value_and_attainment
    (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      ∀ initialLabel : Fin (N + 1),
      CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initialLabel =
        (SmallCostAdjacentLower.incrementSum F eta level cost : EReal) ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel,
        CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
          CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initialLabel ∧
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        Tendsto (fun t : ℝ =>
          CIRSwitchingControl.finiteGain S level (fun _ => 0) eta cost hc.le p t.toNNReal /
            (t : EReal)) atTop
          (𝓝 (SmallCostAdjacentLower.incrementSum F eta level cost : EReal)) ∧
        (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
          (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
          (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) := by
  obtain ⟨cost₀, hc₀, hbands⟩ :=
    SmallCostAdjacentCriteria.exists_cost_interval hF heta hnonneg hlevel
  refine ⟨cost₀, hc₀, fun cost hc hsmall initialLabel => ?_⟩
  obtain ⟨u, w, δ, hb⟩ := hbands cost hc hsmall
  exact ⟨value_eq_incrementSum hBF hBmeas hBcont hnull F x hF hx
      heta hc hnonneg hlevel hb initialLabel,
    exists_optimal_adjacent hBF hBmeas hBcont hnull F x hF hx
      heta hc hnonneg hlevel hb initialLabel⟩

end ItoPort.AdjacentControl
