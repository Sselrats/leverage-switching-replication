import ItoPort.ExplicitAdjacentIntervals
import ItoPort.ActualCIRControl

/-!
# Actual adjacent control on both certified whole cost intervals

All pair activity, root containment and Huber margins are supplied by the
finite certificates and their proved zero-cost tails. The conclusions refer
to the full supplied-filtration policy class, including policies with infinite
expected counts; an actual adjacent policy attains the value with finite
expected counts. Only a.e. continuity of the original Brownian driver is used.
-/
noncomputable section
namespace ItoPort.ExplicitAdjacentControl
open Switching MeasureTheory ProbabilityTheory Filter Set ExplicitAdjacentIntervals
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)

/-- Output package, not a hypothesis: the actual value, optimal policy,
expected-count integrability and expected-average limit at one cost. -/
def Conclusion (F : ℝ) (hF : 1 < F) (eta : ℝ) (level : Fin 3 → ℝ)
    (cost : ℝ) (hc : 0 < cost) (initial : Fin 3) : Prop :=
  let S := ActualCIRControl.solution hB hcont hnull F x hF hx
  CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial =
    (SmallCostAdjacentLower.incrementSum F eta level cost : EReal) ∧
  ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
    CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
      CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial ∧
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
    Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level (fun _ => 0)
      eta cost hc.le p t.toNNReal/(t:EReal)) atTop
      (𝓝 (SmallCostAdjacentLower.incrementSum F eta level cost : EReal)) ∧
    (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
      (p.labels n ω).val=(p.labels (n-1) ω).val+1 ∨
      (p.labels (n-1) ω).val=(p.labels n ω).val+1)

private theorem conclusion_of_bands {F eta cost : ℝ} {level : Fin 3 → ℝ}
    {u w delta : Fin 2 → ℝ} (hF : 1 < F) (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w delta) (initial : Fin 3) :
    Conclusion hB hcont hnull x hx F hF eta level cost hc initial := by
  refine ⟨ActualCIRControl.value_eq_incrementSum hB hcont hnull F x hF hx
    heta hc hnonneg hlevel hb initial, ?_⟩
  exact AdjacentControl.exists_optimal_adjacent (ActualCIRControl.driver_filtered hB hcont hnull)
    (ActualCIRControl.driver_measurable hB) ActualCIRControl.driver_continuous hnull F x hF hx
    heta hc hnonneg hlevel hb initial

/-- Every cost in the explicit interval `(0,233/100000]` has the exact
adjacent reduction and an actual attaining adjacent policy. -/
theorem shape124 {cost : ℝ} (hc : 0 < cost) (hb : cost ≤ 233/100000) (initial : Fin 3) :
    Conclusion hB hcont hnull x hx (124/45) (by norm_num) (3/2) menu123 cost hc initial :=
  conclusion_of_bands hB hcont hnull x hx (by norm_num) (by norm_num) hc
    menu123_nonnegative menu123_strictMono (shape124_bands hc hb) initial

/-- Every cost in `(0,9/40000]` for the cycle-example menu has the same
actual full-control conclusion. -/
theorem shapeTwo {cost : ℝ} (hc : 0 < cost) (hb : cost ≤ 9/40000) (initial : Fin 3) :
    Conclusion hB hcont hnull x hx 2 (by norm_num) (61/50) menuCycle cost hc initial :=
  conclusion_of_bands hB hcont hnull x hx (by norm_num) (by norm_num) hc
    menuCycle_nonnegative menuCycle_strictMono (shapeTwo_bands hc hb) initial

end ItoPort.ExplicitAdjacentControl
