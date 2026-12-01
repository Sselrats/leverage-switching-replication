import ItoPort.ControlCountRate
import ItoPort.PairControl

/-!
# Expected intervention frequency of actual optimal pair policies

Every active positive cost is covered, including all finite positive costs
when the extended critical cost is infinite. Nearby active costs supply actual
finite-horizon certificate bounds for the same fixed policy. The actual expected
payoff limit and the analytic cost derivative therefore force its expected count
per unit time to converge to two divided by the same optimal-band duration.
-/

noncomputable section
namespace ItoPort.ControlCountRatePair

open Switching MeasureTheory ProbabilityTheory Filter Set
open ControlCountRate
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

variable {eta cost i j g u w : ℝ} {initial : Fin 2}

include hnull

/-- Actual roots, area, and regularity supply the finite-horizon upper error
for a fixed policy at any active pair cost. -/
theorem pair_payoff_upper_error
    (hb : ActivePairHuber.Band F eta cost i j g u w)
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ t in atTop,
      payoff S p (PairBandValue.levels i j) (fun _ => 0) eta cost t.toNNReal / t ≤
        g + e t := by
  obtain ⟨R⟩ := PairStochasticCertificate.bias_regularity hb
  obtain ⟨K, hK, hbound⟩ := PairStochasticCertificate.uniform_bounds hb
  apply exists_payoff_upper_error S p (PairBandValue.levels i j) (fun _ => 0) eta cost
    (PairStochasticCertificate.bias F eta cost i j g u w)
    (fun k => GeneratorIdentity.generator F (PairStochasticCertificate.bias F eta cost i j g u w k))
    (fun k => (PairStochasticCertificate.bias_C1 hb k).continuous.measurable)
    (fun k y _ => (PairStochasticCertificate.bias_C1 hb k).differentiable one_ne_zero y)
    (fun k => ⟨K, hK, fun y hy => (hbound k y hy.le).1⟩) hN
    (CIRSwitchingIto.actualFiniteIdentity hBF hBmeas hBcont hnull F x hF hx R p)
    (PairStochasticCertificate.generator_reward_le_product_ae hBF hBmeas hBcont F x hF hx hb)
    (fun k l y _ => PairStochasticCertificate.all_jump_le hb k l y)

/-- An actual policy attaining the band expected-average value has the same
expected count rate. Count integrability and the expected-average limit are
explicit intermediate inputs; the final existence theorem derives both. -/
theorem rate_of_active_band
    (hi : 0 ≤ i) (hb : ActivePairHuber.Band F eta cost i j g u w)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j)
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hopt : Tendsto (fun t : ℝ =>
      CIRSwitchingControl.finiteGain S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hb.cost_pos.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal))) :
    Tendsto (fun t : ℝ => (∫ ω, (SwitchingCount.count p.times t.toNNReal ω : ℝ) ∂μ) / t)
      atTop (𝓝 (2 / CycleNumerator.duration F u w)) := by
  have hv := ActivePairMeasureValue.value_eq_of_roots hF hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root hb.area_eq
  have hd := AdjacentCostDerivative.pair_value_hasDerivAt hb hi
  have hopt' : Tendsto (fun t : ℝ =>
      CIRSwitchingControl.finiteGain S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hb.cost_pos.le p t.toNNReal / (t : EReal)) atTop
      (𝓝 (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta : EReal)) := by
    simpa only [hv] using hopt
  have hr := expectedCount_rate_tendsto S p (PairBandValue.levels i j) (fun _ => 0)
    eta cost hb.cost_pos.le
    (fun c => BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta)
    hd hN hopt'
  apply (by simpa only [expectedCount, neg_div, neg_neg] using hr : _ → _)
  have hnear : ∀ᶠ d in 𝓝 cost,
      ENNReal.ofReal d < HighPremiumPair.extendedGammaCost F eta i j :=
    (ENNReal.continuous_ofReal.tendsto cost).eventually (eventually_lt_nhds hactive)
  filter_upwards [eventually_gt_nhds hb.cost_pos, hnear] with d hd0 hda
  obtain ⟨g', u', w', _, hb'⟩ := PairControl.exists_active_band hF hb.premium hi hb.labels hd0 hda
  have hv' := ActivePairMeasureValue.value_eq_of_roots hF hb'.premium hb'.labels hb'.midpoint
    hb'.lower_pos hb'.lower_lt_peak hb'.peak_lt_upper hb'.lower_root hb'.upper_root hb'.area_eq
  simpa only [hv'] using
    pair_payoff_upper_error hBF hBmeas hBcont hnull F x hF hx hb' p hN

/-- Full active-pair result at every positive cost below the extended critical
cost. The value, area derivative, value derivative, actual optimal policy,
expected-average gain, and actual expected count frequency use the same band.
No expected-count limit or stochastic identity is assumed. -/
theorem exists_optimal_active_rate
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
          atTop (𝓝 (2 / CycleNumerator.duration F u w)) := by
  obtain ⟨g, u, w, hg, hb, hv, harea, hd, p, hN, havg, hgain⟩ :=
    PairControl.exists_optimal_active_with_derivatives hBF hBmeas hBcont hnull F x hF hx
      heta hi hij hc hactive initial
  exact ⟨g, u, w, hg, hb, hv, harea, hd, p, hN, havg, hgain,
    rate_of_active_band hBF hBmeas hBcont hnull F x hF hx hi hb hactive p hN havg⟩

end ItoPort.ControlCountRatePair
