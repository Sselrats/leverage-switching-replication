import ItoPort.PairValueChart
import ItoPort.ControlPremiumRate
import ItoPort.ActualControlRates

/-!
# Premium regularity and fixed-policy gains on an a.e.-continuous CIR basis
The original supplied filtration and canonical CIR state are used throughout.
Active-pair smoothness, derivatives, expected mean leverage, and affine
fixed-policy gains are conclusions, not stochastic assumptions.
-/
noncomputable section
namespace ItoPort.ActualPremiumControl
open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open ActualCIRControl
open scoped NNReal ENNReal Topology ContDiff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- Smoothness of the actual stochastic value, with finiteness derived locally. -/
theorem pair_value_contDiffAt {eta cost i j : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta) (initial : Fin 2) :
    ContDiffAt ℝ ∞ (fun b => (CIRSwitchingControl.value S (PairBandValue.levels i j)
      (fun _ => 0) b cost hc.le 𝓕 initial).toReal) eta := by
  apply (PairValueChart.value_contDiffAt hF hc hi hij ha).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ha.1] with b hb
  rw [ActualControlRates.pair_value_eq_measure hBF hcont hnull F x hF hx hb hi hij hc]
  rfl

/-- Exact premium derivative on the supplied Brownian filtration. -/
theorem pair_value_hasDerivAt {eta cost i j : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta) (initial : Fin 2) :
    HasDerivAt (fun b => (CIRSwitchingControl.value S (PairBandValue.levels i j)
      (fun _ => 0) b cost hc.le 𝓕 initial).toReal)
      (PairPremiumDerivative.bandSlope F i j
        (PairPremiumRegularity.lower F cost i j eta)
        (PairPremiumRegularity.upper F cost i j eta)) eta :=
  ControlPremiumRate.pair_value_hasDerivAt (driver_filtered hBF hcont hnull)
    (driver_measurable hBF) driver_continuous hnull F x hF hx hc hi hij ha initial

/-- All active costs yield an actual optimizer with its expected leverage limit
and its exact affine gain and supporting line at every premium. -/
theorem exists_optimal_active_affine {eta cost i j : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (heta : 0 < eta)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j)
    (initial : Fin 2) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure p (PairBandValue.levels i j) t.toNNReal / t)
        atTop (𝓝 (PairPremiumDerivative.bandSlope F i j
          (PairPremiumRegularity.lower F cost i j eta)
          (PairPremiumRegularity.upper F cost i j eta))) ∧
      CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le p = CIRSwitchingControl.value S (PairBandValue.levels i j)
          (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      ∀ b : ℝ,
        CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0) b cost hc.le p =
          ((PairPremiumRegularity.value F cost i j eta + (b - eta) *
            PairPremiumDerivative.bandSlope F i j
              (PairPremiumRegularity.lower F cost i j eta)
              (PairPremiumRegularity.upper F cost i j eta) : ℝ) : EReal) ∧
        ((PairPremiumRegularity.value F cost i j eta + (b - eta) *
            PairPremiumDerivative.bandSlope F i j
              (PairPremiumRegularity.lower F cost i j eta)
              (PairPremiumRegularity.upper F cost i j eta) : ℝ) : EReal) ≤
          CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
            b cost hc.le 𝓕 initial :=
  ControlPremiumRate.exists_optimal_active_affine (driver_filtered hBF hcont hnull)
    (driver_measurable hBF) driver_continuous hnull F x hF hx hc hi hij heta hactive initial

end ItoPort.ActualPremiumControl
