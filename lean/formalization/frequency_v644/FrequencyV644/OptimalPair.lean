import ItoPort.ActualControlRates
import FrequencyV644.AdjacentAlmostSureFrequency

/-!
# Expected and almost-sure switching rates for the same optimal active pair

Fix the positive cost and the initial label. The calibrated band is charged
for all interventions, including the finite walk at time zero.
-/

noncomputable section
namespace ItoPort.ActualAlmostSureControlRates

open Switching MeasureTheory ProbabilityTheory Filter Set ActualCIRControl
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- At every active cost the same admissible policy attains the actual value,
has finite expected counts on finite horizons, and has the optimal-band rate
both in expectation and almost surely, over all real time horizons. -/
theorem pair_exists_optimal_active_rates {eta cost i j : ℝ}
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j)
    (initial : Fin 2) :
    ∃ g u w, ActivePairHuber.Band F eta cost i j g u w ∧
      CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le 𝓕 initial = (g : EReal) ∧
      HasDerivAt (PairControl.realValue S eta i j 𝓕 initial)
        (-2 / CycleNumerator.duration F u w) cost ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
        CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le p = (g : EReal) ∧
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        Tendsto (fun t : ℝ => (∫ ω, (SwitchingCount.count p.times t.toNNReal ω : ℝ) ∂μ) / t)
          atTop (𝓝 (2 / CycleNumerator.duration F u w)) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun t : ℝ =>
          (SwitchingCount.count p.times t.toNNReal ω : ℝ) / t)
          atTop (𝓝 (2 / CycleNumerator.duration F u w))) := by
  let hfb := driver_filtered hBF hcont hnull
  let hmb := driver_measurable hBF
  let hcb := driver_continuous (μ := μ) (B := B)
  obtain ⟨g, u, w, _, hb, hv, _, hd, _⟩ :=
    PairControl.exists_optimal_active_with_derivatives hfb hmb hcb hnull F x hF hx
      heta hi hij hc hactive initial
  let bands := PairControl.pair_bands hb
  let sep := PairControl.pair_separation u w
  let ordered := fun r => (bands r).ordered
  let p := PolicyInitialization.initializedChainPolicy (μ := μ)
    (fun _ : Fin 1 => u) (fun _ => w) x initial sep ordered
    (CIRConstructedProcess.adapted_to_filtered hfb hmb hcb hnull F x hF hx)
    (S).continuous (S).initial
  obtain ⟨hcount, havg, hgain, _⟩ := InitializedAdjacentOptimality.calibrated
    hfb hmb hcb hnull F x hF hx hc bands sep initial
  have expected := ControlCountRatePair.rate_of_active_band hfb hmb hcb hnull
    F x hF hx hi hb hactive p hcount (by simpa only [PairControl.pair_gain] using havg)
  have pathwise := AdjacentAlmostSureFrequency.initialized_count_div_tendsto hfb hmb hcb
    hnull F x hF hx sep (fun _ => hb.lower_pos) ordered initial
  refine ⟨g, u, w, hb, hv, hd, p, ?_, hcount, expected, ?_⟩
  · exact hgain.trans (congrArg (fun z : ℝ => (z : EReal)) (PairControl.pair_gain eta i j g))
  · simpa using pathwise

end ItoPort.ActualAlmostSureControlRates
