import ItoPort.AdjacentPolicyControl
import ItoPort.FiniteMenuControl
import ItoPort.PairStochasticCertificate
import Switching.HighPremiumMeasureValue

/-!
# Exact actual two-label CIR switching control

An actual active pair band is realized by the recursive two-label stopping-time
policy, including admissible initialization from either prescribed initial label.
The expected switch counts and the limiting expected gain are proved, rather
than assumed. The low-premium inactive case uses the actual all-policy threshold.
-/

noncomputable section
namespace ItoPort.PairControl

open Switching MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem pair_gain (eta i j g : ℝ) :
    AdjacentBias.gain eta (PairBandValue.levels i j) (fun _ : Fin 1 => g) = g := by
  simp [AdjacentBias.gain]

theorem pair_bands {F eta cost i j g u w : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) :
    AdjacentHuberFamily.Bands F eta cost (PairBandValue.levels i j)
      (fun _ : Fin 1 => g) (fun _ => u) (fun _ => w) := by
  intro r
  fin_cases r
  exact hb

theorem pair_separation (u w : ℝ) :
    ∀ r s : Fin 1, r < s → (fun _ : Fin 1 => w) s < (fun _ : Fin 1 => u) r := by
  intro r s hrs
  fin_cases r
  fin_cases s
  exact (lt_irrefl _ hrs).elim

/-- Model parameters alone produce an actual band throughout the active
region, including every finite positive cost at or above the midpoint premium. -/
theorem exists_active_band {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j) :
    ∃ g u w, g ∈ Ioo (max (PairCost.meanReward eta i) (PairCost.meanReward eta j))
        (PairArea.curve F eta i j (PairArea.peak eta i j)) ∧
      ActivePairHuber.Band F eta cost i j g u w := by
  by_cases hm : eta < (i + j) / 2
  · rw [HighPremiumPair.extendedGammaCost_eq_ofReal hF heta hij hm,
      ENNReal.ofReal_lt_ofReal_iff (PairMeasureThreshold.gammaCost_pos hF heta hij hm)] at hactive
    obtain ⟨g, u, w, hg, hgp, hu, hup, hpw, hueq, hweq, harea, _⟩ :=
      PairArea.exists_active_band hF heta hij hm hc hactive
    refine ⟨g, u, w, ?_, hF, heta, hc, hij, heta.trans hm, hu, hup, hpw,
      hueq, hweq, harea⟩
    simpa only [mem_Ioo, PairCost.max_meanReward_eq_left hij hm] using And.intro hg hgp
  · obtain ⟨g, u, w, hg, hu, hup, hpw, hueq, hweq, harea, _⟩ :=
      HighPremiumArea.exists_active_band hF heta hi hij (le_of_not_gt hm) hc
    refine ⟨g, u, w, ?_, hF, heta, hc, hij, by linarith, hu, hup, hpw,
      hueq, hweq, harea⟩
    simpa only [HighPremiumArea.max_meanReward_eq_right hij (le_of_not_gt hm)] using hg

/-- The active area level is unique in the interval above both holding
rewards, for the actual extended critical-cost condition. -/
theorem exists_unique_active_area_level {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j) :
    ∃! g, g ∈ Ioo (max (PairCost.meanReward eta i) (PairCost.meanReward eta j))
        (PairArea.curve F eta i j (PairArea.peak eta i j)) ∧
      PairArea.area F eta i j g = 2 * cost := by
  by_cases hm : eta < (i + j) / 2
  · rw [HighPremiumPair.extendedGammaCost_eq_ofReal hF heta hij hm,
      ENNReal.ofReal_lt_ofReal_iff (PairMeasureThreshold.gammaCost_pos hF heta hij hm)] at hactive
    simpa only [PairCost.max_meanReward_eq_left hij hm] using
      PairArea.exists_unique_area_level hF heta hij hm hc hactive
  · simpa only [HighPremiumArea.max_meanReward_eq_right hij (le_of_not_gt hm)] using
      HighPremiumArea.exists_unique_area_level hF heta hi hij (le_of_not_gt hm) hc

/-- The very same active endpoints give the area derivative and the
analytic value derivative; neither derivative is assumed. -/
theorem exists_active_band_with_derivatives {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j) :
    ∃ g u w, g ∈ Ioo (max (PairCost.meanReward eta i) (PairCost.meanReward eta j))
        (PairArea.curve F eta i j (PairArea.peak eta i j)) ∧
      ActivePairHuber.Band F eta cost i j g u w ∧
      HasDerivAt (PairArea.area F eta i j) (-CycleNumerator.duration F u w) g ∧
      HasDerivAt (fun c => BalancedPremium.value F 1 (PairBandValue.levels i j)
        (fun _ => 0) c eta) (-2 / CycleNumerator.duration F u w) cost := by
  by_cases hm : eta < (i + j) / 2
  · rw [HighPremiumPair.extendedGammaCost_eq_ofReal hF heta hij hm,
      ENNReal.ofReal_lt_ofReal_iff (PairMeasureThreshold.gammaCost_pos hF heta hij hm)] at hactive
    have hs := PairAreaDerivative.activeLevel_spec hF heta hij hm hc hactive
    obtain ⟨u, w, hu, hup, hpw, hueq, hweq, harea, hderiv⟩ :=
      PairAreaDerivative.exists_active_derivatives hF heta hij hm hc hactive
    refine ⟨PairAreaDerivative.activeLevel F eta i j cost, u, w, ?_,
      ⟨hF, heta, hc, hij, heta.trans hm, hu, hup, hpw, hueq, hweq, hs.2⟩,
      harea, hderiv.congr_of_eventuallyEq ?_⟩
    · simpa only [PairCost.max_meanReward_eq_left hij hm] using hs.1
    · filter_upwards [eventually_gt_nhds hc, eventually_lt_nhds hactive] with c hc' hbelow
      exact ActivePairMeasureValue.value_eq_activeLevel hF heta hij hm hc' hbelow
  · have hm' := le_of_not_gt hm
    have hs := HighPremiumMeasureValue.activeLevel_spec hF heta hi hij hm' hc
    obtain ⟨u, w, hu, hup, hpw, hueq, hweq⟩ :=
      HighPremiumArea.exists_band_roots hF heta hi hij hm' hs.1.1 hs.1.2
    have harea := HighPremiumArea.area_hasDerivAt_of_roots hF heta hi hij hm' hs.1.1
      hu hup hpw hueq hweq
    have hderiv := HighPremiumMeasureValue.activeLevel_hasDerivAt_of_roots hF heta hi hij hm'
      hc hu hup hpw hueq hweq
    refine ⟨HighPremiumMeasureValue.activeLevel F eta i j cost, u, w, ?_,
      ⟨hF, heta, hc, hij, by linarith, hu, hup, hpw, hueq, hweq, hs.2⟩,
      harea, hderiv.congr_of_eventuallyEq ?_⟩
    · simpa only [HighPremiumArea.max_meanReward_eq_right hij hm'] using hs.1
    · filter_upwards [eventually_gt_nhds hc] with c hc'
      exact HighPremiumMeasureValue.value_eq_activeLevel hF heta hi hij hm' hc'

/-- A globally defined real extension used only for ordinary derivatives
at strictly positive costs, where the actual value is proved finite. -/
def realValue {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
    {F x : ℝ} (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (eta i j : ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (initial : Fin 2) (cost : ℝ) : ℝ :=
  (CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
    eta (max cost 0) (le_max_right cost 0) 𝓕 initial).toReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

include hnull

/-- Every actual roots-and-area band has a genuine admissible policy with
integrable counts and the asserted gain, without a small-cost restriction. -/
theorem exists_attaining_band {eta cost i j g u w : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) (initial : Fin 2) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hb.cost_pos.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hb.cost_pos.le p = (g : EReal) := by
  obtain ⟨p, hcount, hlim, hgain, _⟩ :=
    AdjacentPolicyControl.exists_attaining_calibrated hBF hBmeas hBcont hnull
      hF hx hb.cost_pos (pair_bands hb) (pair_separation u w) initial
  exact ⟨p, hcount, by simpa only [pair_gain] using hlim,
    by simpa only [pair_gain] using hgain⟩

/-- The actual band gain is a lower bound for the full stochastic supremum. -/
theorem band_le_value {eta cost i j g u w : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) (initial : Fin 2) :
    (g : EReal) ≤ CIRSwitchingControl.value S (PairBandValue.levels i j)
      (fun _ => 0) eta cost hb.cost_pos.le 𝓕 initial := by
  obtain ⟨p, _, _, hp⟩ := exists_attaining_band hBF hBmeas hBcont hnull F x hF hx hb initial
  rw [← hp]
  exact CIRSwitchingControl.gain_le_value S _ _ _ _ _ p

/-- The inactive pair value, including equality at the critical cost, is
the better holding reward for the full admissible stopping-time class. -/
theorem value_eq_bestHolding_of_inactive {eta cost i j : ℝ}
    (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hc : 0 < cost) (hcost : PairCost.gammaCost F eta i j ≤ cost) (initial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial =
        ((max (PairCost.meanReward eta i) (PairCost.meanReward eta j) : ℝ) : EReal) := by
  have hl : (fun k : Fin 2 => PairMeasureThreshold.pairLevel i j k) =
      PairBandValue.levels i j := by
    funext k
    fin_cases k <;> rfl
  have ht := FiniteMenuControl.value_eq_anchor_of_threshold hBF hBmeas hBcont hnull
    F x hF hx heta (PairMeasureThreshold.pairLevel_order hij) hm hc
      (by simpa only [PairMeasureThreshold.pair_threshold_eq hF heta hij hm] using hcost)
      initial
  simpa only [hl, PairMeasureThreshold.pairLevel_zero,
    PairCost.max_meanReward_eq_left hij hm] using ht

/-- Permanent holding of the lower label, after at most one initialization
switch, is an actual optimal policy in the inactive regime. -/
theorem holding_gain_eq_value_of_inactive {eta cost i j : ℝ}
    (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hc : 0 < cost) (hcost : PairCost.gammaCost F eta i j ≤ cost) (initial : Fin 2) :
    CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0) eta cost hc.le
      (PolicyInitializationGain.transfer (CIRSwitchingControl.Policy.hold 𝓕 (0 : Fin 2)) initial) =
        CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le 𝓕 initial := by
  rw [PolicyInitializationGain.gain_transfer,
    CIRHoldingGain.gain_hold,
    value_eq_bestHolding_of_inactive hBF hBmeas hBcont hnull F x hF hx
      heta hij hm hc hcost initial]
  rw [PairCost.max_meanReward_eq_left hij hm]
  simp only [PairBandValue.levels_zero, sub_zero, PairCost.meanReward, mul_comm]

/-- Global optimality of any genuine roots-and-area band over all actual
admissible stopping-time policies. -/
theorem value_eq_of_band {eta cost i j g u w : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) (initial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
      eta cost hb.cost_pos.le 𝓕 initial = (g : EReal) :=
  le_antisymm
    (PairStochasticCertificate.value_le_band hBF hBmeas hBcont hnull F x hF hx hb initial)
    (band_le_value hBF hBmeas hBcont hnull F x hF hx hb initial)

/-- At every positive cost the stochastic supremum equals the already
proved analytic pair value. All finite and infinite expected-count policies
remain in the supremum; no value identification is an input. -/
theorem value_eq_measure {eta cost i j : ℝ}
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost) (initial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial =
        (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta : EReal) := by
  by_cases hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j
  · obtain ⟨g, u, w, _, hb⟩ := exists_active_band hF heta hi hij hc hactive
    rw [value_eq_of_band hBF hBmeas hBcont hnull F x hF hx hb initial,
      ActivePairMeasureValue.value_eq_of_roots hF heta hij hb.midpoint hb.lower_pos
        hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root hb.area_eq]
  · have hm : eta < (i + j) / 2 := by
      by_contra hm
      rw [HighPremiumPair.extendedGammaCost_eq_top hF hij (le_of_not_gt hm)
        (by linarith)] at hactive
      exact hactive ENNReal.ofReal_lt_top
    have hcost : PairCost.gammaCost F eta i j ≤ cost := by
      have hle := le_of_not_gt hactive
      simpa only [HighPremiumPair.extendedGammaCost_eq_ofReal hF heta hij hm,
        ENNReal.ofReal_le_ofReal_iff hc.le] using hle
    have hl : (fun k : Fin 2 => PairMeasureThreshold.pairLevel i j k) =
        PairBandValue.levels i j := by
      funext k
      fin_cases k <;> rfl
    have hmval : BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta =
        max (PairCost.meanReward eta i) (PairCost.meanReward eta j) := by
      simpa only [PairMeasureThreshold.value, PairMeasureThreshold.bestHolding, hl] using
        (PairMeasureThreshold.value_eq_bestHolding_iff hF heta hij hm hc.le).2 hcost
    rw [hmval]
    exact value_eq_bestHolding_of_inactive hBF hBmeas hBcont hnull F x hF hx
      heta hij hm hc hcost initial

/-- The actual two-label inactivity criterion uses the extended critical
cost, so it also covers the infinite-critical-cost premium regimes. -/
theorem value_eq_bestHolding_iff_extendedCost_le {eta cost i j : ℝ}
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost) (initial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial =
        ((max (PairCost.meanReward eta i) (PairCost.meanReward eta j) : ℝ) : EReal) ↔
      HighPremiumPair.extendedGammaCost F eta i j ≤ ENNReal.ofReal cost := by
  rw [value_eq_measure hBF hBmeas hBcont hnull F x hF hx heta hi hij hc initial,
    EReal.coe_eq_coe_iff]
  exact HighPremiumMeasureValue.value_eq_bestHolding_iff_extendedCost_le hF heta hi hij hc

/-- In the entire active region, actual finite bands attain the full
stochastic value from either initial label. -/
theorem exists_optimal_active {eta cost i j : ℝ}
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j)
    (initial : Fin 2) :
    ∃ g u w, g ∈ Ioo (max (PairCost.meanReward eta i) (PairCost.meanReward eta j))
        (PairArea.curve F eta i j (PairArea.peak eta i j)) ∧
      ActivePairHuber.Band F eta cost i j g u w ∧
      CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le 𝓕 initial = (g : EReal) ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        Tendsto (fun t : ℝ =>
          CIRSwitchingControl.finiteGain S (PairBandValue.levels i j) (fun _ => 0)
            eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
        CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le p = (g : EReal) := by
  obtain ⟨g, u, w, hg, hb⟩ := exists_active_band hF heta hi hij hc hactive
  exact ⟨g, u, w, hg, hb, value_eq_of_band hBF hBmeas hBcont hnull F x hF hx hb initial,
    exists_attaining_band hBF hBmeas hBcont hnull F x hF hx hb initial⟩

theorem realValue_eq_measure {eta cost i j : ℝ}
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost) (initial : Fin 2) :
    realValue S eta i j 𝓕 initial cost =
      BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta := by
  simpa only [realValue, max_eq_left hc.le, EReal.toReal_coe] using
    congrArg EReal.toReal
      (value_eq_measure hBF hBmeas hBcont hnull F x hF hx heta hi hij hc initial)

/-- Exact pair optimality with the area and actual value derivatives, all
at the same actual optimal band. This does not assume a count-rate limit. -/
theorem exists_optimal_active_with_derivatives {eta cost i j : ℝ}
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j)
    (initial : Fin 2) :
    ∃ g u w, g ∈ Ioo (max (PairCost.meanReward eta i) (PairCost.meanReward eta j))
        (PairArea.curve F eta i j (PairArea.peak eta i j)) ∧
      ActivePairHuber.Band F eta cost i j g u w ∧
      CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le 𝓕 initial = (g : EReal) ∧
      HasDerivAt (PairArea.area F eta i j) (-CycleNumerator.duration F u w) g ∧
      HasDerivAt (realValue S eta i j 𝓕 initial) (-2 / CycleNumerator.duration F u w) cost ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        Tendsto (fun t : ℝ =>
          CIRSwitchingControl.finiteGain S (PairBandValue.levels i j) (fun _ => 0)
            eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
        CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le p = (g : EReal) := by
  obtain ⟨g, u, w, hg, hb, harea, hderiv⟩ :=
    exists_active_band_with_derivatives hF heta hi hij hc hactive
  refine ⟨g, u, w, hg, hb, value_eq_of_band hBF hBmeas hBcont hnull F x hF hx hb initial,
    harea, hderiv.congr_of_eventuallyEq ?_,
    exists_attaining_band hBF hBmeas hBcont hnull F x hF hx hb initial⟩
  filter_upwards [eventually_gt_nhds hc] with c hc'
  exact realValue_eq_measure hBF hBmeas hBcont hnull F x hF hx heta hi hij hc' initial

/-- The initialized permanent-holding policy also has genuine integrable
counts and expected-average convergence, not merely equality of liminf gains. -/
theorem exists_optimal_inactive {eta cost i j : ℝ}
    (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hc : 0 < cost) (hcost : PairCost.gammaCost F eta i j ≤ cost) (initial : Fin 2) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop
        (𝓝 (CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le 𝓕 initial)) ∧
      CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le p = CIRSwitchingControl.value S (PairBandValue.levels i j)
          (fun _ => 0) eta cost hc.le 𝓕 initial := by
  let p₀ := CIRSwitchingControl.Policy.hold (μ := μ) 𝓕 (0 : Fin 2)
  refine ⟨PolicyInitializationGain.transfer p₀ initial, ?_, ?_,
    holding_gain_eq_value_of_inactive hBF hBmeas hBcont hnull F x hF hx
      heta hij hm hc hcost initial⟩
  · intro T
    apply (PolicyInitializationGain.transfer_count_integrable_iff p₀ initial T).2
    simpa only [p₀, CIRSwitchingControl.Policy.hold_count, Nat.cast_zero] using
      (integrable_const (0 : ℝ) : Integrable (fun _ : Ω => (0 : ℝ)) μ)
  · rw [value_eq_bestHolding_of_inactive hBF hBmeas hBcont hnull F x hF hx
      heta hij hm hc hcost initial, PairCost.max_meanReward_eq_left hij hm]
    have ht := PolicyInitializationGain.average_transfer_tendsto S (PairBandValue.levels i j)
      (fun _ => 0) eta cost hc.le p₀ initial
      (CIRHoldingGain.average_hold_tendsto S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le 𝓕 0)
    simpa only [PairBandValue.levels_zero, sub_zero, PairCost.meanReward, mul_comm] using ht

/-- Actual pair optimality and attainment for every finite positive cost.
The policy has finite expected counts on every finite horizon, although
the supremum itself ranges over the entire admissible class. -/
theorem exists_optimal_policy {eta cost i j : ℝ}
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hc : 0 < cost) (initial : Fin 2) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop
        (𝓝 (CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
          eta cost hc.le 𝓕 initial)) ∧
      CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le p = CIRSwitchingControl.value S (PairBandValue.levels i j)
          (fun _ => 0) eta cost hc.le 𝓕 initial := by
  by_cases hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j
  · obtain ⟨g, u, w, _, _, hv, p, hcount, hlim, hgain⟩ :=
      exists_optimal_active hBF hBmeas hBcont hnull F x hF hx heta hi hij hc hactive initial
    exact ⟨p, hcount, by simpa only [hv] using hlim, hgain.trans hv.symm⟩
  · have hm : eta < (i + j) / 2 := by
      by_contra hm
      rw [HighPremiumPair.extendedGammaCost_eq_top hF hij (le_of_not_gt hm)
        (by linarith)] at hactive
      exact hactive ENNReal.ofReal_lt_top
    have hcost : PairCost.gammaCost F eta i j ≤ cost := by
      have hle := le_of_not_gt hactive
      simpa only [HighPremiumPair.extendedGammaCost_eq_ofReal hF heta hij hm,
        ENNReal.ofReal_le_ofReal_iff hc.le] using hle
    exact exists_optimal_inactive hBF hBmeas hBcont hnull F x hF hx
      heta hij hm hc hcost initial

end ItoPort.PairControl
