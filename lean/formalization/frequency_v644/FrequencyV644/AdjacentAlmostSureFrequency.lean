import FrequencyV644.AdjacentPathCount
import FrequencyV644.PairBandAlmostSureFrequency
import FrequencyV644.InitializedAdjacentOptimality
import ItoPort.ControlCountRate

/-!
# Almost-sure switching frequency of the optimal adjacent policy

Each intervention of the aligned finite chain crosses one edge. Its edge counts
are the counts of binary hitting policies started on the corresponding sides of
the bands. The finite initialization contributes its exact number of charged
switches. All pairwise laws hold on one probability-one event for a fixed cost.
-/

noncomputable section
namespace ItoPort.AdjacentAlmostSureFrequency
open Switching MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
  (hBc : ∀ ω, Continuous (fun t => B t ω))
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "CIRState" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x hF hx
local notation "adaptedCIR" => CIRConstructedProcess.adapted_to_filtered hBF hBm hBc hnull F x hF hx

variable {N : ℕ} {u w δ : Fin N → ℝ}

/-- Almost-sure rate for the indexed interventions of the initialized chain at
any strictly separated positive bands and from every deterministic start. -/
theorem initialized_count_div_tendsto
    (hsep : ∀ r s, r < s → w s < u r) (hu : ∀ r, 0 < u r)
    (hband : ∀ r, u r < w r) (initial : Fin (N + 1)) :
    let p := PolicyInitialization.initializedChainPolicy (μ := μ)
      u w x initial hsep hband adaptedCIR (CIRState).continuous (CIRState).initial
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ =>
      (SwitchingCount.count p.times t.toNNReal ω : ℝ) / t)
      atTop (𝓝 (∑ r, 2 / CycleNumerator.duration F (u r) (w r))) := by
  classical
  let j := PolicyInitialization.alignedLabel u w hband x initial
  let m := PolicyInitialization.stepCount initial j
  let pair (r : Fin N) := HysteresisPolicy.times (CIRState).process (u r) (w r) (decide (r.val < j.val))
  let rate (r : Fin N) := 2 / CycleNumerator.duration F (u r) (w r)
  have hpairs (r : Fin N) : ∀ᵐ ω ∂μ, Tendsto (fun T : ℝ≥0 =>
      (SwitchingCount.count (pair r) T ω : ℝ) / T) atTop (𝓝 (rate r)) :=
    PairBandAlmostSureFrequency.constructed_count_div_tendsto hBF hBm hBc hnull F x hF hx
      (hu r) (hband r) (decide (r.val < j.val))
  intro p
  filter_upwards [PolicyInitialization.initialized_count (μ := μ) u w x initial hsep hband
    adaptedCIR (CIRState).continuous (CIRState).initial, ae_all_iff.mpr hpairs] with ω hinitCount hpair
  have hj : FiniteChainHysteresis.ContinuationClosed u w j ((CIRState).process 0 ω) := by
    rw [(CIRState).initial]
    exact PolicyInitialization.alignedLabel_spec u w hband x initial
  have hcount (T : ℝ≥0) : SwitchingCount.count p.times T ω =
      m + ∑ r, SwitchingCount.count (pair r) T ω :=
    (hinitCount T).trans (congrArg (m + ·)
      (AdjacentPathCount.count_eq_sum u w j hsep hband (CIRState).continuous hj T))
  have hsum := tendsto_finsetSum Finset.univ (fun r _ => hpair r)
  have hprefix : Tendsto (fun T : ℝ≥0 => (m : ℝ) / T) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_div_atTop (m : ℝ)
  have hnn : Tendsto (fun T : ℝ≥0 => (SwitchingCount.count p.times T ω : ℝ) / T)
      atTop (𝓝 (∑ r, rate r)) := by
    simpa only [hcount, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div, zero_add]
      using hprefix.add hsum
  apply (hnn.comp tendsto_real_toNNReal_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, Real.coe_toNNReal t ht]

/-- On one positive interval, the analytic bands serve every initial state and
label. The same named policy attains the full value and realizes the expected
and almost-sure rates. Both counts include the charged switches at time zero. -/
theorem exists_cost_interval_optimal_adjacent_rate
    {eta : ℝ} {level : Fin (N + 1) → ℝ}
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      ∃ u w δ : Fin N → ℝ, ∃ hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ,
      ∀ (x : ℝ) (hx : 0 < x) (initial : Fin (N + 1)),
      let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x hF hx
      let p := PolicyInitialization.initializedChainPolicy (μ := μ) u w x initial
        hb.strict_separation hb.optimal.ordered
        (CIRConstructedProcess.adapted_to_filtered hBF hBm hBc hnull F x hF hx)
        S.continuous S.initial
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
          CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial ∧
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop
          (𝓝 (SmallCostAdjacentLower.incrementSum F eta level cost : EReal)) ∧
        (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
          (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
          (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) ∧
        Tendsto (fun t : ℝ => (∫ ω, (SwitchingCount.count p.times t.toNNReal ω : ℝ) ∂μ) / t)
          atTop (𝓝 (∑ r, 2 / CycleNumerator.duration F (u r) (w r))) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => (SwitchingCount.count p.times t.toNNReal ω : ℝ) / t)
          atTop (𝓝 (∑ r, 2 / CycleNumerator.duration F (u r) (w r)))) := by
  obtain ⟨c₀, hc₀, hbands⟩ := SmallCostAdjacentCriteria.exists_cost_interval hF heta hnonneg hlevel
  refine ⟨c₀, hc₀, fun cost hc hs => ?_⟩
  obtain ⟨u, w, δ, hb⟩ := hbands cost hc hs
  refine ⟨u, w, δ, hb, ?_⟩
  intro x hx initial S p
  obtain ⟨hg, hN, havg, hadj⟩ := InitializedAdjacentOptimality.optimal
    hBF hBm hBc hnull F x hF hx heta hc hnonneg hlevel hb initial
  refine ⟨hg, hN, havg, hadj, ?_, initialized_count_div_tendsto hBF hBm hBc hnull F x hF hx
    hb.strict_separation hb.optimal.positive hb.optimal.ordered initial⟩
  have hd := AdjacentCostDerivative.incrementSum_hasDerivAt hF heta hc hnonneg hlevel hb.optimal
  have hrate := ControlCountRate.expectedCount_rate_tendsto S p level (fun _ => 0) eta cost hc.le
    (SmallCostAdjacentLower.incrementSum F eta level) hd hN havg
  apply (by simpa only [ControlCountRate.expectedCount, neg_neg] using hrate : _ → _)
  filter_upwards [eventually_gt_nhds hc, eventually_lt_nhds hs] with d hd0 hds
  obtain ⟨u', w', δ', hb'⟩ := hbands d hd0 hds
  exact ControlCountRate.adjacent_payoff_upper_error hBF hBm hBc hnull F x hF hx
    heta hd0 hnonneg hlevel hb' p hN

/-- The same charged policy on the original filtered basis with an a.e.-continuous
Brownian driver. The initial state and label are chosen after the bands. -/
theorem exists_cost_interval_optimal_adjacent_rate_ae_driver
    {eta : ℝ} {level : Fin (N + 1) → ℝ}
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      ∃ u w δ : Fin N → ℝ, ∃ hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ,
      ∀ (x : ℝ) (hx : 0 < x) (initial : Fin (N + 1)),
      let S := ActualCIRControl.solution hBF hcont hnull F x hF hx
      let p := PolicyInitialization.initializedChainPolicy (μ := μ) u w x initial
        hb.strict_separation hb.optimal.ordered
        (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx)
        S.continuous S.initial
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
          CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial ∧
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop
          (𝓝 (SmallCostAdjacentLower.incrementSum F eta level cost : EReal)) ∧
        (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
          (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
          (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) ∧
        Tendsto (fun t : ℝ => (∫ ω, (SwitchingCount.count p.times t.toNNReal ω : ℝ) ∂μ) / t)
          atTop (𝓝 (∑ r, 2 / CycleNumerator.duration F (u r) (w r))) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => (SwitchingCount.count p.times t.toNNReal ω : ℝ) / t)
          atTop (𝓝 (∑ r, 2 / CycleNumerator.duration F (u r) (w r)))) :=
  exists_cost_interval_optimal_adjacent_rate (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F hF heta hnonneg hlevel

end ItoPort.AdjacentAlmostSureFrequency
