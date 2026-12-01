import Switching.AdjacentCostDerivative

/-!
# Canonical small-cost roots and switching-mass divergence for all premiums

The roots use the actual pair measure value on the two monotone branches.
All positive premiums are covered, including and above the midpoint. The
limits concern the actual Green duration and atomic switching measures.
-/

noncomputable section
namespace Switching.GeneralPairActiveRoots
open Set Filter MeasureTheory
open scoped Topology BigOperators

def value (F eta i j cost : ℝ) : ℝ :=
  BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta

def lower (F eta i j cost : ℝ) : ℝ :=
  Function.invFunOn (PairArea.curve F eta i j) (Ioo 0 (PairArea.peak eta i j)) (value F eta i j cost)

def upper (F eta i j cost : ℝ) : ℝ :=
  Function.invFunOn (PairArea.curve F eta i j) (Ioi (PairArea.peak eta i j)) (value F eta i j cost)

theorem canonical_band_of_band {F eta i j cost g u w : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) :
    ActivePairHuber.Band F eta cost i j (value F eta i j cost)
      (lower F eta i j cost) (upper F eta i j cost) := by
  have hv : value F eta i j cost = g :=
    ActivePairMeasureValue.value_eq_of_roots hb.parameter hb.premium hb.labels hb.midpoint
      hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root hb.area_eq
  have hexl : ∃ x ∈ Ioo 0 (PairArea.peak eta i j), PairArea.curve F eta i j x = value F eta i j cost :=
    ⟨u, ⟨hb.lower_pos, hb.lower_lt_peak⟩, hb.lower_root.trans hv.symm⟩
  have hexr : ∃ x ∈ Ioi (PairArea.peak eta i j), PairArea.curve F eta i j x = value F eta i j cost :=
    ⟨w, hb.peak_lt_upper, hb.upper_root.trans hv.symm⟩
  exact ⟨hb.parameter, hb.premium, hb.cost_pos, hb.labels, hb.midpoint,
    (Function.invFunOn_mem hexl).1, (Function.invFunOn_mem hexl).2, Function.invFunOn_mem hexr,
    Function.invFunOn_eq hexl, Function.invFunOn_eq hexr, hv ▸ hb.area_eq⟩

theorem eventually_band {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), ActivePairHuber.Band F eta cost i j (value F eta i j cost)
      (lower F eta i j cost) (upper F eta i j cost) := by
  have hm : 0 < (i + j) / 2 := by linarith
  have hp := PairArea.peak_pos heta hm
  have he := GeneralSmallCostPair.eventually_band_in_neighborhood hF heta hi hij
    (show 0 < PairArea.peak eta i j / 2 by linarith)
    (show PairArea.peak eta i j / 2 < PairArea.peak eta i j by linarith)
    (show PairArea.peak eta i j < 2 * PairArea.peak eta i j by linarith)
  filter_upwards [he, self_mem_nhdsWithin] with cost hc hcost
  obtain ⟨u, w, hu, _, hup, hpw, _, hueq, hweq, harea, _⟩ := hc
  exact canonical_band_of_band ⟨hF, heta, hcost, hij, hm, hu, hup, hpw, hueq, hweq, harea⟩

theorem lower_tendsto_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (lower F eta i j) (𝓝[>] 0) (𝓝 (PairArea.peak eta i j)) := by
  have hm : 0 < (i + j) / 2 := by linarith
  have hp := PairArea.peak_pos heta hm
  have ha := eventually_band hF heta hi hij
  apply tendsto_order.2
  constructor
  · intro z hz
    by_cases hz0 : z ≤ 0
    · filter_upwards [ha] with c hc
      exact hz0.trans_lt hc.lower_pos
    · have hzpos := lt_of_not_ge hz0
      have hzcurve := PairArea.curve_strictMonoOn hF heta hij hm
        ⟨hzpos.le, hz.le⟩ ⟨hp.le, le_rfl⟩ hz
      filter_upwards [ha, (GeneralSmallCostPair.value_tendsto_peak hF heta hi hij).eventually
        (eventually_gt_nhds hzcurve)] with c hc hcg
      by_contra h
      have he := (PairArea.curve_strictMonoOn hF heta hij hm).monotoneOn
        ⟨hc.lower_pos.le, hc.lower_lt_peak.le⟩ ⟨hzpos.le, hz.le⟩ (le_of_not_gt h)
      rw [hc.lower_root] at he
      exact not_lt_of_ge he hcg
  · intro z hz
    filter_upwards [ha] with c hc
    exact hc.lower_lt_peak.trans hz

theorem upper_tendsto_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (upper F eta i j) (𝓝[>] 0) (𝓝 (PairArea.peak eta i j)) := by
  have hm : 0 < (i + j) / 2 := by linarith
  have ha := eventually_band hF heta hi hij
  apply tendsto_order.2
  constructor
  · intro z hz
    filter_upwards [ha] with c hc
    exact hz.trans hc.peak_lt_upper
  · intro z hz
    have hzcurve := PairArea.curve_strictAntiOn hF heta hij hm
      (by simp only [mem_Ici]; exact le_rfl) hz.le hz
    filter_upwards [ha, (GeneralSmallCostPair.value_tendsto_peak hF heta hi hij).eventually
      (eventually_gt_nhds hzcurve)] with c hc hcg
    by_contra h
    have he := (PairArea.curve_strictAntiOn hF heta hij hm).antitoneOn
      hz.le hc.peak_lt_upper.le (le_of_not_gt h)
    rw [hc.upper_root] at he
    exact not_lt_of_ge he hcg

theorem duration_tendsto_zero {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun c => CycleNumerator.duration F (lower F eta i j c) (upper F eta i j c))
      (𝓝[>] 0) (𝓝 0) := by
  let p := PairArea.peak eta i j
  have hp : 0 < p := PairArea.peak_pos heta (by linarith)
  let f := GreenOccupationKernel.reciprocalFlux F
  have hc : ContinuousAt f p :=
    (GreenPoisson.flux_hasDerivAt hF hp).continuousAt.inv₀ (GreenPoisson.flux_pos hF hp).ne'
  have ht := intervalIntegral.integral_hasDerivAt_right (f := f) (IntervalIntegrable.refl)
    ((GreenOccupationKernel.reciprocalFlux_measurable hF).aestronglyMeasurable.stronglyMeasurableAtFilter) hc
  have hl := ht.continuousAt.tendsto.comp (lower_tendsto_peak hF heta hi hij)
  have hu := ht.continuousAt.tendsto.comp (upper_tendsto_peak hF heta hi hij)
  have hd : Tendsto (fun c => (∫ x in p..upper F eta i j c, f x) -
      ∫ x in p..lower F eta i j c, f x) (𝓝[>] 0) (𝓝 0) := by
    simpa using hu.sub hl
  apply hd.congr'
  filter_upwards [eventually_band hF heta hi hij] with c hb
  exact intervalIntegral.integral_interval_sub_left
    (CycleNumerator.reciprocal_flux_intervalIntegrable hF hp hb.peak_lt_upper.le)
    (CycleNumerator.reciprocal_flux_intervalIntegrable hF hb.lower_pos hb.lower_lt_peak.le).symm

theorem switchingMass_tendsto_atTop {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun c => 2 / CycleNumerator.duration F (lower F eta i j c) (upper F eta i j c))
      (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun c => CycleNumerator.duration F (lower F eta i j c) (upper F eta i j c))
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨duration_tendsto_zero hF heta hi hij, ?_⟩
    filter_upwards [eventually_band hF heta hi hij] with c hb
    exact CycleNumerator.duration_pos hF hb.lower_pos hb.ordered
  simpa only [div_eq_mul_inv, Function.comp_apply] using
    (tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop (by norm_num : (0 : ℝ) < 2)

theorem actual_switchingMass_tendsto_atTop {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun c => ∑ e, (PairBandOccupation.switching F
      (lower F eta i j c) (upper F eta i j c) e).real univ) (𝓝[>] 0) atTop := by
  apply (switchingMass_tendsto_atTop hF heta hi hij).congr'
  filter_upwards [eventually_band hF heta hi hij] with c hb
  exact (PairBandOccupation.switching_mass hF hb.lower_pos hb.ordered).symm

theorem value_deriv_tendsto_atBot {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (deriv (value F eta i j)) (𝓝[>] 0) atBot := by
  have ht := tendsto_neg_atTop_atBot.comp (switchingMass_tendsto_atTop hF heta hi hij)
  apply ht.congr'
  filter_upwards [eventually_band hF heta hi hij] with c hb
  change _ = deriv (fun c => BalancedPremium.value F 1 (PairBandValue.levels i j)
    (fun _ => 0) c eta) c
  rw [(AdjacentCostDerivative.pair_value_hasDerivAt hb hi).deriv]
  dsimp only [Function.comp_apply]
  ring

end Switching.GeneralPairActiveRoots
end
