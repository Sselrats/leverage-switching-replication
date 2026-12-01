import Switching.SmallCostPair

/-!
# Canonical active roots and the small-cost switching mass

The two roots are selected from the proved monotone branches, not supplied
as external functions. Their collapse makes the actual Green duration
vanish and its normalized switching mass diverge as cost tends to zero.
-/

noncomputable section
namespace Switching.PairActiveRoots
open Set Filter MeasureTheory
open scoped Topology BigOperators

def lower (F eta i j cost : ℝ) : ℝ :=
  Function.invFunOn (PairArea.curve F eta i j) (Ioo 0 (PairArea.peak eta i j))
    (PairAreaDerivative.activeLevel F eta i j cost)

def upper (F eta i j cost : ℝ) : ℝ :=
  Function.invFunOn (PairArea.curve F eta i j) (Ioi (PairArea.peak eta i j))
    (PairAreaDerivative.activeLevel F eta i j cost)

theorem spec {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hcost : 0 < cost) (hbelow : cost < PairCost.gammaCost F eta i j) :
    0 < lower F eta i j cost ∧ lower F eta i j cost < PairArea.peak eta i j ∧
      PairArea.peak eta i j < upper F eta i j cost ∧
      PairArea.curve F eta i j (lower F eta i j cost) = PairAreaDerivative.activeLevel F eta i j cost ∧
      PairArea.curve F eta i j (upper F eta i j cost) = PairAreaDerivative.activeLevel F eta i j cost := by
  have hs := PairAreaDerivative.activeLevel_spec hF heta hij hm hcost hbelow
  obtain ⟨u, w, hu, hup, hpw, _, hueq, hweq⟩ :=
    PairArea.exists_band_roots hF heta hij hm hs.1.1 hs.1.2
  have hexl : ∃ x ∈ Ioo 0 (PairArea.peak eta i j),
      PairArea.curve F eta i j x = PairAreaDerivative.activeLevel F eta i j cost :=
    ⟨u, ⟨hu, hup⟩, hueq⟩
  have hexr : ∃ x ∈ Ioi (PairArea.peak eta i j),
      PairArea.curve F eta i j x = PairAreaDerivative.activeLevel F eta i j cost := ⟨w, hpw, hweq⟩
  exact ⟨(Function.invFunOn_mem hexl).1, (Function.invFunOn_mem hexl).2,
    Function.invFunOn_mem hexr, Function.invFunOn_eq hexl, Function.invFunOn_eq hexr⟩

theorem lower_tendsto_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    Tendsto (lower F eta i j) (𝓝[>] 0) (𝓝 (PairArea.peak eta i j)) := by
  have hp := PairArea.peak_pos heta (heta.trans hm)
  have ha := SmallCostPair.eventually_active hF heta hij hm
  apply tendsto_order.2
  constructor
  · intro z hz
    by_cases hz0 : z ≤ 0
    · filter_upwards [ha] with c hc
      exact hz0.trans_lt (spec hF heta hij hm hc.1 hc.2).1
    · have hzpos := lt_of_not_ge hz0
      have hzcurve := PairArea.curve_strictMonoOn hF heta hij (heta.trans hm)
        ⟨hzpos.le, hz.le⟩ ⟨hp.le, le_rfl⟩ hz
      filter_upwards [ha, (SmallCostPair.activeLevel_tendsto_peak hF heta hij hm).eventually
        (eventually_gt_nhds hzcurve)] with c hc hcg
      have hs := spec hF heta hij hm hc.1 hc.2
      by_contra h
      have he := (PairArea.curve_strictMonoOn hF heta hij (heta.trans hm)).monotoneOn
        ⟨hs.1.le, hs.2.1.le⟩ ⟨hzpos.le, hz.le⟩ (le_of_not_gt h)
      rw [hs.2.2.2.1] at he
      exact not_lt_of_ge he hcg
  · intro z hz
    filter_upwards [ha] with c hc
    exact (spec hF heta hij hm hc.1 hc.2).2.1.trans hz

theorem upper_tendsto_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    Tendsto (upper F eta i j) (𝓝[>] 0) (𝓝 (PairArea.peak eta i j)) := by
  have ha := SmallCostPair.eventually_active hF heta hij hm
  apply tendsto_order.2
  constructor
  · intro z hz
    filter_upwards [ha] with c hc
    exact hz.trans (spec hF heta hij hm hc.1 hc.2).2.2.1
  · intro z hz
    have hzcurve := PairArea.curve_strictAntiOn hF heta hij (heta.trans hm)
      (by simp only [mem_Ici]; exact le_rfl) hz.le hz
    filter_upwards [ha, (SmallCostPair.activeLevel_tendsto_peak hF heta hij hm).eventually
      (eventually_gt_nhds hzcurve)] with c hc hcg
    have hs := spec hF heta hij hm hc.1 hc.2
    by_contra h
    have he := (PairArea.curve_strictAntiOn hF heta hij (heta.trans hm)).antitoneOn
      hz.le hs.2.2.1.le (le_of_not_gt h)
    rw [hs.2.2.2.2] at he
    exact not_lt_of_ge he hcg

theorem duration_tendsto_zero {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    Tendsto (fun c => CycleNumerator.duration F (lower F eta i j c) (upper F eta i j c))
      (𝓝[>] 0) (𝓝 0) := by
  let p := PairArea.peak eta i j
  have hp : 0 < p := PairArea.peak_pos heta (heta.trans hm)
  let f := GreenOccupationKernel.reciprocalFlux F
  have hc : ContinuousAt f p :=
    (GreenPoisson.flux_hasDerivAt hF hp).continuousAt.inv₀ (GreenPoisson.flux_pos hF hp).ne'
  have hi := intervalIntegral.integral_hasDerivAt_right (f := f)
    (IntervalIntegrable.refl)
    ((GreenOccupationKernel.reciprocalFlux_measurable hF).aestronglyMeasurable.stronglyMeasurableAtFilter)
    hc
  have hl := hi.continuousAt.tendsto.comp (lower_tendsto_peak hF heta hij hm)
  have hu := hi.continuousAt.tendsto.comp (upper_tendsto_peak hF heta hij hm)
  have ht : Tendsto (fun c => (∫ x in p..upper F eta i j c, f x) -
      ∫ x in p..lower F eta i j c, f x) (𝓝[>] 0) (𝓝 0) := by
    simpa using hu.sub hl
  apply ht.congr'
  filter_upwards [SmallCostPair.eventually_active hF heta hij hm] with c hcost
  have hs := spec hF heta hij hm hcost.1 hcost.2
  exact intervalIntegral.integral_interval_sub_left
    (CycleNumerator.reciprocal_flux_intervalIntegrable hF hp hs.2.2.1.le)
    (CycleNumerator.reciprocal_flux_intervalIntegrable hF hs.1 hs.2.1.le).symm

theorem switchingMass_tendsto_atTop {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    Tendsto (fun c => 2 / CycleNumerator.duration F (lower F eta i j c) (upper F eta i j c))
      (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun c => CycleNumerator.duration F (lower F eta i j c) (upper F eta i j c))
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨duration_tendsto_zero hF heta hij hm, ?_⟩
    filter_upwards [SmallCostPair.eventually_active hF heta hij hm] with c hc
    have hs := spec hF heta hij hm hc.1 hc.2
    exact CycleNumerator.duration_pos hF hs.1 (hs.2.1.trans hs.2.2.1)
  simpa only [div_eq_mul_inv, Function.comp_apply] using
    (tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop (by norm_num : (0 : ℝ) < 2)

theorem value_hasDerivAt {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hcost : 0 < cost) (hbelow : cost < PairCost.gammaCost F eta i j) :
    HasDerivAt (fun c => BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta)
      (-2 / CycleNumerator.duration F (lower F eta i j cost) (upper F eta i j cost)) cost := by
  have hs := spec hF heta hij hm hcost hbelow
  apply (PairAreaDerivative.activeLevel_hasDerivAt_of_roots hF heta hij hm hcost hbelow
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show cost ∈ Ioo 0 (PairCost.gammaCost F eta i j)
    from ⟨hcost, hbelow⟩)] with c hc
  exact ActivePairMeasureValue.value_eq_activeLevel hF heta hij hm hc.1 hc.2

/-- This is the mass of the actual atomic switching measures. -/
theorem actual_switchingMass_tendsto_atTop {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    Tendsto (fun c => ∑ e, (PairBandOccupation.switching F
      (lower F eta i j c) (upper F eta i j c) e).real univ) (𝓝[>] 0) atTop := by
  apply (switchingMass_tendsto_atTop hF heta hij hm).congr'
  filter_upwards [SmallCostPair.eventually_active hF heta hij hm] with c hc
  have hs := spec hF heta hij hm hc.1 hc.2
  exact (PairBandOccupation.switching_mass hF hs.1 (hs.2.1.trans hs.2.2.1)).symm

theorem value_deriv_tendsto_atBot {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    Tendsto (deriv (fun c => BalancedPremium.value F 1 (PairBandValue.levels i j)
      (fun _ => 0) c eta)) (𝓝[>] 0) atBot := by
  have ht := tendsto_neg_atTop_atBot.comp (switchingMass_tendsto_atTop hF heta hij hm)
  apply ht.congr'
  filter_upwards [SmallCostPair.eventually_active hF heta hij hm] with c hc
  rw [(value_hasDerivAt hF heta hij hm hc.1 hc.2).deriv]
  dsimp only [Function.comp_apply]
  ring

end Switching.PairActiveRoots
end
