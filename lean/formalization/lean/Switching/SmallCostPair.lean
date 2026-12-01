import Switching.ActivePairMeasureValue
import Switching.PairMeasureThreshold

/-!
# Collapse of the actual active band at small switching cost

In the low-premium regime the unique area level tends to the curve maximum.
Every pair of active roots consequently lies in any prescribed positive
neighborhood of the reward crossing, for all sufficiently small costs.
No root selection or asymptotic expansion is assumed.
-/

noncomputable section
namespace Switching.SmallCostPair
open Set Filter
open scoped Topology

/-- The open active cost interval contains a right neighborhood of zero. -/
theorem eventually_active {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioo 0 (PairCost.gammaCost F eta i j) := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (PairMeasureThreshold.gammaCost_pos hF heta hij hm)).filter_mono
      nhdsWithin_le_nhds] with c hc hbelow
  exact ⟨hc, hbelow⟩

theorem activeLevel_tendsto_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    Tendsto (PairAreaDerivative.activeLevel F eta i j) (𝓝[>] 0)
      (𝓝 (PairArea.curve F eta i j (PairArea.peak eta i j))) := by
  have hbp := PairArea.anchor_lt_peak hF heta hij (heta.trans hm)
  have hA := PairArea.area_strictAntiOn hF heta hij hm
  have ha := eventually_active hF heta hij hm
  apply tendsto_order.2
  constructor
  · intro z hz
    by_cases hzB : z ≤ PairCost.meanReward eta i
    · filter_upwards [ha] with c hc
      exact hzB.trans_lt (PairAreaDerivative.activeLevel_spec hF heta hij hm hc.1 hc.2).1.1
    · have hBz := lt_of_not_ge hzB
      have hzmem : z ∈ Icc (PairCost.meanReward eta i)
          (PairArea.curve F eta i j (PairArea.peak eta i j)) := ⟨hBz.le, hz.le⟩
      have hAz : 0 < PairArea.area F eta i j z := by
        have ht := hA hzmem ⟨hbp.le, le_rfl⟩ hz
        rwa [PairArea.area_at_peak hF heta hij (heta.trans hm)] at ht
      have hlin : Tendsto (fun c : ℝ => 2 * c) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
        convert (continuousAt_const.mul continuousAt_id :
          ContinuousAt (fun c : ℝ => 2 * c) 0).tendsto.mono_left nhdsWithin_le_nhds
          using 1
        norm_num
      filter_upwards [ha, hlin.eventually (eventually_lt_nhds hAz)] with c hc hcz
      have hs := PairAreaDerivative.activeLevel_spec hF heta hij hm hc.1 hc.2
      by_contra h
      have hle := hA.antitoneOn ⟨hs.1.1.le, hs.1.2.le⟩ hzmem (le_of_not_gt h)
      rw [hs.2] at hle
      exact not_lt_of_ge hle hcz
  · intro z hz
    filter_upwards [ha] with c hc
    exact (PairAreaDerivative.activeLevel_spec hF heta hij hm hc.1 hc.2).1.2.trans hz

theorem value_tendsto_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    Tendsto (fun c => BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta)
      (𝓝[>] 0) (𝓝 (PairArea.curve F eta i j (PairArea.peak eta i j))) := by
  apply (activeLevel_tendsto_peak hF heta hij hm).congr'
  filter_upwards [eventually_active hF heta hij hm] with c hc
  exact (ActivePairMeasureValue.value_eq_activeLevel hF heta hij hm hc.1 hc.2).symm

/-- Simple order on the two branches localizes every actual pair of roots. -/
theorem roots_mem_neighborhood {F eta i j g u w a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (ha : 0 < a) (hap : a < PairArea.peak eta i j) (hpb : PairArea.peak eta i j < b)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (hag : PairArea.curve F eta i j a < g) (hbg : PairArea.curve F eta i j b < g) :
    a < u ∧ w < b := by
  constructor
  · by_contra h
    have he := (PairArea.curve_strictMonoOn hF heta hij hm).monotoneOn
      ⟨hu.le, hup.le⟩ ⟨ha.le, hap.le⟩ (le_of_not_gt h)
    rw [hueq] at he
    exact not_lt_of_ge he hag
  · by_contra h
    have he := (PairArea.curve_strictAntiOn hF heta hij hm).antitoneOn
      hpb.le hpw.le (le_of_not_gt h)
    rw [hweq] at he
    exact not_lt_of_ge he hbg

/-- Every sufficiently small positive cost has its actual attaining band
inside the prescribed interval around the crossing. -/
theorem eventually_band_in_neighborhood {F eta i j a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (ha : 0 < a) (hap : a < PairArea.peak eta i j) (hpb : PairArea.peak eta i j < b) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ u w,
      0 < u ∧ a < u ∧ u < PairArea.peak eta i j ∧ PairArea.peak eta i j < w ∧ w < b ∧
      PairArea.curve F eta i j u = PairAreaDerivative.activeLevel F eta i j c ∧
      PairArea.curve F eta i j w = PairAreaDerivative.activeLevel F eta i j c ∧
      PairArea.area F eta i j (PairAreaDerivative.activeLevel F eta i j c) = 2 * c ∧
      PairBandValue.objective F eta c i j u w =
        BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta := by
  have hp := PairArea.peak_pos heta (heta.trans hm)
  have hleft := PairArea.curve_strictMonoOn hF heta hij (heta.trans hm)
    ⟨ha.le, hap.le⟩ ⟨hp.le, le_rfl⟩ hap
  have hright := PairArea.curve_strictAntiOn hF heta hij (heta.trans hm)
    (by simp only [mem_Ici]; exact le_rfl) hpb.le hpb
  have ht := activeLevel_tendsto_peak hF heta hij hm
  filter_upwards [eventually_active hF heta hij hm,
    ht.eventually (eventually_gt_nhds hleft), ht.eventually (eventually_gt_nhds hright)]
    with c hc hca hcb
  have hs := PairAreaDerivative.activeLevel_spec hF heta hij hm hc.1 hc.2
  obtain ⟨u, w, hu, hup, hpw, _, hueq, hweq⟩ :=
    PairArea.exists_band_roots hF heta hij hm hs.1.1 hs.1.2
  have hab := roots_mem_neighborhood hF heta hij (heta.trans hm) ha hap hpb
    hu hup hpw hueq hweq hca hcb
  refine ⟨u, w, hu, hab.1, hup, hpw, hab.2, hueq, hweq, hs.2, ?_⟩
  rw [ActivePairMeasureValue.value_eq_activeLevel hF heta hij hm hc.1 hc.2]
  exact PairBandValue.objective_eq_of_roots hF heta hij (heta.trans hm) hu hup hpw hueq hweq hs.2

end Switching.SmallCostPair
end
