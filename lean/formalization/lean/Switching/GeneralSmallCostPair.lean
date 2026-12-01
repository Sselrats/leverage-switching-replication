import Switching.HighPremiumMeasureValue
import Switching.PairFrictionlessValue

/-!
# Small-cost active bands for all positive premiums

Combining the finite- and infinite-critical-area regimes removes the
low-premium restriction from band localization at the reward crossing.
The values and attaining bands are those of the original measure problem.
-/

noncomputable section
namespace Switching.GeneralSmallCostPair
open Set Filter MeasureTheory
open scoped Topology

theorem high_activeLevel_tendsto_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) :
    Tendsto (HighPremiumMeasureValue.activeLevel F eta i j) (𝓝[>] 0)
      (𝓝 (PairArea.curve F eta i j (PairArea.peak eta i j))) := by
  have hmid : 0 < (i + j) / 2 := by linarith
  have hbp := HighPremiumArea.upper_anchor_lt_peak hF heta hij hmid
  have hA := HighPremiumArea.area_strictAntiOn hF heta hi hij hm
  have ha : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  apply tendsto_order.2
  constructor
  · intro z hz
    by_cases hzB : z ≤ PairCost.meanReward eta j
    · filter_upwards [ha] with c hc
      exact hzB.trans_lt (HighPremiumMeasureValue.activeLevel_spec hF heta hi hij hm hc).1.1
    · have hBz := lt_of_not_ge hzB
      have hzmem : z ∈ Ioc (PairCost.meanReward eta j)
          (PairArea.curve F eta i j (PairArea.peak eta i j)) := ⟨hBz, hz.le⟩
      have hAz : 0 < PairArea.area F eta i j z := by
        have ht := hA hzmem ⟨hbp, le_rfl⟩ hz
        rwa [PairArea.area_at_peak hF heta hij hmid] at ht
      have hlin : Tendsto (fun c : ℝ => 2 * c) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
        convert (continuousAt_const.mul continuousAt_id :
          ContinuousAt (fun c : ℝ => 2 * c) 0).tendsto.mono_left nhdsWithin_le_nhds using 1
        norm_num
      filter_upwards [ha, hlin.eventually (eventually_lt_nhds hAz)] with c hc hcz
      have hs := HighPremiumMeasureValue.activeLevel_spec hF heta hi hij hm hc
      by_contra h
      have hle := hA.antitoneOn ⟨hs.1.1, hs.1.2.le⟩ hzmem (le_of_not_gt h)
      rw [hs.2] at hle
      exact not_lt_of_ge hle hcz
  · intro z hz
    filter_upwards [ha] with c hc
    exact (HighPremiumMeasureValue.activeLevel_spec hF heta hi hij hm hc).1.2.trans hz

theorem value_tendsto_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun c => BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta)
      (𝓝[>] 0) (𝓝 (PairArea.curve F eta i j (PairArea.peak eta i j))) := by
  by_cases hm : eta < (i + j) / 2
  · exact SmallCostPair.value_tendsto_peak hF heta hij hm
  · apply (high_activeLevel_tendsto_peak hF heta hi hij (le_of_not_gt hm)).congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact (HighPremiumMeasureValue.value_eq_activeLevel hF heta hi hij (le_of_not_gt hm) hc).symm

/-- This localization applies on both sides of the premium midpoint,
including equality, with the actual measure value in the root equations. -/
theorem eventually_band_in_neighborhood {F eta i j a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (ha : 0 < a) (hap : a < PairArea.peak eta i j) (hpb : PairArea.peak eta i j < b) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ u w,
      0 < u ∧ a < u ∧ u < PairArea.peak eta i j ∧ PairArea.peak eta i j < w ∧ w < b ∧
      PairArea.curve F eta i j u =
        BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta ∧
      PairArea.curve F eta i j w =
        BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta ∧
      PairArea.area F eta i j (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta)
        = 2 * c ∧
      PairBandValue.objective F eta c i j u w =
        BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta := by
  by_cases hm : eta < (i + j) / 2
  · filter_upwards [SmallCostPair.eventually_band_in_neighborhood hF heta hij hm ha hap hpb,
      SmallCostPair.eventually_active hF heta hij hm] with c hc hcost
    rw [ActivePairMeasureValue.value_eq_activeLevel hF heta hij hm hcost.1 hcost.2] at hc ⊢
    exact hc
  · have hm' := le_of_not_gt hm
    have hmid : 0 < (i + j) / 2 := by linarith
    have hp := PairArea.peak_pos heta hmid
    have hleft := PairArea.curve_strictMonoOn hF heta hij hmid
      ⟨ha.le, hap.le⟩ ⟨hp.le, le_rfl⟩ hap
    have hright := PairArea.curve_strictAntiOn hF heta hij hmid
      (by simp only [mem_Ici]; exact le_rfl) hpb.le hpb
    have ht := high_activeLevel_tendsto_peak hF heta hi hij hm'
    filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_gt_nhds hleft),
      ht.eventually (eventually_gt_nhds hright)] with c hc hca hcb
    rw [HighPremiumMeasureValue.value_eq_activeLevel hF heta hi hij hm' hc]
    have hs := HighPremiumMeasureValue.activeLevel_spec hF heta hi hij hm' hc
    obtain ⟨u, w, hu, hup, hpw, hueq, hweq⟩ :=
      HighPremiumArea.exists_band_roots hF heta hi hij hm' hs.1.1 hs.1.2
    have hab := SmallCostPair.roots_mem_neighborhood hF heta hij hmid ha hap hpb
      hu hup hpw hueq hweq hca hcb
    refine ⟨u, w, hu, hab.1, hup, hpw, hab.2, hueq, hweq, hs.2, ?_⟩
    exact PairBandValue.objective_eq_of_roots hF heta hij hmid hu hup hpw hueq hweq hs.2

/-- At zero cost this is an exact supremum, without an attainment claim. -/
theorem value_zeroCost_eq_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) 0 eta =
      PairArea.curve F eta i j (PairArea.peak eta i j) := by
  apply le_antisymm
  · exact (PairFrictionlessValue.value_le_envelope hF le_rfl eta i j).trans_eq
      (PairFrictionlessValue.integral_envelope_eq_peak hF heta hij (by linarith))
  · apply le_of_tendsto (value_tendsto_peak hF heta hi hij)
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact PairFrictionlessValue.value_le_zeroCost hF hc.le eta i j

theorem value_zeroCost_eq_envelope {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) 0 eta =
      ∫ x, PairFrictionlessValue.envelope eta i j x ∂GammaMeasure.law F := by
  rw [value_zeroCost_eq_peak hF heta hi hij,
    PairFrictionlessValue.integral_envelope_eq_peak hF heta hij (by linarith)]

end Switching.GeneralSmallCostPair
end
