import Switching.HighPremiumArea
import Switching.ActivePairMeasureValue
import Switching.PairMeasureThreshold

/-!
# The exact active measure value at and above the midpoint premium

Every positive finite cost has an actual active area solution and an
attaining Green band in the original compact-balanced measure class.
The positive-cost derivative is derived from that area equation.
-/

noncomputable section
namespace Switching.HighPremiumMeasureValue
open Set Filter
open scoped Topology ENNReal

def activeLevel (F eta i j cost : ℝ) : ℝ :=
  Function.invFunOn (PairArea.area F eta i j)
    (Ioo (PairCost.meanReward eta j) (PairArea.curve F eta i j (PairArea.peak eta i j))) (2 * cost)

theorem activeLevel_spec {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) (hcost : 0 < cost) :
    activeLevel F eta i j cost ∈
      Ioo (PairCost.meanReward eta j) (PairArea.curve F eta i j (PairArea.peak eta i j)) ∧
      PairArea.area F eta i j (activeLevel F eta i j cost) = 2 * cost := by
  obtain ⟨g, hg, _⟩ := HighPremiumArea.exists_unique_area_level hF heta hi hij hm hcost
  exact ⟨Function.invFunOn_mem ⟨g, hg.1, hg.2⟩, Function.invFunOn_eq ⟨g, hg.1, hg.2⟩⟩

theorem gain_isGreatest {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) (hcost : 0 < cost) :
    IsGreatest (Set.range fun p : BalancedPremium.Policy F 1 =>
      BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) cost p eta)
      (activeLevel F eta i j cost) := by
  have hs := activeLevel_spec hF heta hi hij hm hcost
  obtain ⟨u, w, hu, hup, hpw, hueq, hweq⟩ :=
    HighPremiumArea.exists_band_roots hF heta hi hij hm hs.1.1 hs.1.2
  exact ActivePairMeasureValue.gain_isGreatest_of_roots hF heta hij (by linarith)
    hu hup hpw hueq hweq hs.2

theorem value_eq_activeLevel {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) (hcost : 0 < cost) :
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta =
      activeLevel F eta i j cost :=
  (gain_isGreatest hF heta hi hij hm hcost).csSup_eq

theorem bestHolding_lt_value {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) (hcost : 0 < cost) :
    max (PairCost.meanReward eta i) (PairCost.meanReward eta j) <
      BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta := by
  rw [HighPremiumArea.max_meanReward_eq_right hij hm, value_eq_activeLevel hF heta hi hij hm hcost]
  exact (activeLevel_spec hF heta hi hij hm hcost).1.1

theorem activeLevel_strictAntiOn {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) : StrictAntiOn (activeLevel F eta i j) (Ioi 0) := by
  intro a ha b hb hab
  have hsa := activeLevel_spec hF heta hi hij hm ha
  have hsb := activeLevel_spec hF heta hi hij hm hb
  by_contra h
  have hle := (HighPremiumArea.area_strictAntiOn hF heta hi hij hm).antitoneOn
    ⟨hsa.1.1, hsa.1.2.le⟩ ⟨hsb.1.1, hsb.1.2.le⟩ (le_of_not_gt h)
  rw [hsa.2, hsb.2] at hle
  linarith

theorem activeLevel_continuousAt {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) (hcost : 0 < cost) :
    ContinuousAt (activeLevel F eta i j) cost := by
  have hs := activeLevel_spec hF heta hi hij hm hcost
  have hA := HighPremiumArea.area_strictAntiOn hF heta hi hij hm
  have hactive : ∀ᶠ c in 𝓝 cost, 0 < c := eventually_gt_nhds hcost
  have hlin : ContinuousAt (fun c : ℝ => 2 * c) cost := continuousAt_const.mul continuousAt_id
  apply tendsto_order.2
  constructor
  · intro z hz
    by_cases hzB : z ≤ PairCost.meanReward eta j
    · filter_upwards [hactive] with c hc
      exact hzB.trans_lt (activeLevel_spec hF heta hi hij hm hc).1.1
    · have hBz := lt_of_not_ge hzB
      have hzmem : z ∈ Ioc (PairCost.meanReward eta j)
          (PairArea.curve F eta i j (PairArea.peak eta i j)) := ⟨hBz, (hz.trans hs.1.2).le⟩
      have hAz : 2 * cost < PairArea.area F eta i j z := by
        rw [← hs.2]
        exact hA hzmem ⟨hs.1.1, hs.1.2.le⟩ hz
      filter_upwards [hactive, hlin.tendsto.eventually (eventually_lt_nhds hAz)] with c hc hcz
      have hsc := activeLevel_spec hF heta hi hij hm hc
      by_contra h
      have hle := hA.antitoneOn ⟨hsc.1.1, hsc.1.2.le⟩ hzmem (le_of_not_gt h)
      rw [hsc.2] at hle
      exact not_lt_of_ge hle hcz
  · intro z hz
    by_cases hpz : PairArea.curve F eta i j (PairArea.peak eta i j) ≤ z
    · filter_upwards [hactive] with c hc
      exact (activeLevel_spec hF heta hi hij hm hc).1.2.trans_le hpz
    · have hzp := lt_of_not_ge hpz
      have hzmem : z ∈ Ioc (PairCost.meanReward eta j)
          (PairArea.curve F eta i j (PairArea.peak eta i j)) := ⟨hs.1.1.trans hz, hzp.le⟩
      have hAz : PairArea.area F eta i j z < 2 * cost := by
        rw [← hs.2]
        exact hA ⟨hs.1.1, hs.1.2.le⟩ hzmem hz
      filter_upwards [hactive, hlin.tendsto.eventually (eventually_gt_nhds hAz)] with c hc hcz
      have hsc := activeLevel_spec hF heta hi hij hm hc
      by_contra h
      have hle := hA.antitoneOn hzmem ⟨hsc.1.1, hsc.1.2.le⟩ (le_of_not_gt h)
      rw [hsc.2] at hle
      exact not_lt_of_ge hle hcz

theorem activeLevel_hasDerivAt_of_roots {F eta i j cost u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) (hcost : 0 < cost)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = activeLevel F eta i j cost)
    (hweq : PairArea.curve F eta i j w = activeLevel F eta i j cost) :
    HasDerivAt (activeLevel F eta i j) (-2 / CycleNumerator.duration F u w) cost := by
  have hc := activeLevel_continuousAt hF heta hi hij hm hcost
  have hs := activeLevel_spec hF heta hi hij hm hcost
  have hd := HighPremiumArea.area_hasDerivAt_of_roots hF heta hi hij hm hs.1.1 hu hup hpw hueq hweq
  have hcomp : (PairArea.area F eta i j ∘ activeLevel F eta i j) =ᶠ[𝓝 cost]
      (fun c : ℝ => 2 * c) := by
    filter_upwards [eventually_gt_nhds hcost] with c hc
    exact (activeLevel_spec hF heta hi hij hm hc).2
  have hJ := CycleNumerator.duration_pos hF hu (hup.trans hpw)
  have hresult := HasDerivAt.of_comp_left hc hd ((hasDerivAt_id cost).const_mul 2)
    (neg_ne_zero.mpr hJ.ne') hcomp
  simpa only [mul_one, div_neg, neg_div] using hresult

theorem exists_value_cost_derivative {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) (hcost : 0 < cost) :
    ∃ u w, 0 < u ∧ u < PairArea.peak eta i j ∧ PairArea.peak eta i j < w ∧
      HasDerivAt (fun c => BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta)
        (-2 / CycleNumerator.duration F u w) cost := by
  have hs := activeLevel_spec hF heta hi hij hm hcost
  obtain ⟨u, w, hu, hup, hpw, hueq, hweq⟩ :=
    HighPremiumArea.exists_band_roots hF heta hi hij hm hs.1.1 hs.1.2
  have hd := activeLevel_hasDerivAt_of_roots hF heta hi hij hm hcost hu hup hpw hueq hweq
  refine ⟨u, w, hu, hup, hpw, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_gt_nhds hcost] with c hc
  exact value_eq_activeLevel hF heta hi hij hm hc

/-- One inactivity criterion covers both finite and infinite critical
areas, for every positive finite cost and every nonnegative pair. -/
theorem value_eq_bestHolding_iff_extendedCost_le {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hcost : 0 < cost) :
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta =
      max (PairCost.meanReward eta i) (PairCost.meanReward eta j) ↔
        HighPremiumPair.extendedGammaCost F eta i j ≤ ENNReal.ofReal cost := by
  by_cases hm : eta < (i + j) / 2
  · have hlevels : (fun l : Fin 2 => PairMeasureThreshold.pairLevel i j l) =
        PairBandValue.levels i j := by
      funext l
      fin_cases l <;> rfl
    have ht := PairMeasureThreshold.value_eq_bestHolding_iff hF heta hij hm hcost.le
    rw [HighPremiumPair.extendedGammaCost_eq_ofReal hF heta hij hm,
      ENNReal.ofReal_le_ofReal_iff hcost.le]
    simpa only [PairMeasureThreshold.value, PairMeasureThreshold.bestHolding, hlevels] using ht
  · have hm' := le_of_not_gt hm
    have hstrict := bestHolding_lt_value hF heta hi hij hm' hcost
    rw [HighPremiumPair.extendedGammaCost_eq_top hF hij hm' (by linarith)]
    exact iff_of_false hstrict.ne' (not_le.mpr ENNReal.ofReal_lt_top)

end Switching.HighPremiumMeasureValue
end
