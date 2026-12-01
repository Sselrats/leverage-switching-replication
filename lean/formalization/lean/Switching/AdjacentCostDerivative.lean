import Switching.SmallCostAdjacentCriteria

/-!
# Cost sensitivity of the actual adjacent construction

At actual active pair roots, the derivative of the full pair measure value
is minus the mass of its two switching atoms, for every positive premium.
The finite sum gives the derivative of the attained adjacent lower bound.
Identification with the full menu value requires the separate all-jump upper
bound; no stochastic switching frequency is claimed here.
-/

noncomputable section
namespace Switching.AdjacentCostDerivative
open Set Filter MeasureTheory
open scoped Topology BigOperators
open SmallCostAdjacentLower

theorem pair_value_hasDerivAt {F eta cost i j g u w : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) (hi : 0 ≤ i) :
    HasDerivAt (fun c => BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) c eta)
      (-2 / CycleNumerator.duration F u w) cost := by
  have hv := ActivePairMeasureValue.value_eq_of_roots hb.parameter hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root hb.area_eq
  by_cases hm : eta < (i + j) / 2
  · have hBg : PairCost.meanReward eta i < g := by
      have h := PairArea.curve_strictMonoOn hb.parameter hb.premium hb.labels hb.midpoint
        ⟨le_rfl, (PairArea.peak_pos hb.premium hb.midpoint).le⟩
        ⟨hb.lower_pos.le, hb.lower_lt_peak.le⟩ hb.lower_pos
      rwa [PairArea.curve_zero, hb.lower_root] at h
    have hgp : g < PairArea.curve F eta i j (PairArea.peak eta i j) := by
      have h := PairArea.curve_strictMonoOn hb.parameter hb.premium hb.labels hb.midpoint
        ⟨hb.lower_pos.le, hb.lower_lt_peak.le⟩
        ⟨(PairArea.peak_pos hb.premium hb.midpoint).le, le_rfl⟩ hb.lower_lt_peak
      rwa [hb.lower_root] at h
    have hbelow : cost < PairCost.gammaCost F eta i j := by
      have h := PairArea.area_strictAntiOn hb.parameter hb.premium hb.labels hm
        ⟨le_rfl, (hBg.trans hgp).le⟩ ⟨hBg.le, hgp.le⟩ hBg
      rw [hb.area_eq, PairArea.area_at_anchor F hb.labels hm] at h
      linarith
    have hg : g = PairAreaDerivative.activeLevel F eta i j cost :=
      hv.symm.trans (ActivePairMeasureValue.value_eq_activeLevel hb.parameter hb.premium
        hb.labels hm hb.cost_pos hbelow)
    have hd := PairAreaDerivative.activeLevel_hasDerivAt_of_roots hb.parameter hb.premium
      hb.labels hm hb.cost_pos hbelow hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper
      (hb.lower_root.trans hg) (hb.upper_root.trans hg)
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hb.cost_pos, eventually_lt_nhds hbelow] with c hc hsmall
    exact ActivePairMeasureValue.value_eq_activeLevel hb.parameter hb.premium hb.labels hm hc hsmall
  · have hm' := le_of_not_gt hm
    have hg : g = HighPremiumMeasureValue.activeLevel F eta i j cost :=
      hv.symm.trans (HighPremiumMeasureValue.value_eq_activeLevel hb.parameter hb.premium
        hi hb.labels hm' hb.cost_pos)
    have hd := HighPremiumMeasureValue.activeLevel_hasDerivAt_of_roots hb.parameter hb.premium
      hi hb.labels hm' hb.cost_pos hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper
      (hb.lower_root.trans hg) (hb.upper_root.trans hg)
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hb.cost_pos] with c hc
    exact HighPremiumMeasureValue.value_eq_activeLevel hb.parameter hb.premium hi hb.labels hm' hc

variable {N : ℕ}

theorem incrementSum_hasDerivAt {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w : Fin N → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hcost : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : OptimalBands F eta level cost u w) :
    HasDerivAt (incrementSum F eta level)
      (-(∑ r, 2 / CycleNumerator.duration F (u r) (w r))) cost := by
  have hp : ∀ r : Fin N, HasDerivAt (fun c => pairValue F eta level c r)
      (-2 / CycleNumerator.duration F (u r) (w r)) cost := by
    intro r
    exact pair_value_hasDerivAt
      ⟨hF, heta, hcost, adjacent_level_lt hlevel r, midpoint_pos hnonneg hlevel r,
        hb.positive r, hb.lower_lt_peak r, hb.peak_lt_upper r,
        hb.lower_root r, hb.upper_root r, hb.area_eq r⟩ (hnonneg r.castSucc)
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun r _ =>
    (hp r).sub_const (PairCost.meanReward eta (level r.castSucc)))).const_add
      (PairCost.meanReward eta (level 0))
  change HasDerivAt (fun c => PairCost.meanReward eta (level 0) +
    ∑ r, (pairValue F eta level c r - PairCost.meanReward eta (level r.castSucc))) _ cost
  simpa only [neg_div, Finset.sum_neg_distrib] using hd

/-- The right side is the actual total mass of the constructed atomic
switching measures, including zero for the one-label case. -/
theorem neg_deriv_incrementSum_eq_switching_mass {F eta cost : ℝ}
    {level : Fin (N + 1) → ℝ} {u w : Fin N → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hcost : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : OptimalBands F eta level cost u w) :
    -deriv (incrementSum F eta level) cost =
      ∑ e, (AdjacentOccupation.switching F u w e).real univ := by
  rw [(incrementSum_hasDerivAt hF heta hcost hnonneg hlevel hb).deriv, neg_neg]
  exact (AdjacentOccupation.total_switching_mass hF u w hb.positive hb.ordered).symm

end Switching.AdjacentCostDerivative
end
