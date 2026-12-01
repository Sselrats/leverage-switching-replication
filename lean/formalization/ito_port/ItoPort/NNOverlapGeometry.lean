import ItoPort.CertifiedNNTransition

/-!
# Actual outer-root geometry from overlapping optimal neighboring bands

Strict neighboring overlap, together with the two outer ordering checks,
forces the actual outer roots into the required six-threshold order. In
particular numerical boxes need not separate `u` and `zeta` near contact;
their actual order can be supplied by the certified band-touch theorem.
-/

noncomputable section
namespace ItoPort.NNOverlapGeometry

open Switching CompatibleAreas CertifiedNNTransition Set

theorem ordered_of_overlap {F eta cost : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (heta2 : eta < 2) (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hgu : gamma F eta cost < u F eta cost)
    (huz : u F eta cost < zeta F eta cost)
    (hzb : zeta F eta cost < beta F eta cost) : Ordered F eta cost := by
  have hs12 := PairPremiumRegularity.roots_spec hF hc (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 2) h12
  have hs23 := PairPremiumRegularity.roots_spec hF hc (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 3) h23
  change 0 < u F eta cost ∧ u F eta cost < PairArea.peak eta 1 2 ∧
    PairArea.peak eta 1 2 < beta F eta cost ∧
    PairArea.curve F eta 1 2 (u F eta cost) = pairValue F eta 1 2 cost ∧
    PairArea.curve F eta 1 2 (beta F eta cost) = pairValue F eta 1 2 cost ∧ _ at hs12
  change 0 < gamma F eta cost ∧ gamma F eta cost < PairArea.peak eta 2 3 ∧
    PairArea.peak eta 2 3 < zeta F eta cost ∧
    PairArea.curve F eta 2 3 (gamma F eta cost) = pairValue F eta 2 3 cost ∧
    PairArea.curve F eta 2 3 (zeta F eta cost) = pairValue F eta 2 3 cost ∧ _ at hs23
  have hposu := hs12.1
  have hposg := hs23.1
  have hposz : 0 < zeta F eta cost := hposu.trans huz
  have hposb : 0 < beta F eta cost := hposz.trans hzb
  have hS12 := PairArea.superlevel_eq_of_roots hF heta
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (1 + 2) / 2)
    hposu hs12.2.1 hs12.2.2.1 hs12.2.2.2.1 hs12.2.2.2.2.1
  have hS23 := PairArea.superlevel_eq_of_roots hF heta
    (by norm_num : (2 : ℝ) < 3) (by norm_num : (0 : ℝ) < (2 + 3) / 2)
    hposg hs23.2.1 hs23.2.2.1 hs23.2.2.2.1 hs23.2.2.2.2.1
  have h23u : pairValue F eta 2 3 cost < PairArea.curve F eta 2 3 (u F eta cost) := by
    have hh : u F eta cost ∈ {x | 0 < x ∧ pairValue F eta 2 3 cost <
        PairArea.curve F eta 2 3 x} := by rw [hS23]; exact ⟨hgu, huz⟩
    exact hh.2
  have h12z : pairValue F eta 1 2 cost < PairArea.curve F eta 1 2 (zeta F eta cost) := by
    have hh : zeta F eta cost ∈ {x | 0 < x ∧ pairValue F eta 1 2 cost <
        PairArea.curve F eta 1 2 x} := by rw [hS12]; exact ⟨huz, hzb⟩
    exact hh.2
  have h13u : gain F eta cost < PairArea.curve F eta 1 3 (u F eta cost) := by
    rw [curve_decomposition, hs12.2.2.2.1]
    unfold gain auxiliary middleIncrement
    linarith
  have h13z : gain F eta cost < PairArea.curve F eta 1 3 (zeta F eta cost) := by
    rw [curve_decomposition]
    unfold middleIncrement
    rw [hs23.2.2.2.2.1]
    unfold gain auxiliary
    linarith
  have h13peak : gain F eta cost < PairArea.curve F eta 1 3 (PairArea.peak eta 1 3) :=
    h13u.trans_le (PairArea.curve_le_peak hF heta (by norm_num) (by norm_num) hposu.le)
  have hg13 : PairCost.meanReward eta 1 < gain F eta cost := by
    have hv12 := (le_max_left _ _).trans_lt h12.2
    have hv23 := (le_max_left _ _).trans_lt h23.2
    change PairCost.meanReward eta 1 < pairValue F eta 1 2 cost at hv12
    change PairCost.meanReward eta 2 < pairValue F eta 2 3 cost at hv23
    unfold gain auxiliary
    linarith
  obtain ⟨l, r, hl, hlp, hpr, _, hlr, hrr⟩ := PairArea.exists_band_roots hF heta
    (by norm_num : (1 : ℝ) < 3) (by norm_num; exact heta2) hg13 h13peak
  have hlEq := lowerAtLevel_eq_of_root hF heta (by norm_num : (1 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < (1 + 3) / 2) hl hlp hlr
  have hrEq := upperAtLevel_eq_of_root hF heta (by norm_num : (1 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < (1 + 3) / 2) hpr hrr
  have hS13 := PairArea.superlevel_eq_of_roots hF heta (by norm_num : (1 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < (1 + 3) / 2) hl hlp hpr hlr hrr
  have huI : u F eta cost ∈ Ioo l r := by rw [← hS13]; exact ⟨hposu, h13u⟩
  have hzI : zeta F eta cost ∈ Ioo l r := by rw [← hS13]; exact ⟨hposz, h13z⟩
  have h12g : PairArea.curve F eta 1 2 (gamma F eta cost) < pairValue F eta 1 2 cost := by
    rw [← hs12.2.2.2.1]
    exact PairArea.curve_strictMonoOn hF heta (by norm_num) (by norm_num)
      ⟨hposg.le, (hgu.trans hs12.2.1).le⟩ ⟨hposu.le, hs12.2.1.le⟩ hgu
  have h23b : PairArea.curve F eta 2 3 (beta F eta cost) < pairValue F eta 2 3 cost := by
    rw [← hs23.2.2.2.2.1]
    exact PairArea.curve_strictAntiOn hF heta (by norm_num) (by norm_num)
      hs23.2.2.1.le (hs23.2.2.1.trans hzb).le hzb
  have h13g : PairArea.curve F eta 1 3 (gamma F eta cost) < gain F eta cost := by
    rw [curve_decomposition]
    unfold middleIncrement
    rw [hs23.2.2.2.1]
    unfold gain auxiliary
    linarith
  have h13b : PairArea.curve F eta 1 3 (beta F eta cost) < gain F eta cost := by
    rw [curve_decomposition, hs12.2.2.2.2.1]
    unfold middleIncrement gain auxiliary
    linarith
  have hgl : gamma F eta cost < l := by
    by_contra hn
    have hh := ActivePairBias.curve_ge_on_band hF heta (by norm_num : (1 : ℝ) < 3)
      (by norm_num) hl hlp hpr hlr hrr (le_of_not_gt hn) (hgu.trans huI.2).le
    exact (not_lt_of_ge hh) h13g
  have hrb : r < beta F eta cost := by
    by_contra hn
    have hh := ActivePairBias.curve_ge_on_band hF heta (by norm_num : (1 : ℝ) < 3)
      (by norm_num) hl hlp hpr hlr hrr (hzI.1.trans hzb).le (le_of_not_gt hn)
    exact (not_lt_of_ge hh) h13b
  have haEq : a F eta cost = l := hlEq
  have hbEq : b F eta cost = r := hrEq
  unfold Ordered
  rw [haEq, hbEq]
  refine ⟨hF, heta, hposg, hgl, huI.1, huz, hzI.2, hrb, hs23.2.1,
    hs12.2.2.1, hlr, hrr, ?_, ?_, ?_, ?_⟩
  · simpa only [gain, add_sub_cancel_right] using hs12.2.2.2.1
  · simpa only [gain, add_sub_cancel_right] using hs12.2.2.2.2.1
  · exact congrArg (fun y => y - PairCost.meanReward eta 2) hs23.2.2.2.1
  · exact congrArg (fun y => y - PairCost.meanReward eta 2) hs23.2.2.2.2.1

/-- Crossings rather than separated numerical boxes suffice for the two
remaining neighboring-root orders. -/
theorem ordered_of_overlap_crossings {F eta cost : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (heta2 : eta < 2) (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (huz : u F eta cost < zeta F eta cost)
    (hpu : PairArea.peak eta 2 3 ≤ u F eta cost)
    (hzp : zeta F eta cost ≤ PairArea.peak eta 1 2) : Ordered F eta cost := by
  have hs12 := PairPremiumRegularity.roots_spec hF hc (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 2) h12
  have hs23 := PairPremiumRegularity.roots_spec hF hc (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 3) h23
  exact ordered_of_overlap hF heta heta2 hc h12 h23 (hs23.2.1.trans_le hpu) huz
    (hzp.trans_lt hs12.2.2.1)

end ItoPort.NNOverlapGeometry
