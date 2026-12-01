import ItoPort.FourThresholdShooting

/-!
# Endpoint-area bounds for a whole successor gain interval

The canonical outer roots identify the signed area with the actual
positive-part area. Monotonicity then transfers two fixed-height area
certificates to every gain in the shooting interval, avoiding a loss from
independently enclosing two moving endpoints.
-/

noncomputable section
namespace ItoPort.FourThresholdAreaBounds
open Switching CompatibleAreas Set
open FourThresholdShooting

theorem area13_eq_area {F eta cost g : ℝ} (h : Ordered F eta cost g) :
    area13 F eta g (a F eta cost g) (b F eta cost g) = PairArea.area F eta 1 3 g := by
  exact (PairArea.area_eq_bandArea_of_roots h.parameter h.premium
    (by norm_num : (1 : ℝ) < 3) (by norm_num : (0 : ℝ) < (1 + 3) / 2)
    h.a_pos (CompatibleBiasStrip.outer_peaks h).1 (CompatibleBiasStrip.outer_peaks h).2
    h.a_root h.b_root).symm

theorem area13_between_endpoint_areas {F eta cost g gLo gHi : ℝ}
    (h : Ordered F eta cost g) (hg : g ∈ Icc gLo gHi)
    (hbase : max (PairCost.meanReward eta 1) (PairCost.meanReward eta 3) < gLo)
    (hpeak : gHi ≤ PairArea.curve F eta 1 3 (PairArea.peak eta 1 3)) :
    PairArea.area F eta 1 3 gHi ≤ area13 F eta g (a F eta cost g) (b F eta cost g) ∧
      area13 F eta g (a F eta cost g) (b F eta cost g) ≤ PairArea.area F eta 1 3 gLo := by
  rw [area13_eq_area h]
  have hm := (CertifiedPairBrackets.area_strictAntiOn h.parameter h.premium
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3)).antitoneOn
  have hLo : gLo ∈ Ioc (max (PairCost.meanReward eta 1) (PairCost.meanReward eta 3))
      (PairArea.curve F eta 1 3 (PairArea.peak eta 1 3)) :=
    ⟨hbase, (hg.1.trans hg.2).trans hpeak⟩
  have hHi : gHi ∈ Ioc (max (PairCost.meanReward eta 1) (PairCost.meanReward eta 3))
      (PairArea.curve F eta 1 3 (PairArea.peak eta 1 3)) :=
    ⟨hbase.trans_le (hg.1.trans hg.2), hpeak⟩
  have hG : g ∈ Ioc (max (PairCost.meanReward eta 1) (PairCost.meanReward eta 3))
      (PairArea.curve F eta 1 3 (PairArea.peak eta 1 3)) :=
    ⟨hbase.trans_le hg.1, hg.2.trans hpeak⟩
  exact ⟨hm hG hHi hg.2, hm hLo hG hg.1⟩

/-- Fixed rational endpoint-area certificates control the moving outer area
for every actual cost and gain inside their boxes. -/
theorem area13_bounds {F eta cost g gLo gHi cLo cHi : ℝ}
    (h : Ordered F eta cost g) (hg : g ∈ Icc gLo gHi) (hc : cost ∈ Icc cLo cHi)
    (hbase : max (PairCost.meanReward eta 1) (PairCost.meanReward eta 3) < gLo)
    (hpeak : gHi ≤ PairArea.curve F eta 1 3 (PairArea.peak eta 1 3))
    (hlower : cHi ≤ PairArea.area F eta 1 3 gHi)
    (hupper : PairArea.area F eta 1 3 gLo ≤ 2 * cLo) :
    cost ≤ area13 F eta g (a F eta cost g) (b F eta cost g) ∧
      area13 F eta g (a F eta cost g) (b F eta cost g) ≤ 2 * cost := by
  have hh := area13_between_endpoint_areas h hg hbase hpeak
  exact ⟨hc.2.trans (hlower.trans hh.1),
    hh.2.trans (hupper.trans (mul_le_mul_of_nonneg_left hc.1 (by norm_num : (0 : ℝ) ≤ 2)))⟩

end ItoPort.FourThresholdAreaBounds
