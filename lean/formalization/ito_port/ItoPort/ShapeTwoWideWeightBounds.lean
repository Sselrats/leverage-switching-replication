import ItoPort.ShapeTwoWideMarginBounds

/-! Finite partial-area and actual wide-weight enclosures. -/

noncomputable section
namespace ItoPort.ShapeTwoWideWeightBounds
open Switching Set ShapeTwoIntervalKernel ShapeTwoResidualBounds ShapeTwoWideMarginBounds

def partialAreaLower (N M : ℕ) (eta i j : ℝ) (G U X : ℝ × ℝ) : ℝ :=
  (PairCost.meanReward eta i - G.2) * durationUpper N M U.1 X.2 +
    ((j - i) * (eta - (i + j) / 2)) * thetaIntegralUpper N U.1 X.2 +
    ((j - i) * ((i + j) / 2)) * (X.1 - U.2)

def partialAreaUpper (N M : ℕ) (eta i j : ℝ) (G U X : ℝ × ℝ) : ℝ :=
  (PairCost.meanReward eta i - G.1) * durationLower N M U.2 X.1 +
    ((j - i) * (eta - (i + j) / 2)) * thetaIntegralLower N U.2 X.1 +
    ((j - i) * ((i + j) / 2)) * (X.2 - U.1)

/-- The actual partial area has a finite enclosure on independent root,
state, and gain boxes, with every coefficient sign accounted for. -/
theorem partial_area_bounds (N M : ℕ) {eta i j g u x : ℝ} {G U X : ℝ × ℝ}
    (hg : g ∈ Icc G.1 G.2) (hu : u ∈ Icc U.1 U.2) (hx : x ∈ Icc X.1 X.2)
    (hU : 0 < U.1) (hUX : U.2 ≤ X.1) (hij : i ≤ j) (hm : 0 ≤ (i+j)/2)
    (heta : eta ≤ (i+j)/2) (hi : PairCost.meanReward eta i ≤ G.1)
    (hratio : 2 * X.2 / ((N : ℝ) + 1) ≤ 1 / 2) :
    partialAreaLower N M eta i j G U X ≤ PairArea.bandArea 2 eta i j u x g ∧
      PairArea.bandArea 2 eta i j u x g ≤ partialAreaUpper N M eta i j G U X := by
  have hu0 := hU.trans_le hu.1
  have hux := hu.2.trans (hUX.trans hx.1)
  have hx0 := hu0.trans_le hux
  have hD := duration_box_bounds N M hU hu hx hUX hratio
  have hT := thetaIntegral_box_bounds N hU.le hu hx hUX hratio
  have hD0 := duration_nonneg (by norm_num : (1 : ℝ) < 2) hu0 hux
  have hDL : (PairCost.meanReward eta i - G.2) * durationUpper N M U.1 X.2 ≤
      (PairCost.meanReward eta i - g) * CycleNumerator.duration 2 u x :=
    (mul_le_mul_of_nonpos_left hD.2 (sub_nonpos.mpr (hi.trans (hg.1.trans hg.2)))).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hg.2 _) hD0)
  have hDU : (PairCost.meanReward eta i - g) * CycleNumerator.duration 2 u x ≤
      (PairCost.meanReward eta i - G.1) * durationLower N M U.2 X.1 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hg.1 _) hD0).trans
      (mul_le_mul_of_nonpos_left hD.1 (sub_nonpos.mpr hi))
  have hTc : (j-i)*(eta-(i+j)/2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hij) (sub_nonpos.mpr heta)
  have hTL := mul_le_mul_of_nonpos_left hT.2 hTc
  have hTU := mul_le_mul_of_nonpos_left hT.1 hTc
  have hC : 0 ≤ (j-i)*((i+j)/2) := mul_nonneg (sub_nonneg.mpr hij) hm
  have hCL := mul_le_mul_of_nonneg_left (sub_le_sub hx.1 hu.2) hC
  have hCU := mul_le_mul_of_nonneg_left (sub_le_sub hx.2 hu.1) hC
  rw [bandArea_eq eta i j g hu0 hx0]
  constructor <;> dsimp [partialAreaLower, partialAreaUpper] <;> linarith

def pairWeight (F eta cost i j g u w x : ℝ) : ℝ :=
  (ActivePairBias.difference F eta cost i j g u w x + cost) / (2 * cost)

theorem pair_weight_mem {F eta cost i j g u w x : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) :
    pairWeight F eta cost i j g u w x ∈ Icc 0 1 := by
  have hd := ActivePairBias.difference_mem_strip hb.parameter hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root hb.bandArea_eq x
  have hc : 0 < 2 * cost := by linarith [hb.cost_pos]
  constructor
  · exact div_nonneg (by linarith) hc.le
  · exact (div_le_one hc).mpr (by linarith)

theorem pair_weight_eq_area {F eta cost i j g u w x : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) (hx : x ∈ Icc u w) :
    pairWeight F eta cost i j g u w x = 1 - PairArea.bandArea F eta i j u x g / (2 * cost) := by
  rw [pairWeight, difference_eq_partial_area hb hx]
  field_simp [hb.cost_pos.ne']
  ring

def weightBox (N M : ℕ) (eta i j cL cH : ℝ) (G U X : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (1 - partialAreaUpper N M eta i j G U X / (2 * cL)),
    min 1 (1 - max 0 (partialAreaLower N M eta i j G U X) / (2 * cH)))

/-- The weight used by the actual wide bias lies in a computable interval;
the exact active-pair strip justifies clipping that interval to [0,1]. -/
theorem pair_weight_box (N M : ℕ) {eta cost i j g u w x cL cH : ℝ} {G U X : ℝ × ℝ}
    (hb : ActivePairHuber.Band 2 eta cost i j g u w) (hband : x ∈ Icc u w)
    (hg : g ∈ Icc G.1 G.2) (hu : u ∈ Icc U.1 U.2) (hx : x ∈ Icc X.1 X.2)
    (hU : 0 < U.1) (hUX : U.2 ≤ X.1) (heta : eta ≤ (i+j)/2)
    (hi : PairCost.meanReward eta i ≤ G.1)
    (hratio : 2 * X.2 / ((N : ℝ) + 1) ≤ 1 / 2) (hcL : 0 < cL) (hc : cost ∈ Icc cL cH) :
    pairWeight 2 eta cost i j g u w x ∈
      Icc (weightBox N M eta i j cL cH G U X).1 (weightBox N M eta i j cL cH G U X).2 := by
  have hA := partial_area_bounds N M hg hu hx hU hUX hb.labels.le hb.midpoint.le heta hi hratio
  have hw := pair_weight_mem (x := x) hb
  have he := pair_weight_eq_area hb hband
  have hA0 : 0 ≤ PairArea.bandArea 2 eta i j u x g := by
    rw [he] at hw
    have hh : 0 ≤ PairArea.bandArea 2 eta i j u x g / (2 * cost) := by linarith [hw.2]
    have hd : (2 * cost) ≠ 0 := by linarith [hb.cost_pos]
    have hm := mul_nonneg hh (by linarith [hb.cost_pos] : 0 ≤ 2 * cost)
    simpa only [div_mul_cancel₀ _ hd] using hm
  have hlow : max 0 (partialAreaLower N M eta i j G U X) ≤ PairArea.bandArea 2 eta i j u x g :=
    max_le hA0 hA.1
  have hldiv : max 0 (partialAreaLower N M eta i j G U X) / (2 * cH) ≤
      PairArea.bandArea 2 eta i j u x g / (2 * cost) :=
    (div_le_div_of_nonneg_right hlow (by linarith [hb.cost_pos, hc.2])).trans
      (div_le_div_of_nonneg_left hA0 (by linarith [hb.cost_pos]) (by linarith [hc.2]))
  have hudiv : PairArea.bandArea 2 eta i j u x g / (2 * cost) ≤
      partialAreaUpper N M eta i j G U X / (2 * cL) :=
    (div_le_div_of_nonneg_right hA.2 (by linarith [hb.cost_pos])).trans
      (div_le_div_of_nonneg_left (hA0.trans hA.2) (by positivity) (by linarith [hc.1]))
  constructor
  · exact max_le hw.1 (by rw [he]; linarith)
  · exact le_min hw.2 (by rw [he]; linarith)

end ItoPort.ShapeTwoWideWeightBounds
