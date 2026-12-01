import ItoPort.FourThresholdShooting

/-!
# Finite root certificates for a successor gain rectangle

Each certificate contains only rationally checkable curve signs and endpoint
orders. The actual inverse roots, their equations, and the common six-root
order throughout the parameter rectangle are conclusions.
-/

noncomputable section
namespace ItoPort.FourThresholdRootBoxes
open Switching CompatibleAreas Set

/-- Four scalar curve signs enclose both inverse branches for every height
in `[levelLo,levelHi]`. -/
structure PairBox (F eta i j levelLo levelHi : ℝ) where
  lowerLo : ℝ
  lowerHi : ℝ
  upperLo : ℝ
  upperHi : ℝ
  lower_pos : 0 < lowerLo
  lower_order : lowerLo < lowerHi
  lower_peak : lowerHi < PairArea.peak eta i j
  upper_peak : PairArea.peak eta i j < upperLo
  upper_order : upperLo < upperHi
  lower_left : PairArea.curve F eta i j lowerLo < levelLo
  lower_right : levelHi < PairArea.curve F eta i j lowerHi
  upper_left : levelHi < PairArea.curve F eta i j upperLo
  upper_right : PairArea.curve F eta i j upperHi < levelLo

namespace PairBox
variable {F eta i j levelLo levelHi : ℝ}
  (P : PairBox F eta i j levelLo levelHi)

theorem lower_spec (hF : 1 < F) (heta : 0 < eta) (hij : i < j)
    (hm : 0 < (i + j) / 2) {level : ℝ} (hl : level ∈ Icc levelLo levelHi) :
    CertifiedNNTransition.lowerAtLevel F eta i j level ∈ Ioo P.lowerLo P.lowerHi ∧
      PairArea.curve F eta i j (CertifiedNNTransition.lowerAtLevel F eta i j level) = level := by
  have hleft := P.lower_left.trans_le hl.1
  have hright := hl.2.trans_lt P.lower_right
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc P.lower_order.le
    (PairArea.curve_continuous hF eta i j).continuousOn ⟨hleft.le, hright.le⟩
  have hLx : P.lowerLo < x := lt_of_le_of_ne hx.1 (by
    intro heq
    exact hleft.ne (by simpa only [← heq] using he))
  have hxH : x < P.lowerHi := lt_of_le_of_ne hx.2 (by
    intro heq
    exact hright.ne' (by simpa only [heq] using he))
  have hid := CertifiedNNTransition.lowerAtLevel_eq_of_root hF heta hij hm
    (P.lower_pos.trans hLx) (hxH.trans P.lower_peak) he
  rw [hid]
  exact ⟨⟨hLx, hxH⟩, he⟩

theorem upper_spec (hF : 1 < F) (heta : 0 < eta) (hij : i < j)
    (hm : 0 < (i + j) / 2) {level : ℝ} (hl : level ∈ Icc levelLo levelHi) :
    CertifiedNNTransition.upperAtLevel F eta i j level ∈ Ioo P.upperLo P.upperHi ∧
      PairArea.curve F eta i j (CertifiedNNTransition.upperAtLevel F eta i j level) = level := by
  have hleft := hl.2.trans_lt P.upper_left
  have hright := P.upper_right.trans_le hl.1
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' P.upper_order.le
    (PairArea.curve_continuous hF eta i j).continuousOn ⟨hright.le, hleft.le⟩
  have hLx : P.upperLo < x := lt_of_le_of_ne hx.1 (by
    intro heq
    exact hleft.ne' (by simpa only [← heq] using he))
  have hxH : x < P.upperHi := lt_of_le_of_ne hx.2 (by
    intro heq
    exact hright.ne (by simpa only [heq] using he))
  have hid := CertifiedNNTransition.upperAtLevel_eq_of_root hF heta hij hm
    (P.upper_peak.trans hLx) he
  rw [hid]
  exact ⟨⟨hLx, hxH⟩, he⟩
end PairBox

/-- Three curve certificates and five endpoint comparisons cover the entire
gain/auxiliary rectangle, including the endpoints of every root box. -/
structure Rectangle (F eta gainLo gainHi auxLo auxHi : ℝ) where
  pair23 : PairBox F eta 2 3 (PairCost.meanReward eta 2 + auxLo)
    (PairCost.meanReward eta 2 + auxHi)
  pair13 : PairBox F eta 1 3 gainLo gainHi
  pair12 : PairBox F eta 1 2 (gainLo - auxHi) (gainHi - auxLo)
  gamma_a : pair23.lowerHi ≤ pair13.lowerLo
  a_u : pair13.lowerHi ≤ pair12.lowerLo
  u_zeta : pair12.lowerHi ≤ pair23.upperLo
  zeta_b : pair23.upperHi ≤ pair13.upperLo
  b_beta : pair13.upperHi ≤ pair12.upperLo

namespace Rectangle
variable {F eta gainLo gainHi auxLo auxHi : ℝ}
  (R : Rectangle F eta gainLo gainHi auxLo auxHi)

include R

theorem ordered (hF : 1 < F) (heta : 0 < eta) {g k : ℝ}
    (hg : g ∈ Icc gainLo gainHi) (hk : k ∈ Icc auxLo auxHi) :
    RootOrder F eta g k
      (CertifiedNNTransition.lowerAtLevel F eta 2 3 (PairCost.meanReward eta 2 + k))
      (CertifiedNNTransition.lowerAtLevel F eta 1 3 g)
      (CertifiedNNTransition.lowerAtLevel F eta 1 2 (g - k))
      (CertifiedNNTransition.upperAtLevel F eta 2 3 (PairCost.meanReward eta 2 + k))
      (CertifiedNNTransition.upperAtLevel F eta 1 3 g)
      (CertifiedNNTransition.upperAtLevel F eta 1 2 (g - k)) := by
  have h23 : PairCost.meanReward eta 2 + k ∈
      Icc (PairCost.meanReward eta 2 + auxLo) (PairCost.meanReward eta 2 + auxHi) :=
    ⟨add_le_add le_rfl hk.1, add_le_add le_rfl hk.2⟩
  have h12 : g - k ∈ Icc (gainLo - auxHi) (gainHi - auxLo) :=
    ⟨sub_le_sub hg.1 hk.2, sub_le_sub hg.2 hk.1⟩
  have hγ := R.pair23.lower_spec hF heta (by norm_num) (by norm_num) h23
  have hζ := R.pair23.upper_spec hF heta (by norm_num) (by norm_num) h23
  have ha := R.pair13.lower_spec hF heta (by norm_num) (by norm_num) hg
  have hb := R.pair13.upper_spec hF heta (by norm_num) (by norm_num) hg
  have hu := R.pair12.lower_spec hF heta (by norm_num) (by norm_num) h12
  have hβ := R.pair12.upper_spec hF heta (by norm_num) (by norm_num) h12
  refine ⟨hF, heta, R.pair23.lower_pos.trans hγ.1.1,
    hγ.1.2.trans_le (R.gamma_a.trans ha.1.1.le),
    ha.1.2.trans_le (R.a_u.trans hu.1.1.le),
    hu.1.2.trans_le (R.u_zeta.trans hζ.1.1.le),
    hζ.1.2.trans_le (R.zeta_b.trans hb.1.1.le),
    hb.1.2.trans_le (R.b_beta.trans hβ.1.1.le),
    hγ.1.2.trans R.pair23.lower_peak, R.pair12.upper_peak.trans hβ.1.1,
    ha.2, hb.2, hu.2, hβ.2, ?_, ?_⟩
  · change PairArea.curve F eta 2 3 _ - PairCost.meanReward eta 2 = k
    rw [hγ.2]
    ring
  · change PairArea.curve F eta 2 3 _ - PairCost.meanReward eta 2 = k
    rw [hζ.2]
    ring

/-- Substitute the actual adjacent auxiliary value into the finite rectangle.
No stochastic or shooting conclusion is supplied as an input. -/
theorem ordered_at_cost (hF : 1 < F) (heta : 0 < eta) {cost g : ℝ}
    (hg : g ∈ Icc gainLo gainHi)
    (hk : CertifiedNNTransition.auxiliary F eta cost ∈ Icc auxLo auxHi) :
    FourThresholdShooting.Ordered F eta cost g := by
  have h := R.ordered hF heta hg hk
  have he : PairCost.meanReward eta 2 + CertifiedNNTransition.auxiliary F eta cost =
      CertifiedNNTransition.pairValue F eta 2 3 cost := by
    unfold CertifiedNNTransition.auxiliary
    ring
  rw [he] at h
  exact h

/-- The state-box bounds used by interval arithmetic hold for the same
actual canonical roots as the ordered shooting function. -/
theorem actual_boxes (hF : 1 < F) (heta : 0 < eta) {cost g : ℝ}
    (hg : g ∈ Icc gainLo gainHi)
    (hk : CertifiedNNTransition.auxiliary F eta cost ∈ Icc auxLo auxHi) :
    CertifiedNNTransition.gamma F eta cost ∈ Icc R.pair23.lowerLo R.pair23.lowerHi ∧
    FourThresholdShooting.a F eta cost g ∈ Icc R.pair13.lowerLo R.pair13.lowerHi ∧
    FourThresholdShooting.u F eta cost g ∈ Icc R.pair12.lowerLo R.pair12.lowerHi ∧
    CertifiedNNTransition.zeta F eta cost ∈ Icc R.pair23.upperLo R.pair23.upperHi ∧
    FourThresholdShooting.b F eta cost g ∈ Icc R.pair13.upperLo R.pair13.upperHi ∧
    FourThresholdShooting.beta F eta cost g ∈ Icc R.pair12.upperLo R.pair12.upperHi := by
  have h23 : PairCost.meanReward eta 2 + CertifiedNNTransition.auxiliary F eta cost ∈
      Icc (PairCost.meanReward eta 2 + auxLo) (PairCost.meanReward eta 2 + auxHi) :=
    ⟨add_le_add le_rfl hk.1, add_le_add le_rfl hk.2⟩
  have he : PairCost.meanReward eta 2 + CertifiedNNTransition.auxiliary F eta cost =
      CertifiedNNTransition.pairValue F eta 2 3 cost := by
    unfold CertifiedNNTransition.auxiliary
    ring
  rw [he] at h23
  have h12 : g - CertifiedNNTransition.auxiliary F eta cost ∈
      Icc (gainLo - auxHi) (gainHi - auxLo) :=
    ⟨sub_le_sub hg.1 hk.2, sub_le_sub hg.2 hk.1⟩
  have hγ := (R.pair23.lower_spec hF heta (by norm_num) (by norm_num) h23).1
  have hζ := (R.pair23.upper_spec hF heta (by norm_num) (by norm_num) h23).1
  have ha := (R.pair13.lower_spec hF heta (by norm_num) (by norm_num) hg).1
  have hb := (R.pair13.upper_spec hF heta (by norm_num) (by norm_num) hg).1
  have hu := (R.pair12.lower_spec hF heta (by norm_num) (by norm_num) h12).1
  have hβ := (R.pair12.upper_spec hF heta (by norm_num) (by norm_num) h12).1
  exact ⟨⟨hγ.1.le, hγ.2.le⟩, ⟨ha.1.le, ha.2.le⟩, ⟨hu.1.le, hu.2.le⟩,
    ⟨hζ.1.le, hζ.2.le⟩, ⟨hb.1.le, hb.2.le⟩, ⟨hβ.1.le, hβ.2.le⟩⟩
end Rectangle
end ItoPort.FourThresholdRootBoxes
