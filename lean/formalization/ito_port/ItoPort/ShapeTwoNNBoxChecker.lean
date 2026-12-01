import ItoPort.ShapeTwoPairBoxChecker
import ItoPort.ShapeTwoReverseBoxBounds
import ItoPort.NNOverlapAreaIdentity
import ItoPort.NNOverlapGeometry

/-!
# Finite arithmetic certificates for the overlapping adjacent branch

A row certifies actual pair gains and four canonical state boxes over its
entire cost interval. The only nonnumerical side conditions of soundness
are overlap and the two reward-crossing orders. Actual root geometry and
nonnegativity of both strip quantities are derived, not supplied.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.ShapeTwoNNBoxChecker
open Switching Set CertifiedNNTransition ShapeTwoCurveBounds
open ShapeTwoPairBoxChecker ShapeTwoResidualBounds ShapeTwoReverseBoxBounds

structure Row where
  costLo : ℝ
  costHi : ℝ
  pair12 : Data
  pair23 : Data
  aBox : ℝ × ℝ
  bBox : ℝ × ℝ

namespace Row
def gainLo (d : Row) : ℝ := d.pair12.gainLo + d.pair23.gainLo - 1
def gainHi (d : Row) : ℝ := d.pair12.gainHi + d.pair23.gainHi - 1

structure Valid (d : Row) (N M : ℕ) : Prop where
  pair12 : d.pair12.Valid N M 1 2 d.costLo d.costHi
  pair23 : d.pair23.Valid N M 2 3 d.costLo d.costHi
  geometry : 0 < d.aBox.1 ∧ d.aBox.1 < d.aBox.2 ∧ d.aBox.2 < 3 / 4 ∧
    3 / 4 < d.bBox.1 ∧ d.bBox.1 < d.bBox.2 ∧
    d.pair23.lowerHi ≤ d.aBox.1 ∧ d.aBox.2 ≤ d.pair12.upperLo ∧
    d.pair23.lowerHi ≤ d.bBox.1 ∧ d.bBox.2 ≤ d.pair12.upperLo ∧
    1 ≤ d.pair12.gainLo ∧ 1 ≤ d.pair23.gainLo
  signs : polynomialValue N (3 / 2) 1 3 d.gainLo d.aBox.1 < 0 ∧
    0 < polynomialTailValue N (3 / 2) 1 3 d.gainHi d.aBox.2 ∧
    0 < polynomialTailValue N (3 / 2) 1 3 d.gainHi d.bBox.1 ∧
    polynomialValue N (3 / 2) 1 3 d.gainLo d.bBox.2 < 0
  upperTests : couplingBoxUpper N M d.pair12.gainBox d.pair23.gainBox
      d.pair23.lowerBox d.aBox d.pair12.upperBox ≤ d.costLo ∧
    reverseBoxUpper N M d.pair12.gainBox d.pair23.gainBox
      d.pair23.lowerBox d.bBox d.pair12.upperBox ≤ d.costLo

theorem Valid.outer_boxes {d : Row} {N M : ℕ} (h : d.Valid N M)
    {g : ℝ} (hg : g ∈ Icc d.gainLo d.gainHi) :
    lowerAtLevel 2 (3 / 2) 1 3 g ∈ Icc d.aBox.1 d.aBox.2 ∧
    upperAtLevel 2 (3 / 2) 1 3 g ∈ Icc d.bBox.1 d.bBox.2 := by
  rcases h.geometry with ⟨ha0, haa, hap, hpb, hbb, _, haB, _, hbB, hg12, hg23⟩
  have hgL : PairCost.meanReward (3 / 2) 3 ≤ d.gainLo := by
    dsimp [PairCost.meanReward, gainLo]
    linarith
  have hgU := hgL.trans (hg.1.trans hg.2)
  have hrA : 2 * d.aBox.2 / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right
      (by linarith [h.pair12.geometry.2.2.2.2.2.1] : 2 * d.aBox.2 ≤ 2 * d.pair12.upperHi)
      (by positivity)).trans h.pair12.ratios.1
  have hrB : 2 * d.bBox.1 / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right
      (by linarith [h.pair12.geometry.2.2.2.2.2.1] : 2 * d.bBox.1 ≤ 2 * d.pair12.upperHi)
      (by positivity)).trans h.pair12.ratios.1
  have s1 := curve_lt_of_polynomial_neg N ha0 hgL h.signs.1
  have s2 := curve_gt_of_polynomialTail_pos N (ha0.trans haa) hgU hrA h.signs.2.1
  have s3 := curve_gt_of_polynomialTail_pos N (by linarith : 0 < d.bBox.1)
    hgU hrB h.signs.2.2.1
  have s4 := curve_lt_of_polynomial_neg N (by linarith : 0 < d.bBox.2)
    hgL h.signs.2.2.2
  obtain ⟨l, hl, heL⟩ := exists_root_of_upcrossing haa (s1.trans_le hg.1) (hg.2.trans_lt s2)
  obtain ⟨r, hr, heR⟩ := exists_root_of_downcrossing hbb (hg.2.trans_lt s3) (s4.trans_le hg.1)
  have hlEq := lowerAtLevel_eq_of_root (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (1 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < (1 + 3) / 2) (ha0.trans hl.1)
    (by norm_num [PairArea.peak]; linarith [hl.2] : l < PairArea.peak (3 / 2) 1 3) heL
  have hrEq := upperAtLevel_eq_of_root (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (1 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < (1 + 3) / 2)
    (by norm_num [PairArea.peak]; linarith [hr.1] : PairArea.peak (3 / 2) 1 3 < r) heR
  rw [hlEq, hrEq]
  exact ⟨⟨hl.1.le, hl.2.le⟩, ⟨hr.1.le, hr.2.le⟩⟩

/-- Soundness on the complete cost cell; interval arithmetic only certifies
the two upper tests, while exact overlap identities supply nonnegativity. -/
theorem Valid.fourBounds {d : Row} {N M : ℕ} (h : d.Valid N M)
    {c : ℝ} (hc : c ∈ Icc d.costLo d.costHi)
    (huz : u 2 (3 / 2) c < zeta 2 (3 / 2) c)
    (hpu : PairArea.peak (3 / 2) 2 3 ≤ u 2 (3 / 2) c)
    (hzp : zeta 2 (3 / 2) c ≤ PairArea.peak (3 / 2) 1 2) :
    CompatibleAreas.FourBounds 2 (3 / 2) c (gain 2 (3 / 2) c)
      (auxiliary 2 (3 / 2) c) (gamma 2 (3 / 2) c) (a 2 (3 / 2) c)
      (u 2 (3 / 2) c) (zeta 2 (3 / 2) c) (b 2 (3 / 2) c) (beta 2 (3 / 2) c) := by
  obtain ⟨h12, hv12, hu, hbeta⟩ := h.pair12.certifies c hc
  obtain ⟨h23, hv23, hgamma, hzeta⟩ := h.pair23.certifies c hc
  have hcp : 0 < c := h.pair12.parameters.2.2.1.trans_le hc.1
  have ho := NNOverlapGeometry.ordered_of_overlap_crossings (by norm_num)
    (by norm_num) (by norm_num) hcp h12 h23 huz hpu hzp
  have hg : gain 2 (3 / 2) c ∈ Icc d.gainLo d.gainHi := by
    dsimp [gain, auxiliary, pairValue, PairCost.meanReward, gainLo, gainHi]
    constructor <;> linarith [hv12.1, hv12.2, hv23.1, hv23.2]
  obtain ⟨ha, hb⟩ := h.outer_boxes hg
  rcases h.geometry with ⟨_, _, _, _, _, hga, haB, hgb, hbB, hg12, hg23⟩
  have hQ := (coupling_box_bounds N M hv12 hv23 hgamma ha hbeta hg12 hg23
    h.pair23.geometry.1 hga haB h.pair12.ratios.1).2.trans (h.upperTests.1.trans hc.1)
  have hR := (reverse_box_upper N M hv12 hv23 hgamma hb hbeta hg12 hg23
    h.pair23.geometry.1 hgb hbB h.pair12.ratios.1 ho.a_pos).trans
    (h.upperTests.2.trans hc.1)
  have eG : gain 2 (3 / 2) c =
      PairPremiumRegularity.value 2 c 1 2 (3 / 2) +
        PairPremiumRegularity.value 2 c 2 3 (3 / 2) - 1 := by
    norm_num [gain, auxiliary, pairValue, PairCost.meanReward]
    ring
  have eK : auxiliary 2 (3 / 2) c = PairPremiumRegularity.value 2 c 2 3 (3 / 2) - 1 := by
    norm_num [auxiliary, pairValue, PairCost.meanReward]
  apply NNOverlapAreaIdentity.fourBounds_of_upper_tests ho hcp.le
    (area12_eq hcp h12 ho) (area23_eq hcp h23 ho)
  · rw [eG, eK]
    exact hQ
  · change PairArea.bandArea 2 (3 / 2) 1 3 (a 2 (3 / 2) c) (b 2 (3 / 2) c)
      (gain 2 (3 / 2) c) - CompatibleAreas.coupling 2 (3 / 2) (gain 2 (3 / 2) c)
        (auxiliary 2 (3 / 2) c) (gamma 2 (3 / 2) c) (a 2 (3 / 2) c) (beta 2 (3 / 2) c) ≤ c
    rw [eG, eK]
    exact hR

end Row

/-- Coverage records an actual valid row containing each point of the interval. -/
def Covered (N M : ℕ) (L H : ℝ) : Prop :=
  ∀ c ∈ Icc L H, ∃ d : Row, d.Valid N M ∧ c ∈ Icc d.costLo d.costHi

theorem Row.Valid.covered {d : Row} {N M : ℕ} (h : d.Valid N M) :
    Covered N M d.costLo d.costHi := fun _ hc => ⟨d, h, hc⟩

/-- Matching endpoints glue two certified covers with no omitted boundary. -/
theorem Covered.trans {N M : ℕ} {L H U : ℝ}
    (hLH : Covered N M L H) (hHU : Covered N M H U) : Covered N M L U := by
  intro c hc
  rcases le_total c H with h | h
  · exact hLH c ⟨hc.1, h⟩
  · exact hHU c ⟨h, hc.2⟩

end ItoPort.ShapeTwoNNBoxChecker
