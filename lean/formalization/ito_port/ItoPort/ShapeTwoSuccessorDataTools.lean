import ItoPort.FourThresholdRootBoxes
import ItoPort.ShapeTwoPairBoxChecker

/-!
# Finite-test adapters for the shape-two successor data

These adapters turn polynomial and finite-integral inequalities into actual
root boxes and actual outer-pair area bounds. Every numerical instance is
checked separately by rational arithmetic; no floating-point record is an input.
-/

noncomputable section
namespace ItoPort.ShapeTwoSuccessorDataTools
open Switching Set ShapeTwoIntervalKernel ShapeTwoCurveBounds FourThresholdRootBoxes

/-- Four finite polynomial signs certify the actual two-root box. -/
def pairBox (N : ℕ) (i j gL gU lL lU rL rU : ℝ)
    (hgeo : 0 < lL ∧ lL < lU ∧ lU < PairArea.peak (3 / 2) i j ∧
      PairArea.peak (3 / 2) i j < rL ∧ rL < rU)
    (hg : PairCost.meanReward (3 / 2) j ≤ gL ∧ gL ≤ gU)
    (hr : 2 * rU / ((N : ℝ) + 1) ≤ 1 / 2)
    (hs : polynomialValue N (3 / 2) i j gL lL < 0 ∧
      0 < polynomialTailValue N (3 / 2) i j gU lU ∧
      0 < polynomialTailValue N (3 / 2) i j gU rL ∧
      polynomialValue N (3 / 2) i j gL rU < 0) :
    PairBox 2 (3 / 2) i j gL gU := by
  rcases hgeo with ⟨hl, hll, hlp, hpr, hrr⟩
  have hratio {y : ℝ} (hy : y ≤ rU) : 2 * y / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (by linarith : 2 * y ≤ 2 * rU) (by positivity)).trans hr
  exact ⟨lL, lU, rL, rU, hl, hll, hlp, hpr, hrr,
    curve_lt_of_polynomial_neg N hl hg.1 hs.1,
    curve_gt_of_polynomialTail_pos N (hl.trans hll) (hg.1.trans hg.2)
      (hratio (hlp.trans (hpr.trans hrr)).le) hs.2.1,
    curve_gt_of_polynomialTail_pos N (hl.trans (hll.trans (hlp.trans hpr)))
      (hg.1.trans hg.2) (hratio hrr.le) hs.2.2.1,
    curve_lt_of_polynomial_neg N (hl.trans (hll.trans (hlp.trans (hpr.trans hrr))))
      hg.1 hs.2.2.2⟩

/-- A signed band gives an actual outer-area lower bound, while a shifted
level enclosing both actual roots gives the upper bound. -/
theorem outerAreas (N M : ℕ) {cL cU gL gU g0 a b a0 b0 : ℝ}
    (hg : 1 < gU ∧ 0 ≤ g0 ∧ g0 ≤ gL)
    (hgeo : 0 < a ∧ a ≤ b ∧ 0 < a0 ∧ a0 ≤ 3 / 4 ∧ 3 / 4 ≤ b0)
    (hr : 2 * b / ((N : ℝ) + 1) ≤ 1 / 2 ∧
      2 * b0 / ((N : ℝ) + 1) ≤ 1 / 2)
    (hs : 0 < polynomialTailValue N (3 / 2) 1 3 g0 a0 ∧
      polynomialValue N (3 / 2) 1 3 gL a0 < 0 ∧
      0 < polynomialTailValue N (3 / 2) 1 3 g0 b0 ∧
      polynomialValue N (3 / 2) 1 3 gL b0 < 0)
    (hA : cU ≤ areaLower N M (3 / 2) 1 3 a b gU ∧
      areaUpper N M (3 / 2) 1 3 a0 b0 g0 ≤ 2 * cL) :
    cU ≤ PairArea.area 2 (3 / 2) 1 3 gU ∧
      PairArea.area 2 (3 / 2) 1 3 gL ≤ 2 * cL := by
  rcases hgeo with ⟨ha, hab, ha0, ha0p, hb0⟩
  have hab0 : a0 ≤ b0 := ha0p.trans hb0
  have hb0pos : 0 < b0 := ha0.trans_le hab0
  have hratA : 2 * a0 / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (by linarith : 2 * a0 ≤ 2 * b0) (by positivity)).trans hr.2
  have hj0 : PairCost.meanReward (3 / 2) 3 ≤ g0 := by
    norm_num [PairCost.meanReward]
    exact hg.2.1
  have hjL := hj0.trans hg.2.2
  have s1 := curve_gt_of_polynomialTail_pos N ha0 hj0 hratA hs.1
  have s2 := curve_lt_of_polynomial_neg N ha0 hjL hs.2.1
  have s3 := curve_gt_of_polynomialTail_pos N hb0pos hj0 hr.2 hs.2.2.1
  have s4 := curve_lt_of_polynomial_neg N hb0pos hjL hs.2.2.2
  refine ⟨?_, ?_⟩
  · exact (hA.1.trans (bandArea_bounds N M (3 / 2) 1 3 gU ha hab hr.1).1).trans
      (CertifiedPairBrackets.bandArea_le_area (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num [PairCost.meanReward]; exact hg.1) ha hab)
  · exact (CertifiedPairBrackets.area_le_bandArea (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ha0
      (by norm_num [PairArea.peak]; exact ha0p)
      (by norm_num [PairArea.peak]; exact hb0)
      hg.2.2 s1.le s2.le s3.le s4.le).trans
      ((bandArea_bounds N M (3 / 2) 1 3 g0 ha0 hab0 hr.2).2.trans hA.2)

end ItoPort.ShapeTwoSuccessorDataTools
