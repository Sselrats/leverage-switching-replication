import ItoPort.ShapeTwoIntervalKernel
import ItoPort.ShapeTwoCurveBounds
import ItoPort.CertifiedPairBrackets

/-!
# A finite arithmetic checker for complete shape-two pair tubes

The data contain only real endpoints (rational in every generated instance).
Validity consists entirely of finite polynomial, logarithm-sum, and order
inequalities. Its soundness theorem derives activity and the actual optimal
gain and canonical root boxes on a whole cost interval.
-/

noncomputable section
namespace ItoPort.ShapeTwoPairBoxChecker
open Switching Set ShapeTwoIntervalKernel ShapeTwoCurveBounds

structure Data where
  gainLo : ℝ
  gainHi : ℝ
  shiftedGain : ℝ
  lowerLo : ℝ
  lowerHi : ℝ
  upperLo : ℝ
  upperHi : ℝ
  trialLo : ℝ
  trialHi : ℝ

namespace Data

def gainBox (d : Data) : ℝ × ℝ := (d.gainLo, d.gainHi)
def lowerBox (d : Data) : ℝ × ℝ := (d.lowerLo, d.lowerHi)
def upperBox (d : Data) : ℝ × ℝ := (d.upperLo, d.upperHi)

/-- Every field is a finite arithmetic check. No actual optimal gain,
actual root, actual infinite series, or actual integral occurs in it. -/
structure Valid (d : Data) (N M : ℕ) (i j cL cU : ℝ) : Prop where
  parameters : 0 ≤ i ∧ i < j ∧ 0 < cL ∧
    max (PairCost.meanReward (3 / 2) i) (PairCost.meanReward (3 / 2) j) < d.gainLo ∧
    d.gainLo ≤ d.gainHi ∧ PairCost.meanReward (3 / 2) j ≤ d.shiftedGain
  geometry : 0 < d.lowerLo ∧ d.lowerLo ≤ PairArea.peak (3 / 2) i j ∧
    0 < d.lowerHi ∧ d.lowerHi ≤ PairArea.peak (3 / 2) i j ∧
    PairArea.peak (3 / 2) i j ≤ d.upperLo ∧ d.upperLo ≤ d.upperHi ∧
    0 < d.trialLo ∧ d.trialLo ≤ PairArea.peak (3 / 2) i j ∧
    PairArea.peak (3 / 2) i j ≤ d.trialHi ∧ d.shiftedGain ≤ d.gainHi
  ratios : 2 * d.upperHi / ((N : ℝ) + 1) ≤ 1 / 2 ∧
    2 * d.trialHi / ((N : ℝ) + 1) ≤ 1 / 2
  signs : polynomialValue N (3 / 2) i j d.gainLo d.lowerLo < 0 ∧
    0 < polynomialTailValue N (3 / 2) i j d.gainHi d.lowerHi ∧
    0 < polynomialTailValue N (3 / 2) i j d.gainHi d.upperLo ∧
    polynomialValue N (3 / 2) i j d.gainLo d.upperHi < 0 ∧
    0 < polynomialTailValue N (3 / 2) i j d.shiftedGain d.trialLo ∧
    polynomialValue N (3 / 2) i j d.gainHi d.trialLo < 0 ∧
    0 < polynomialTailValue N (3 / 2) i j d.shiftedGain d.trialHi ∧
    polynomialValue N (3 / 2) i j d.gainHi d.trialHi < 0
  areas : 2 * cU ≤ areaLower N M (3 / 2) i j d.lowerLo d.upperHi d.gainLo ∧
    areaUpper N M (3 / 2) i j d.trialLo d.trialHi d.shiftedGain ≤ 2 * cL

private theorem ratio_of_le (N : ℕ) {x y : ℝ} (hxy : x ≤ y)
    (hy : 2 * y / ((N : ℝ) + 1) ≤ 1 / 2) :
    2 * x / ((N : ℝ) + 1) ≤ 1 / 2 :=
  (div_le_div_of_nonneg_right (by linarith : 2 * x ≤ 2 * y) (by positivity)).trans hy

theorem Valid.curve_signs {d : Data} {N M : ℕ} {i j cL cU : ℝ}
    (h : d.Valid N M i j cL cU) :
    PairArea.curve 2 (3 / 2) i j d.lowerLo < d.gainLo ∧
      d.gainHi < PairArea.curve 2 (3 / 2) i j d.lowerHi ∧
      d.gainHi < PairArea.curve 2 (3 / 2) i j d.upperLo ∧
      PairArea.curve 2 (3 / 2) i j d.upperHi < d.gainLo ∧
      d.shiftedGain < PairArea.curve 2 (3 / 2) i j d.trialLo ∧
      PairArea.curve 2 (3 / 2) i j d.trialLo < d.gainHi ∧
      d.shiftedGain < PairArea.curve 2 (3 / 2) i j d.trialHi ∧
      PairArea.curve 2 (3 / 2) i j d.trialHi < d.gainHi := by
  rcases h.parameters with ⟨hi, hij, _, hgL, hgLU, hg0⟩
  rcases h.geometry with ⟨huL, huLp, huU, huUp, hwL, hwLU, ha0, ha0p, hb0, _⟩
  rcases h.signs with ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩
  have hm : 0 < (i + j) / 2 := by linarith
  have hp := PairArea.peak_pos (by norm_num : (0 : ℝ) < 3 / 2) hm
  have hgLj := (le_max_right _ _).trans hgL.le
  have hgUj := hgLj.trans hgLU
  refine ⟨curve_lt_of_polynomial_neg N huL hgLj s1,
    curve_gt_of_polynomialTail_pos N huU hgUj
      (ratio_of_le N (huUp.trans (hwL.trans hwLU)) h.ratios.1) s2,
    curve_gt_of_polynomialTail_pos N (hp.trans_le hwL) hgUj
      (ratio_of_le N hwLU h.ratios.1) s3,
    curve_lt_of_polynomial_neg N (hp.trans_le (hwL.trans hwLU)) hgLj s4,
    curve_gt_of_polynomialTail_pos N ha0 hg0
      (ratio_of_le N (ha0p.trans hb0) h.ratios.2) s5,
    curve_lt_of_polynomial_neg N ha0 hgUj s6,
    curve_gt_of_polynomialTail_pos N (hp.trans_le hb0) hg0 h.ratios.2 s7,
    curve_lt_of_polynomial_neg N (hp.trans_le hb0) hgUj s8⟩

/-- Soundness of the finite checker, uniformly over every cost in the box. -/
theorem Valid.certifies {d : Data} {N M : ℕ} {i j cL cU : ℝ}
    (h : d.Valid N M i j cL cU) :
    ∀ cost ∈ Icc cL cU, PairPremiumRegularity.Active 2 cost i j (3 / 2) ∧
      PairPremiumRegularity.value 2 cost i j (3 / 2) ∈ Icc d.gainLo d.gainHi ∧
      PairPremiumRegularity.lower 2 cost i j (3 / 2) ∈ Icc d.lowerLo d.lowerHi ∧
      PairPremiumRegularity.upper 2 cost i j (3 / 2) ∈ Icc d.upperLo d.upperHi := by
  rcases h.parameters with ⟨hi, hij, hc, hgL, hgLU, _⟩
  rcases h.geometry with ⟨huL, huLp, huU, huUp, hwL, hwLU, ha0, ha0p, hb0, hg0⟩
  rcases h.curve_signs with ⟨hlu, huu, hlw, huw, ha0l, ha0u, hb0l, hb0u⟩
  have hm : 0 < (i + j) / 2 := by linarith
  have hwU := hwL.trans hwLU
  have hgU := huu.trans_le (PairArea.curve_le_peak (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 / 2) hij hm huU.le)
  have hAL : 2 * cU ≤ PairArea.area 2 (3 / 2) i j d.gainLo :=
    h.areas.1.trans ((bandArea_bounds N M (3 / 2) i j d.gainLo huL (huLp.trans hwU)
      h.ratios.1).1.trans (CertifiedPairBrackets.bandArea_le_area
        (by norm_num) (by norm_num) hi hij hgL huL (huLp.trans hwU)))
  have hAU : PairArea.area 2 (3 / 2) i j d.gainHi ≤ 2 * cL :=
    (CertifiedPairBrackets.area_le_bandArea (by norm_num) (by norm_num) hi hij
      ha0 ha0p hb0 hg0 ha0l.le ha0u.le hb0l.le hb0u.le).trans
      ((bandArea_bounds N M (3 / 2) i j d.shiftedGain ha0 (ha0p.trans hb0)
        h.ratios.2).2.trans h.areas.2)
  exact CertifiedPairBrackets.value_and_roots_on_cost_interval (by norm_num)
    (by norm_num) hc hi hij hgL hgLU hgU hAL hAU ⟨huL.le, huLp⟩ ⟨huU.le, huUp⟩
    hwL hwU hlu.le huu.le hlw.le huw.le

end Data
end ItoPort.ShapeTwoPairBoxChecker
