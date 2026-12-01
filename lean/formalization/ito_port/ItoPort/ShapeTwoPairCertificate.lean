import ItoPort.ShapeTwoIntervalKernel
import ItoPort.ShapeTwoCurveBounds
import ItoPort.CertifiedPairBrackets

/-!
# Concrete optimal pair certificates near the adjacent transition

The rational arithmetic below concerns `F = 2`, `eta = 3/2`, and levels
1, 2, 3. Actual positive-part areas are bounded by signed areas on fixed
rational intervals. This proves activity and enclosures of the already
defined optimal pair values and canonical thresholds. Floating-point
exploration is not a premise, and no external interval report is trusted.
-/

noncomputable section
namespace ItoPort.ShapeTwoPairCertificate
open Switching Set
open ShapeTwoIntervalKernel ShapeTwoCurveBounds

private theorem certify {i j cL cU gL gU g0 uL uU wL wU a0 b0 : ℝ}
    (hp : 0 ≤ i ∧ i < j ∧ 0 < cL ∧
      max (PairCost.meanReward (3 / 2) i) (PairCost.meanReward (3 / 2) j) < gL ∧ gL ≤ gU)
    (hs : 0 < uL ∧ uL ≤ PairArea.peak (3 / 2) i j ∧
      0 ≤ uU ∧ uU ≤ PairArea.peak (3 / 2) i j ∧
      PairArea.peak (3 / 2) i j ≤ wL ∧ PairArea.peak (3 / 2) i j ≤ wU ∧
      0 < a0 ∧ a0 ≤ PairArea.peak (3 / 2) i j ∧
      PairArea.peak (3 / 2) i j ≤ b0 ∧ g0 ≤ gU)
    (hv : PairArea.curve 2 (3 / 2) i j uL < gL ∧
      gU < PairArea.curve 2 (3 / 2) i j uU ∧
      gU < PairArea.curve 2 (3 / 2) i j wL ∧
      PairArea.curve 2 (3 / 2) i j wU < gL ∧
      g0 < PairArea.curve 2 (3 / 2) i j a0 ∧
      PairArea.curve 2 (3 / 2) i j a0 < gU ∧
      g0 < PairArea.curve 2 (3 / 2) i j b0 ∧
      PairArea.curve 2 (3 / 2) i j b0 < gU)
    (hr : 2 * wU / (25 : ℝ) ≤ 1 / 2 ∧ 2 * b0 / (25 : ℝ) ≤ 1 / 2)
    (hA : 2 * cU ≤ areaLower 24 24 (3 / 2) i j uL wU gL ∧
      areaUpper 24 24 (3 / 2) i j a0 b0 g0 ≤ 2 * cL) :
    ∀ cost ∈ Icc cL cU, PairPremiumRegularity.Active 2 cost i j (3 / 2) ∧
      PairPremiumRegularity.value 2 cost i j (3 / 2) ∈ Icc gL gU ∧
      PairPremiumRegularity.lower 2 cost i j (3 / 2) ∈ Icc uL uU ∧
      PairPremiumRegularity.upper 2 cost i j (3 / 2) ∈ Icc wL wU := by
  rcases hp with ⟨hi, hij, hc, hgL, hgLU⟩
  rcases hs with ⟨huL, huLp, huU, huUp, hwL, hwU, ha0, ha0p, hb0, hg0⟩
  rcases hv with ⟨hlu, huu, hlw, huw, ha0l, ha0u, hb0l, hb0u⟩
  have hm : 0 < (i + j) / 2 := by linarith
  have hgU := huu.trans_le (PairArea.curve_le_peak (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 / 2) hij hm huU)
  have hAL : 2 * cU ≤ PairArea.area 2 (3 / 2) i j gL :=
    hA.1.trans ((bandArea_bounds 24 24 (3 / 2) i j gL huL (huLp.trans hwU)
      (by convert hr.1 using 1; norm_num)).1.trans (CertifiedPairBrackets.bandArea_le_area
        (by norm_num) (by norm_num) hi hij hgL huL (huLp.trans hwU)))
  have hAU : PairArea.area 2 (3 / 2) i j gU ≤ 2 * cL :=
    (CertifiedPairBrackets.area_le_bandArea (by norm_num) (by norm_num) hi hij
      ha0 ha0p hb0 hg0 ha0l.le ha0u.le hb0l.le hb0u.le).trans
      ((bandArea_bounds 24 24 (3 / 2) i j g0 ha0 (ha0p.trans hb0)
        (by convert hr.2 using 1; norm_num)).2.trans hA.2)
  exact CertifiedPairBrackets.value_and_roots_on_cost_interval (by norm_num)
    (by norm_num) hc hi hij hgL hgLU hgU hAL hAU ⟨huL.le, huLp⟩ ⟨huU, huUp⟩
    hwL hwU hlu.le huu.le hlw.le huw.le

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
/-- The actual pair-12 value and thresholds throughout the full cost tube. -/
theorem pair12_tube :
    ∀ cost ∈ Icc (607 / 10000) (38 / 625), PairPremiumRegularity.Active 2 cost 1 2 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 1 2 (3 / 2) ∈ Icc (67281 / 50000) (13457 / 10000) ∧
      PairPremiumRegularity.lower 2 cost 1 2 (3 / 2) ∈ Icc (3252501 / 5000000) (3253579 / 5000000) ∧
      PairPremiumRegularity.upper 2 cost 1 2 (3 / 2) ∈ Icc (7281453 / 5000000) (72833 / 50000) := by
  apply certify (g0 := (1345699 / 1000000)) (a0 := (6507157 / 10000000)) (b0 := (14562907 / 10000000))
  · norm_num [PairCost.meanReward]
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num
  · constructor <;>
      norm_num [areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper,
        logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
        ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
/-- The actual optimal pair-13 value; this is distinct from the adjacent-sum level. -/
theorem pair13_tube :
    ∀ cost ∈ Icc (607 / 10000) (38 / 625), PairPremiumRegularity.Active 2 cost 1 3 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 1 3 (3 / 2) ∈ Icc (73749 / 50000) (14751 / 10000) ∧
      PairPremiumRegularity.lower 2 cost 1 3 (3 / 2) ∈ Icc (1261877 / 2500000) (1262293 / 2500000) ∧
      PairPremiumRegularity.upper 2 cost 1 3 (3 / 2) ∈ Icc (2048477 / 2000000) (1280557 / 1250000) := by
  apply certify (g0 := (1475099 / 1000000)) (a0 := (5049171 / 10000000)) (b0 := (5121193 / 5000000))
  · norm_num [PairCost.meanReward]
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num
  · constructor <;>
      norm_num [areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper,
        logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
        ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
/-- Sharper actual pair-12 enclosures at cost 0.0607. -/
theorem pair12_left :
    ∀ cost ∈ Icc (607 / 10000) (607 / 10000), PairPremiumRegularity.Active 2 cost 1 2 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 1 2 (3 / 2) ∈ Icc (21531 / 16000) (3364219 / 2500000) ∧
      PairPremiumRegularity.lower 2 cost 1 2 (3 / 2) ∈ Icc (3253410423 / 5000000000) (6506823541 / 10000000000) ∧
      PairPremiumRegularity.upper 2 cost 1 2 (3 / 2) ∈ Icc (7281739641 / 5000000000) (14563483899 / 10000000000) := by
  apply certify (g0 := (1345687599 / 1000000000)) (a0 := (325341177 / 500000000)) (b0 := (14563479283 / 10000000000))
  · norm_num [PairCost.meanReward]
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num
  · constructor <;>
      norm_num [areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper,
        logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
        ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
/-- Sharper actual pair-12 enclosures at cost 0.0608. -/
theorem pair12_right :
    ∀ cost ∈ Icc (38 / 625) (38 / 625), PairPremiumRegularity.Active 2 cost 1 2 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 1 2 (3 / 2) ∈ Icc (13456239 / 10000000) (168203 / 125000) ∧
      PairPremiumRegularity.lower 2 cost 1 2 (3 / 2) ∈ Icc (1301021561 / 2000000000) (6505110499 / 10000000000) ∧
      PairPremiumRegularity.upper 2 cost 1 2 (3 / 2) ∈ Icc (14566414609 / 10000000000) (1820802403 / 1250000000) := by
  apply certify (g0 := (1345623999 / 1000000000)) (a0 := (3252555249 / 5000000000)) (b0 := (1456641461 / 1000000000))
  · norm_num [PairCost.meanReward]
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 24 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num
  · constructor <;>
      norm_num [areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper,
        logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
        ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

end ItoPort.ShapeTwoPairCertificate
