import ItoPort.ShapeTwoIntervalKernel
import ItoPort.ShapeTwoCurveBounds
import ItoPort.CertifiedPairBrackets

/-!
# Exact pair-23 certificates at the printed adjacent transition endpoints

The rational arithmetic below concerns `F = 2`, `eta = 3/2`, and levels
1, 2, 3. Actual positive-part areas are bounded by signed areas on fixed
rational intervals. This proves activity and enclosures of the already
defined optimal pair values and canonical thresholds. Floating-point
exploration is not a premise, and no external interval report is trusted.
Both integral approximations use order 48, with the Taylor tail ratio checked
against 49. The gain brackets and all eight curve signs are proved here by
exact rational arithmetic.
-/

noncomputable section
namespace ItoPort.ShapeTwoNNPrecisePair23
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
    (hr : 2 * wU / (49 : ℝ) ≤ 1 / 2 ∧ 2 * b0 / (49 : ℝ) ≤ 1 / 2)
    (hA : 2 * cU ≤ areaLower 48 48 (3 / 2) i j uL wU gL ∧
      areaUpper 48 48 (3 / 2) i j a0 b0 g0 ≤ 2 * cL) :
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
    hA.1.trans ((bandArea_bounds 48 48 (3 / 2) i j gL huL (huLp.trans hwU)
      (by convert hr.1 using 1; norm_num)).1.trans (CertifiedPairBrackets.bandArea_le_area
        (by norm_num) (by norm_num) hi hij hgL huL (huLp.trans hwU)))
  have hAU : PairArea.area 2 (3 / 2) i j gU ≤ 2 * cL :=
    (CertifiedPairBrackets.area_le_bandArea (by norm_num) (by norm_num) hi hij
      ha0 ha0p hb0 hg0 ha0l.le ha0u.le hb0l.le hb0u.le).trans
      ((bandArea_bounds 48 48 (3 / 2) i j g0 ha0 (ha0p.trans hb0)
        (by convert hr.2 using 1; norm_num)).2.trans hA.2)
  exact CertifiedPairBrackets.value_and_roots_on_cost_interval (by norm_num)
    (by norm_num) hc hi hij hgL hgLU hgU hAL hAU ⟨huL.le, huLp⟩ ⟨huU, huUp⟩
    hwL hwU hlu.le huu.le hlw.le huw.le

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
/-- Exact pair-23 activity, optimal value, and canonical root boxes at the left printed cost endpoint. -/
theorem pair23_left :
    ∀ cost ∈ Icc (151931444838194506869 / 2500000000000000000000) (151931444838194506869 / 2500000000000000000000), PairPremiumRegularity.Active 2 cost 2 3 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 2 3 (3 / 2) ∈ Icc (227497834021598152677906851 / 200000000000000000000000000) (568744585053995381694767131 / 500000000000000000000000000) ∧
      PairPremiumRegularity.lower 2 cost 2 3 (3 / 2) ∈ Icc (32587589033001141185413994182373 / 100000000000000000000000000000000) (16293794516500570592706997843019 / 50000000000000000000000000000000) ∧
      PairPremiumRegularity.upper 2 cost 2 3 (3 / 2) ∈ Icc (17763903259110049428731347875973 / 20000000000000000000000000000000) (17763903259110049428731348199127 / 20000000000000000000000000000000) := by
  apply certify (g0 := (113748917010799076338953426199 / 100000000000000000000000000000)) (a0 := (32587589033001141185413995686037 / 100000000000000000000000000000000)) (b0 := (44409758147775123571828369689933 / 50000000000000000000000000000000))
  · norm_num [PairCost.meanReward]
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply curve_lt_of_polynomial_neg 48 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 48 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 48 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 48 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 48 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 48 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 48 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 48 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num
  · constructor <;>
      norm_num [areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper,
        logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
        ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
/-- Exact pair-23 activity, optimal value, and canonical root boxes at the right printed cost endpoint. -/
theorem pair23_right :
    ∀ cost ∈ Icc (607725779352778027477 / 10000000000000000000000) (607725779352778027477 / 10000000000000000000000), PairPremiumRegularity.Active 2 cost 2 3 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 2 3 (3 / 2) ∈ Icc (227497834021598152677892887 / 200000000000000000000000000) (568744585053995381694732221 / 500000000000000000000000000) ∧
      PairPremiumRegularity.lower 2 cost 2 3 (3 / 2) ∈ Icc (16293794516500570592699498104443 / 50000000000000000000000000000000) (32587589033001141185398997712551 / 100000000000000000000000000000000) ∧
      PairPremiumRegularity.upper 2 cost 2 3 (3 / 2) ∈ Icc (17763903259110049428734571105741 / 20000000000000000000000000000000) (3552780651822009885746914285779 / 4000000000000000000000000000000) := by
  apply certify (g0 := (113748917010799076338946444199 / 100000000000000000000000000000)) (a0 := (651751780660022823707979954251 / 2000000000000000000000000000000)) (b0 := (44409758147775123571836427764353 / 50000000000000000000000000000000))
  · norm_num [PairCost.meanReward]
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply curve_lt_of_polynomial_neg 48 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 48 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 48 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 48 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 48 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 48 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_gt_of_polynomialTail_pos 48 (by norm_num)
        (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
    · apply curve_lt_of_polynomial_neg 48 (by norm_num) (by norm_num [PairCost.meanReward])
      norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
        ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num
  · constructor <;>
      norm_num [areaLower, areaUpper, PairCost.meanReward, durationLower, durationUpper,
        logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
        ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]


end ItoPort.ShapeTwoNNPrecisePair23
