import ItoPort.FourThresholdRootBoxes
import ItoPort.ShapeTwoResidualBounds
import ItoPort.ShapeTwoCurveBounds

/-!
# A finite successor shooting rectangle across the NN contact tube

All scalar inequalities below are evaluated by kernel-checked rational
arithmetic using the actual theta and logarithm bounds. The moving-root
rectangle is derived from finite curve signs, and the outer area is bounded
at fixed endpoint gains rather than treating root errors as exact values.
-/

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
namespace ItoPort.ShapeTwoSuccessorCentralData
open Switching CompatibleAreas Set
open FourThresholdRootBoxes ShapeTwoCurveBounds ShapeTwoIntervalKernel ShapeTwoResidualBounds

def gainLo : ℝ := (37077 / 25000)
def gainHi : ℝ := (297 / 200)
def auxLo : ℝ := (6873 / 50000)
def auxHi : ℝ := (2751 / 20000)

def pair23Box : PairBox 2 (3 / 2) 2 3 (PairCost.meanReward (3 / 2) 2 + auxLo) (PairCost.meanReward (3 / 2) 2 + auxHi) := by
  refine ⟨(32581323 / 100000000), (32600659 / 100000000), (2775171 / 3125000), (88826249 / 100000000), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num [PairArea.peak]
  · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi])
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]) (by norm_num)
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]) (by norm_num)
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi])
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]

def pair13Box : PairBox 2 (3 / 2) 1 3 (gainLo) (gainHi) := by
  refine ⟨(51624519 / 100000000), (51905469 / 100000000), (25168627 / 25000000), (12627561 / 12500000), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num [PairArea.peak]
  · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi])
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]) (by norm_num)
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]) (by norm_num)
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi])
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]

def pair12Box : PairBox 2 (3 / 2) 1 2 (gainLo - auxHi) (gainHi - auxLo) := by
  refine ⟨(16256451 / 25000000), (32785763 / 50000000), (144776463 / 100000000), (145707517 / 100000000), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num [PairArea.peak]
  · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi])
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]) (by norm_num)
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]) (by norm_num)
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi])
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]

def upperGain13Box : PairBox 2 (3 / 2) 1 3 (gainHi) (gainHi) := by
  refine ⟨(12976367 / 25000000), (51905469 / 100000000), (25168627 / 25000000), (100674509 / 100000000), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num [PairArea.peak]
  · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi])
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]) (by norm_num)
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]) (by norm_num)
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi])
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]

def upperGain12Box : PairBox 2 (3 / 2) 1 2 (gainHi - auxHi) (gainHi - auxLo) := by
  refine ⟨(839 / 1280), (32785763 / 50000000), (144776463 / 100000000), (72409161 / 50000000), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num [PairArea.peak]
  · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi])
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]) (by norm_num)
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]) (by norm_num)
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
  · apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo, gainHi, auxLo, auxHi])
    norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]

def rectangle : Rectangle 2 (3 / 2) gainLo gainHi auxLo auxHi where
  pair23 := pair23Box
  pair13 := pair13Box
  pair12 := pair12Box
  gamma_a := by norm_num [pair23Box, pair13Box]
  a_u := by norm_num [pair13Box, pair12Box]
  u_zeta := by norm_num [pair12Box, pair23Box]
  zeta_b := by norm_num [pair23Box, pair13Box]
  b_beta := by norm_num [pair13Box, pair12Box]

theorem upperQ_numeric :
    couplingBoxUpper 24 24 (gainHi - auxHi, gainHi - auxLo) (1 + auxLo, 1 + auxHi)
      (pair23Box.lowerLo, pair23Box.lowerHi) (upperGain13Box.lowerLo, upperGain13Box.lowerHi)
      (upperGain12Box.upperLo, upperGain12Box.upperHi) < 607 / 10000 := by
  norm_num [couplingBoxUpper, gainHi, auxLo, auxHi, pair23Box, upperGain13Box, upperGain12Box,
    durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
    ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_area_endpoint_bounds :
    (38 / 625 : ℝ) ≤ PairArea.area 2 (3 / 2) 1 3 gainHi ∧
      PairArea.area 2 (3 / 2) 1 3 gainLo ≤ 2 * (607 / 10000) := by
  constructor
  · have hn : (38 / 625 : ℝ) ≤ areaLower 24 24 (3 / 2) 1 3 (12976367 / 25000000) (100674509 / 100000000) gainHi := by
      norm_num [areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ, PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]
    exact (hn.trans (bandArea_bounds 24 24 (3 / 2) 1 3 gainHi
      (a := (12976367 / 25000000)) (b := (100674509 / 100000000)) (by norm_num) (by norm_num) (by norm_num)).1).trans
      (CertifiedPairBrackets.bandArea_le_area (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num [PairCost.meanReward, gainHi]) (by norm_num) (by norm_num))
  · have h1 : (1483079 / 1000000) < PairArea.curve 2 (3 / 2) 1 3 (25812223 / 50000000) := by
      apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
    have h2 : PairArea.curve 2 (3 / 2) 1 3 (25812223 / 50000000) < gainLo := by
      apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo])
      norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
    have h3 : (1483079 / 1000000) < PairArea.curve 2 (3 / 2) 1 3 (50510289 / 50000000) := by
      apply curve_gt_of_polynomialTail_pos 24 (by norm_num) (by norm_num [PairCost.meanReward]) (by norm_num)
      norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
    have h4 : PairArea.curve 2 (3 / 2) 1 3 (50510289 / 50000000) < gainLo := by
      apply curve_lt_of_polynomial_neg 24 (by norm_num) (by norm_num [PairCost.meanReward, gainLo])
      norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, gainLo, gainHi, auxLo, auxHi]
    have hn : areaUpper 24 24 (3 / 2) 1 3 (25812223 / 50000000) (50510289 / 50000000) (1483079 / 1000000) ≤ 2 * (607 / 10000) := by
      norm_num [areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ, PairCost.meanReward, gainLo, gainHi, auxLo, auxHi]
    exact (CertifiedPairBrackets.area_le_bandArea (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [PairArea.peak]) (by norm_num [PairArea.peak])
      (by norm_num [gainLo]) h1.le h2.le h3.le h4.le).trans
      ((bandArea_bounds 24 24 (3 / 2) 1 3 (1483079 / 1000000)
        (a := (25812223 / 50000000)) (b := (50510289 / 50000000)) (by norm_num) (by norm_num) (by norm_num)).2.trans hn)

end ItoPort.ShapeTwoSuccessorCentralData
