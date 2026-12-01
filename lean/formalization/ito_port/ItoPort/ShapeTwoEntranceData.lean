import ItoPort.ShapeTwoCurveBounds
import ItoPort.ShapeTwoIntervalKernel

/-! Finite rational tests for the literal entrance example F=2, eta=2.1,
g=2.21. All bounds below follow from proved Taylor/logarithm remainders;
no printed decimal approximation is an input. -/
noncomputable section
namespace ItoPort.ShapeTwoEntranceData
open Switching ShapeTwoCurveBounds ShapeTwoIntervalKernel
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem outer_left_lo : PairArea.curve 2 (21/10) 1 3 (199/500) < 221/100 := by
  apply curve_lt_of_polynomial_neg 30 (by norm_num) (by norm_num [PairCost.meanReward])
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_left_hi : (221/100 : ℝ) < PairArea.curve 2 (21/10) 1 3 (399/1000) := by
  apply curve_gt_of_polynomialTail_pos 30 (by norm_num)
    (by norm_num [PairCost.meanReward]) (by norm_num)
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_right_lo : (221/100 : ℝ) < PairArea.curve 2 (21/10) 1 3 (577/250) := by
  apply curve_gt_of_polynomialTail_pos 30 (by norm_num)
    (by norm_num [PairCost.meanReward]) (by norm_num)
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_right_hi : PairArea.curve 2 (21/10) 1 3 (231/100) < 221/100 := by
  apply curve_lt_of_polynomial_neg 30 (by norm_num) (by norm_num [PairCost.meanReward])
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_shift_left : (2209/1000 : ℝ) < PairArea.curve 2 (21/10) 1 3 (199/500) := by
  apply curve_gt_of_polynomialTail_pos 30 (by norm_num)
    (by norm_num [PairCost.meanReward]) (by norm_num)
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_shift_right : (2209/1000 : ℝ) < PairArea.curve 2 (21/10) 1 3 (231/100) := by
  apply curve_gt_of_polynomialTail_pos 30 (by norm_num)
    (by norm_num [PairCost.meanReward]) (by norm_num)
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem middle_left_lo : PairArea.curve 2 (21/10) 1 2 (703/1000) < 221/100 := by
  apply curve_lt_of_polynomial_neg 30 (by norm_num) (by norm_num [PairCost.meanReward])
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem middle_shift_left : (4419/2000 : ℝ) < PairArea.curve 2 (21/10) 1 2 (703/1000) := by
  apply curve_gt_of_polynomialTail_pos 30 (by norm_num)
    (by norm_num [PairCost.meanReward]) (by norm_num)
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem middle_right_lo : (221/100 : ℝ) < PairArea.curve 2 (21/10) 1 2 (106/25) := by
  apply curve_gt_of_polynomialTail_pos 30 (by norm_num)
    (by norm_num [PairCost.meanReward]) (by norm_num)
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem middle_right_hi : PairArea.curve 2 (21/10) 1 2 (2121/500) < 221/100 := by
  apply curve_lt_of_polynomial_neg 30 (by norm_num) (by norm_num [PairCost.meanReward])
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem middle_shift_right : (4419/2000 : ℝ) < PairArea.curve 2 (21/10) 1 2 (2121/500) := by
  apply curve_gt_of_polynomialTail_pos 30 (by norm_num)
    (by norm_num [PairCost.meanReward]) (by norm_num)
  norm_num [polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_area_lower : (3:ℝ) < PairArea.bandArea 2 (21/10) 1 3 (399/1000) (577/250) (221/100) := by
  have h := bandArea_bounds 30 30 (21/10) 1 3 (221/100)
    (a := 399/1000) (b := 577/250) (by norm_num) (by norm_num) (by norm_num)
  apply lt_of_lt_of_le _ h.1
  norm_num [areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
    thetaIntegralLower, thetaIntegralUpper, PairCost.meanReward, ThetaPolynomial.primitive,
    ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_area_upper : PairArea.bandArea 2 (21/10) 1 3 (199/500) (231/100) (2209/1000) < 76/25 := by
  have h := bandArea_bounds 30 30 (21/10) 1 3 (2209/1000)
    (a := 199/500) (b := 231/100) (by norm_num) (by norm_num) (by norm_num)
  apply lt_of_le_of_lt h.2
  norm_num [areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
    thetaIntegralLower, thetaIntegralUpper, PairCost.meanReward, ThetaPolynomial.primitive,
    ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem middle_area_upper : PairArea.bandArea 2 (21/10) 1 2 (703/1000) (2121/500) (4419/2000) < 3 := by
  have h := bandArea_bounds 30 30 (21/10) 1 2 (4419/2000)
    (a := 703/1000) (b := 2121/500) (by norm_num) (by norm_num) (by norm_num)
  apply lt_of_le_of_lt h.2
  norm_num [areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
    thetaIntegralLower, thetaIntegralUpper, PairCost.meanReward, ThetaPolynomial.primitive,
    ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem theta_upper : ThreeLevelDuration.thetaIntegral (2121/500) < 94 := by
  have h := ThetaTaylor.integral_theta_le_primitive_add 30
    (by norm_num : (0:ℝ) ≤ 2121/500) (by norm_num)
  apply lt_of_le_of_lt h
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

theorem log_upper : Real.log ((2121/500:ℝ)/(199/500)) < 12/5 := by
  have h := log_ratio_bounds 30 (by norm_num : (0:ℝ) < 199/500)
    (by norm_num : (199/500:ℝ) ≤ 2121/500)
  apply lt_of_le_of_lt h.2
  norm_num [logLower, logUpper, Finset.sum_range_succ]
end ItoPort.ShapeTwoEntranceData
