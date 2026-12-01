import ItoPort.ShapeTwoEntranceData

/-! Fine finite rational tests for the printed zero-entrance cycle.
The selected entry point is exactly 2.00694; actual roots stay implicit. -/
noncomputable section
namespace ItoPort.EntranceCycleData
open Switching ShapeTwoCurveBounds ShapeTwoIntervalKernel
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def aLo : ℝ := 39819202170/100000000000
def aHi : ℝ := 39819202171/100000000000
def bLo : ℝ := 230897499112/100000000000
def bHi : ℝ := 230897499113/100000000000
def betaLo : ℝ := 42409736991/10000000000
def betaHi : ℝ := 42409736992/10000000000
def entry : ℝ := 100347/50000

theorem a_lo : PairArea.curve 2 (21/10) 1 3 aLo < 221/100 := by
  apply curve_lt_of_polynomial_neg 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry]) (by norm_num [PairCost.meanReward])
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem a_hi : (221/100 : ℝ) < PairArea.curve 2 (21/10) 1 3 aHi := by
  apply curve_gt_of_polynomialTail_pos 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
    (by norm_num [PairCost.meanReward]) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem b_lo : (221/100 : ℝ) < PairArea.curve 2 (21/10) 1 3 bLo := by
  apply curve_gt_of_polynomialTail_pos 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
    (by norm_num [PairCost.meanReward]) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem b_hi : PairArea.curve 2 (21/10) 1 3 bHi < 221/100 := by
  apply curve_lt_of_polynomial_neg 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry]) (by norm_num [PairCost.meanReward])
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem shift_a : (220999999999/100000000000 : ℝ) < PairArea.curve 2 (21/10) 1 3 aLo := by
  apply curve_gt_of_polynomialTail_pos 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
    (by norm_num [PairCost.meanReward]) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem shift_b : (220999999999/100000000000 : ℝ) < PairArea.curve 2 (21/10) 1 3 bHi := by
  apply curve_gt_of_polynomialTail_pos 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
    (by norm_num [PairCost.meanReward]) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem beta_lo : (221/100 : ℝ) < PairArea.curve 2 (21/10) 1 2 betaLo := by
  apply curve_gt_of_polynomialTail_pos 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
    (by norm_num [PairCost.meanReward]) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem beta_hi : PairArea.curve 2 (21/10) 1 2 betaHi < 221/100 := by
  apply curve_lt_of_polynomial_neg 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry]) (by norm_num [PairCost.meanReward])
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, polynomialValue, polynomialTailValue, rationalPart, PairCost.meanReward,
    ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem area_lo : (15084884773/5000000000:ℝ) < PairArea.bandArea 2 (21/10) 1 3 aHi bLo (221/100) := by
  have h := bandArea_bounds 40 50 (21/10) 1 3 (221/100)
    (a := aHi) (b := bLo) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry]) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry]) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
  apply lt_of_lt_of_le _ h.1
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
    thetaIntegralLower, thetaIntegralUpper, PairCost.meanReward, ThetaPolynomial.primitive,
    ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem area_hi : PairArea.bandArea 2 (21/10) 1 3 aLo bHi (220999999999/100000000000) < 1885610597/625000000 := by
  have h := bandArea_bounds 40 50 (21/10) 1 3 (220999999999/100000000000)
    (a := aLo) (b := bHi) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry]) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry]) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
  apply lt_of_le_of_lt h.2
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, areaLower, areaUpper, durationLower, durationUpper, logLower, logUpper,
    thetaIntegralLower, thetaIntegralUpper, PairCost.meanReward, ThetaPolynomial.primitive,
    ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

theorem theta_a_lo : (4589956471/10000000000:ℝ) < ThreeLevelDuration.thetaIntegral aLo := by
  have h := ThetaTaylor.primitive_le_integral_theta 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry] : (0:ℝ) ≤ aLo)
  apply lt_of_lt_of_le _ h
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

theorem theta_a_hi : ThreeLevelDuration.thetaIntegral aHi < 4589956473/10000000000 := by
  have h := ThetaTaylor.integral_theta_le_primitive_add 40
    (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry] : (0:ℝ) ≤ aHi) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
  apply lt_of_le_of_lt h
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

theorem theta_beta_lo : (4661943057/50000000:ℝ) < ThreeLevelDuration.thetaIntegral betaLo := by
  have h := ThetaTaylor.primitive_le_integral_theta 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry] : (0:ℝ) ≤ betaLo)
  apply lt_of_lt_of_le _ h
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

theorem theta_beta_hi : ThreeLevelDuration.thetaIntegral betaHi < 9323886117/100000000 := by
  have h := ThetaTaylor.integral_theta_le_primitive_add 40
    (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry] : (0:ℝ) ≤ betaHi) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
  apply lt_of_le_of_lt h
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

theorem theta_entry_lo : (10622054523/2000000000:ℝ) < ThreeLevelDuration.thetaIntegral entry := by
  have h := ThetaTaylor.primitive_le_integral_theta 40 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry] : (0:ℝ) ≤ entry)
  apply lt_of_lt_of_le _ h
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

theorem theta_entry_hi : ThreeLevelDuration.thetaIntegral entry < 26555136309/5000000000 := by
  have h := ThetaTaylor.integral_theta_le_primitive_add 40
    (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry] : (0:ℝ) ≤ entry) (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry])
  apply lt_of_le_of_lt h
  norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

theorem down_lo : (35033919441/10000000000:ℝ) < (2*aHi)⁻¹ - (2*betaLo)⁻¹ + Real.log (betaLo/aHi) := by
  have h := log_ratio_bounds 70 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry] : (0:ℝ)<aHi)
    (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry] : aHi≤betaLo)
  have hn : 35033919441/10000000000 < (2*aHi)⁻¹-(2*betaLo)⁻¹+logLower 70 aHi betaLo := by
    norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, logLower, logUpper, Finset.sum_range_succ]
  linarith [h.1,h.2]

theorem down_hi : (2*aLo)⁻¹ - (2*betaHi)⁻¹ + Real.log (betaHi/aLo) < 7006783889/2000000000 := by
  have h := log_ratio_bounds 70 (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry] : (0:ℝ)<aLo)
    (by norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry] : aLo≤betaHi)
  have hn : (2*aLo)⁻¹-(2*betaHi)⁻¹+logUpper 70 aLo betaHi < 7006783889/2000000000 := by
    norm_num [aLo, aHi, bLo, bHi, betaLo, betaHi, entry, logLower, logUpper, Finset.sum_range_succ]
  linarith [h.1,h.2]
end ItoPort.EntranceCycleData
