import ItoPort.CertifiedPairBrackets
import ItoPort.ShapeTwoCurveBounds
import ItoPort.ShapeTwoIntervalKernel

/-!
# Certified actual pair-23 values near the shape-two NN transition

At F=2, eta=3/2 and levels 2,3, finite rational Taylor/logarithm
calculations enclose the actual pair value and canonical roots on the
whole cost interval [0.0607,0.0608], and more tightly at both endpoints.
All inequalities are checked by `norm_num`; floating-point candidates
are not proof premises. No NN residual sign is asserted in this file.
-/

noncomputable section
namespace ItoPort.ShapeTwoPair23Certificate
open Switching Set
open ShapeTwoCurveBounds ShapeTwoIntervalKernel

private theorem certificate
    {cL cU gL gU g0 uL uU wL wU a0 b0 : ℝ}
    (hcL : 0 < cL) (hgL : 1 < gL) (hgLU : gL ≤ gU) (hg0 : g0 ≤ gU)
    (hgeo : 0 < uL ∧ uL ≤ uU ∧ uU ≤ 3 / 5 ∧ 3 / 5 ≤ wL ∧ wL ≤ wU ∧
      0 < a0 ∧ a0 ≤ 3 / 5 ∧ 3 / 5 ≤ b0)
    (hroots : PairArea.curve 2 (3 / 2) 2 3 uL < gL ∧
      gU < PairArea.curve 2 (3 / 2) 2 3 uU ∧
      gU < PairArea.curve 2 (3 / 2) 2 3 wL ∧
      PairArea.curve 2 (3 / 2) 2 3 wU < gL)
    (houter : g0 < PairArea.curve 2 (3 / 2) 2 3 a0 ∧
      PairArea.curve 2 (3 / 2) 2 3 a0 < gU ∧
      g0 < PairArea.curve 2 (3 / 2) 2 3 b0 ∧
      PairArea.curve 2 (3 / 2) 2 3 b0 < gU)
    (hbandL : 2 * cU ≤ PairArea.bandArea 2 (3 / 2) 2 3 uL wU gL)
    (hbandU : PairArea.bandArea 2 (3 / 2) 2 3 a0 b0 g0 ≤ 2 * cL) :
    ∀ cost ∈ Icc cL cU, PairPremiumRegularity.Active 2 cost 2 3 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 2 3 (3 / 2) ∈ Icc gL gU ∧
      PairPremiumRegularity.lower 2 cost 2 3 (3 / 2) ∈ Icc uL uU ∧
      PairPremiumRegularity.upper 2 cost 2 3 (3 / 2) ∈ Icc wL wU := by
  rcases hgeo with ⟨huL, huLU, huUp, hpwL, hwLU, ha0, ha0p, hpb0⟩
  have hp : PairArea.peak (3 / 2) 2 3 = (3 / 5 : ℝ) := by norm_num [PairArea.peak]
  have hg : max (PairCost.meanReward (3 / 2) 2) (PairCost.meanReward (3 / 2) 3) < gL := by
    norm_num [PairCost.meanReward]
    exact hgL
  have hgp := hroots.2.1.trans_le (PairArea.curve_le_peak
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (2 : ℝ) < 3) (by norm_num : (0 : ℝ) < (2 + 3) / 2)
    (huL.le.trans huLU))
  have hL := hbandL.trans (CertifiedPairBrackets.bandArea_le_area
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg huL
    (huLU.trans (huUp.trans (hpwL.trans hwLU))))
  have hU := (CertifiedPairBrackets.area_le_bandArea
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha0
    (by rwa [hp]) (by rwa [hp]) hg0 houter.1.le houter.2.1.le
    houter.2.2.1.le houter.2.2.2.le).trans hbandU
  apply CertifiedPairBrackets.value_and_roots_on_cost_interval
    (by norm_num) (by norm_num) hcL (by norm_num) (by norm_num) hg hgLU hgp hL hU
  · exact ⟨huL.le, hp.symm ▸ huLU.trans huUp⟩
  · exact ⟨huL.le.trans huLU, hp.symm ▸ huUp⟩
  · rwa [hp]
  · rw [hp]; exact hpwL.trans hwLU
  · exact hroots.1.le
  · exact hroots.2.1.le
  · exact hroots.2.2.1.le
  · exact hroots.2.2.2.le

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem pair23_tube_signs :
    PairArea.curve 2 (3 / 2) 2 3 (814533 / 2500000) < (56873 / 50000) ∧
    (22751 / 20000) < PairArea.curve 2 (3 / 2) 2 3 (1630033 / 5000000) ∧
    (22751 / 20000) < PairArea.curve 2 (3 / 2) 2 3 (8880547 / 10000000) ∧
    PairArea.curve 2 (3 / 2) 2 3 (71061 / 80000) < (56873 / 50000) ∧
    (1137549 / 1000000) < PairArea.curve 2 (3 / 2) 2 3 (652013 / 2000000) ∧
    PairArea.curve 2 (3 / 2) 2 3 (652013 / 2000000) < (22751 / 20000) ∧
    (1137549 / 1000000) < PairArea.curve 2 (3 / 2) 2 3 (2220137 / 2500000) ∧
    PairArea.curve 2 (3 / 2) 2 3 (2220137 / 2500000) < (22751 / 20000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem pair23_tube_areas :
    2 * ((38 / 625) : ℝ) ≤ PairArea.bandArea 2 (3 / 2) 2 3 (814533 / 2500000) (71061 / 80000) (56873 / 50000) ∧
    PairArea.bandArea 2 (3 / 2) 2 3 (652013 / 2000000) (2220137 / 2500000) (1137549 / 1000000) ≤ 2 * (607 / 10000) := by
  have hL := (bandArea_bounds 24 24 (3 / 2) 2 3 (56873 / 50000)
    (a := (814533 / 2500000)) (b := (71061 / 80000)) (by norm_num) (by norm_num) (by norm_num)).1
  have hU := (bandArea_bounds 24 24 (3 / 2) 2 3 (1137549 / 1000000)
    (a := (652013 / 2000000)) (b := (2220137 / 2500000)) (by norm_num) (by norm_num) (by norm_num)).2
  constructor
  · apply le_trans _ hL
    norm_num [areaLower, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  · apply le_trans hU
    norm_num [areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

/-- Actual pair-23 activity, value, and canonical-root enclosures for pair23_tube. -/
theorem pair23_tube :
    ∀ cost ∈ Icc ((607 / 10000) : ℝ) (38 / 625), PairPremiumRegularity.Active 2 cost 2 3 (3 / 2) ∧
      PairPremiumRegularity.value 2 cost 2 3 (3 / 2) ∈ Icc (56873 / 50000) (22751 / 20000) ∧
      PairPremiumRegularity.lower 2 cost 2 3 (3 / 2) ∈ Icc (814533 / 2500000) (1630033 / 5000000) ∧
      PairPremiumRegularity.upper 2 cost 2 3 (3 / 2) ∈ Icc (8880547 / 10000000) (71061 / 80000) := by
  rcases pair23_tube_signs with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h := certificate
    (cL := (607 / 10000))
    (cU := (38 / 625))
    (gL := (56873 / 50000))
    (gU := (22751 / 20000))
    (g0 := (1137549 / 1000000))
    (uL := (814533 / 2500000))
    (uU := (1630033 / 5000000))
    (wL := (8880547 / 10000000))
    (wU := (71061 / 80000))
    (a0 := (652013 / 2000000))
    (b0 := (2220137 / 2500000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨h1, h2, h3, h4⟩ ⟨h5, h6, h7, h8⟩ pair23_tube_areas.1 pair23_tube_areas.2
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem pair23_left_signs :
    PairArea.curve 2 (3 / 2) 2 3 (407480829 / 1250000000) < (5687699 / 5000000) ∧
    (11375399 / 10000000) < PairArea.curve 2 (3 / 2) 2 3 (3259848781 / 10000000000) ∧
    (11375399 / 10000000) < PairArea.curve 2 (3 / 2) 2 3 (4440390241 / 5000000000) ∧
    PairArea.curve 2 (3 / 2) 2 3 (1110097849 / 1250000000) < (5687699 / 5000000) ∧
    (1137539899 / 1000000000) < PairArea.curve 2 (3 / 2) 2 3 (162992439 / 500000000) ∧
    PairArea.curve 2 (3 / 2) 2 3 (162992439 / 500000000) < (11375399 / 10000000) ∧
    (1137539899 / 1000000000) < PairArea.curve 2 (3 / 2) 2 3 (8880780483 / 10000000000) ∧
    PairArea.curve 2 (3 / 2) 2 3 (8880780483 / 10000000000) < (11375399 / 10000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem pair23_left_areas :
    2 * ((607 / 10000) : ℝ) ≤ PairArea.bandArea 2 (3 / 2) 2 3 (407480829 / 1250000000) (1110097849 / 1250000000) (5687699 / 5000000) ∧
    PairArea.bandArea 2 (3 / 2) 2 3 (162992439 / 500000000) (8880780483 / 10000000000) (1137539899 / 1000000000) ≤ 2 * (607 / 10000) := by
  have hL := (bandArea_bounds 24 24 (3 / 2) 2 3 (5687699 / 5000000)
    (a := (407480829 / 1250000000)) (b := (1110097849 / 1250000000)) (by norm_num) (by norm_num) (by norm_num)).1
  have hU := (bandArea_bounds 24 24 (3 / 2) 2 3 (1137539899 / 1000000000)
    (a := (162992439 / 500000000)) (b := (8880780483 / 10000000000)) (by norm_num) (by norm_num) (by norm_num)).2
  constructor
  · apply le_trans _ hL
    norm_num [areaLower, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  · apply le_trans hU
    norm_num [areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

/-- Actual pair-23 activity, value, and canonical-root enclosures for pair23_left. -/
theorem pair23_left :
    PairPremiumRegularity.Active 2 (607 / 10000) 2 3 (3 / 2) ∧
      PairPremiumRegularity.value 2 (607 / 10000) 2 3 (3 / 2) ∈ Icc (5687699 / 5000000) (11375399 / 10000000) ∧
      PairPremiumRegularity.lower 2 (607 / 10000) 2 3 (3 / 2) ∈ Icc (407480829 / 1250000000) (3259848781 / 10000000000) ∧
      PairPremiumRegularity.upper 2 (607 / 10000) 2 3 (3 / 2) ∈ Icc (4440390241 / 5000000000) (1110097849 / 1250000000) := by
  rcases pair23_left_signs with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h := certificate
    (cL := (607 / 10000))
    (cU := (607 / 10000))
    (gL := (5687699 / 5000000))
    (gU := (11375399 / 10000000))
    (g0 := (1137539899 / 1000000000))
    (uL := (407480829 / 1250000000))
    (uU := (3259848781 / 10000000000))
    (wL := (4440390241 / 5000000000))
    (wU := (1110097849 / 1250000000))
    (a0 := (162992439 / 500000000))
    (b0 := (8880780483 / 10000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨h1, h2, h3, h4⟩ ⟨h5, h6, h7, h8⟩ pair23_left_areas.1 pair23_left_areas.2
  exact h (607 / 10000) (by norm_num)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem pair23_right_signs :
    PairArea.curve 2 (3 / 2) 2 3 (3258347133 / 10000000000) < (113747 / 100000) ∧
    (11374701 / 10000000) < PairArea.curve 2 (3 / 2) 2 3 (1629174641 / 5000000000) ∧
    (11374701 / 10000000) < PairArea.curve 2 (3 / 2) 2 3 (2220597947 / 2500000000) ∧
    PairArea.curve 2 (3 / 2) 2 3 (8882394097 / 10000000000) < (113747 / 100000) ∧
    (1137470099 / 1000000000) < PairArea.curve 2 (3 / 2) 2 3 (3258349281 / 10000000000) ∧
    PairArea.curve 2 (3 / 2) 2 3 (3258349281 / 10000000000) < (11374701 / 10000000) ∧
    (1137470099 / 1000000000) < PairArea.curve 2 (3 / 2) 2 3 (8882391789 / 10000000000) ∧
    PairArea.curve 2 (3 / 2) 2 3 (8882391789 / 10000000000) < (11374701 / 10000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem pair23_right_areas :
    2 * ((38 / 625) : ℝ) ≤ PairArea.bandArea 2 (3 / 2) 2 3 (3258347133 / 10000000000) (8882394097 / 10000000000) (113747 / 100000) ∧
    PairArea.bandArea 2 (3 / 2) 2 3 (3258349281 / 10000000000) (8882391789 / 10000000000) (1137470099 / 1000000000) ≤ 2 * (38 / 625) := by
  have hL := (bandArea_bounds 24 24 (3 / 2) 2 3 (113747 / 100000)
    (a := (3258347133 / 10000000000)) (b := (8882394097 / 10000000000)) (by norm_num) (by norm_num) (by norm_num)).1
  have hU := (bandArea_bounds 24 24 (3 / 2) 2 3 (1137470099 / 1000000000)
    (a := (3258349281 / 10000000000)) (b := (8882391789 / 10000000000)) (by norm_num) (by norm_num) (by norm_num)).2
  constructor
  · apply le_trans _ hL
    norm_num [areaLower, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  · apply le_trans hU
    norm_num [areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

/-- Actual pair-23 activity, value, and canonical-root enclosures for pair23_right. -/
theorem pair23_right :
    PairPremiumRegularity.Active 2 (38 / 625) 2 3 (3 / 2) ∧
      PairPremiumRegularity.value 2 (38 / 625) 2 3 (3 / 2) ∈ Icc (113747 / 100000) (11374701 / 10000000) ∧
      PairPremiumRegularity.lower 2 (38 / 625) 2 3 (3 / 2) ∈ Icc (3258347133 / 10000000000) (1629174641 / 5000000000) ∧
      PairPremiumRegularity.upper 2 (38 / 625) 2 3 (3 / 2) ∈ Icc (2220597947 / 2500000000) (8882394097 / 10000000000) := by
  rcases pair23_right_signs with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h := certificate
    (cL := (38 / 625))
    (cU := (38 / 625))
    (gL := (113747 / 100000))
    (gU := (11374701 / 10000000))
    (g0 := (1137470099 / 1000000000))
    (uL := (3258347133 / 10000000000))
    (uU := (1629174641 / 5000000000))
    (wL := (2220597947 / 2500000000))
    (wU := (8882394097 / 10000000000))
    (a0 := (3258349281 / 10000000000))
    (b0 := (8882391789 / 10000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨h1, h2, h3, h4⟩ ⟨h5, h6, h7, h8⟩ pair23_right_areas.1 pair23_right_areas.2
  exact h (38 / 625) (by norm_num)

end ItoPort.ShapeTwoPair23Certificate
