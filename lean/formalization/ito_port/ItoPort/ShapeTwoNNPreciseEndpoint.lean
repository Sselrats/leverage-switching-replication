import ItoPort.ShapeTwoNNEndpoint
import ItoPort.ShapeTwoNNPrecisePairs
import ItoPort.ShapeTwoNNPrecisePair23

/-!
# Exact arithmetic at the manuscript nearest-neighbour cost endpoints

The rational costs are the printed 22-place bracket. The pair-value and state
boxes are rational candidates checked against the actual gamma kernel; no
external numerical output is an assumed enclosure. The lower outer root is
at the adjacent-sum height, not the cost-dependent outer-pair value.
-/

noncomputable section
namespace ItoPort.ShapeTwoNNPreciseEndpoint
open Switching Set
open ShapeTwoResidualBounds ShapeTwoIntervalKernel ShapeTwoCurveBounds

def leftCost : ℝ := 151931444838194506869 / 2500000000000000000000
def rightCost : ℝ := 607725779352778027477 / 10000000000000000000000

def leftG12 : ℝ × ℝ := (67282068802800423531259521 / 50000000000000000000000000, 1345641376056008470625190427 / 1000000000000000000000000000)
def leftG23 : ℝ × ℝ := (227497834021598152677906851 / 200000000000000000000000000, 568744585053995381694767131 / 500000000000000000000000000)
def leftGamma : ℝ × ℝ := (32587589033001141185413994182373 / 100000000000000000000000000000000, 16293794516500570592706997843019 / 50000000000000000000000000000000)
def leftA : ℝ × ℝ := (25815935924937492892548425772217 / 50000000000000000000000000000000, 12907967962468746446274213395293 / 25000000000000000000000000000000)
def leftBeta : ℝ × ℝ := (145656127281285712167234549638131 / 100000000000000000000000000000000, 145656127281285712167234552868649 / 100000000000000000000000000000000)

def rightG12 : ℝ × ℝ := (336410344014002117656281713 / 250000000000000000000000000, 1345641376056008470625126859 / 1000000000000000000000000000)
def rightG23 : ℝ × ℝ := (227497834021598152677892887 / 200000000000000000000000000, 568744585053995381694732221 / 500000000000000000000000000)
def rightGamma : ℝ × ℝ := (16293794516500570592699498104443 / 50000000000000000000000000000000, 32587589033001141185398997712551 / 100000000000000000000000000000000)
def rightA : ℝ × ℝ := (10326374369974997157015489218843 / 20000000000000000000000000000000, 51631871849874985785077448130953 / 100000000000000000000000000000000)
def rightBeta : ℝ × ℝ := (72828063640642856083631943211463 / 50000000000000000000000000000000, 36414031820321428041815972413361 / 25000000000000000000000000000000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem left_a_curve_signs :
    PairArea.curve 2 (3 / 2) 1 3 leftA.1 < leftG12.1 + leftG23.1 - 1 ∧
    leftG12.2 + leftG23.2 - 1 < PairArea.curve 2 (3 / 2) 1 3 leftA.2 := by
  constructor
  · apply curve_lt_of_polynomial_neg 48 (by norm_num [leftA])
      (by norm_num [PairCost.meanReward, leftG12, leftG23])
    norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, leftA, leftG12, leftG23]
  · apply curve_gt_of_polynomialTail_pos 48 (by norm_num [leftA])
      (by norm_num [PairCost.meanReward, leftG12, leftG23]) (by norm_num [leftA])
    norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, leftA, leftG12, leftG23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem right_a_curve_signs :
    PairArea.curve 2 (3 / 2) 1 3 rightA.1 < rightG12.1 + rightG23.1 - 1 ∧
    rightG12.2 + rightG23.2 - 1 < PairArea.curve 2 (3 / 2) 1 3 rightA.2 := by
  constructor
  · apply curve_lt_of_polynomial_neg 48 (by norm_num [rightA])
      (by norm_num [PairCost.meanReward, rightG12, rightG23])
    norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, rightA, rightG12, rightG23]
  · apply curve_gt_of_polynomialTail_pos 48 (by norm_num [rightA])
      (by norm_num [PairCost.meanReward, rightG12, rightG23]) (by norm_num [rightA])
    norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, rightA, rightG12, rightG23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem left_couplingBoxUpper_lt :
    couplingBoxUpper 48 48 leftG12 leftG23 leftGamma leftA leftBeta < leftCost := by
  norm_num [couplingBoxUpper, leftCost, leftG12, leftG23, leftGamma, leftA, leftBeta,
    durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
    ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem right_couplingBoxLower_gt :
    rightCost < couplingBoxLower 48 48 rightG12 rightG23 rightGamma rightA rightBeta := by
  norm_num [couplingBoxLower, rightCost, rightG12, rightG23, rightGamma, rightA, rightBeta,
    durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
    ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

theorem left_a_mem_of_gains {g12 g23 : ℝ}
    (h12 : g12 ∈ Icc leftG12.1 leftG12.2) (h23 : g23 ∈ Icc leftG23.1 leftG23.2) :
    Function.invFunOn (PairArea.curve 2 (3 / 2) 1 3)
      (Ioo 0 (PairArea.peak (3 / 2) 1 3)) (g12 + g23 - 1) ∈ Icc leftA.1 leftA.2 := by
  apply ShapeTwoNNEndpoint.lower_inverse_mem_of_bracket (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [leftA]) (by norm_num [leftA]) (by norm_num [leftA, PairArea.peak])
    (gL := leftG12.1 + leftG23.1 - 1) (gU := leftG12.2 + leftG23.2 - 1)
  · exact ⟨by linarith [h12.1, h23.1], by linarith [h12.2, h23.2]⟩
  · exact left_a_curve_signs.1
  · exact left_a_curve_signs.2

theorem right_a_mem_of_gains {g12 g23 : ℝ}
    (h12 : g12 ∈ Icc rightG12.1 rightG12.2) (h23 : g23 ∈ Icc rightG23.1 rightG23.2) :
    Function.invFunOn (PairArea.curve 2 (3 / 2) 1 3)
      (Ioo 0 (PairArea.peak (3 / 2) 1 3)) (g12 + g23 - 1) ∈ Icc rightA.1 rightA.2 := by
  apply ShapeTwoNNEndpoint.lower_inverse_mem_of_bracket (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [rightA]) (by norm_num [rightA]) (by norm_num [rightA, PairArea.peak])
    (gL := rightG12.1 + rightG23.1 - 1) (gU := rightG12.2 + rightG23.2 - 1)
  · exact ⟨by linarith [h12.1, h23.1], by linarith [h12.2, h23.2]⟩
  · exact right_a_curve_signs.1
  · exact right_a_curve_signs.2

/-- The actual adjacent-branch residual is strictly negative at the manuscript lower cost.
All pair values and roots are derived from the certified actual area tests. -/
theorem residual_left_neg : CertifiedNNTransition.residual 2 (3 / 2) leftCost < 0 := by
  have h12 := ShapeTwoNNPrecisePairs.pair12_left leftCost ⟨le_rfl, le_rfl⟩
  have h23 := ShapeTwoNNPrecisePair23.pair23_left leftCost ⟨le_rfl, le_rfl⟩
  let g12 := PairPremiumRegularity.value 2 leftCost 1 2 (3 / 2)
  let g23 := PairPremiumRegularity.value 2 leftCost 2 3 (3 / 2)
  have hv12 : g12 ∈ Icc leftG12.1 leftG12.2 := h12.2.1
  have hv23 : g23 ∈ Icc leftG23.1 leftG23.2 := h23.2.1
  have hgain : CertifiedNNTransition.gain 2 (3 / 2) leftCost = g12 + g23 - 1 := by
    dsimp [CertifiedNNTransition.gain, CertifiedNNTransition.auxiliary,
      CertifiedNNTransition.pairValue, g12, g23]
    norm_num [PairCost.meanReward]
    ring
  have hk : CertifiedNNTransition.auxiliary 2 (3 / 2) leftCost = g23 - 1 := by
    norm_num [CertifiedNNTransition.auxiliary, CertifiedNNTransition.pairValue,
      PairCost.meanReward, g23]
  have hg : CertifiedNNTransition.gamma 2 (3 / 2) leftCost ∈
      Icc leftGamma.1 leftGamma.2 := h23.2.2.1
  have hb : CertifiedNNTransition.beta 2 (3 / 2) leftCost ∈
      Icc leftBeta.1 leftBeta.2 := h12.2.2.2
  have ha : CertifiedNNTransition.a 2 (3 / 2) leftCost ∈ Icc leftA.1 leftA.2 := by
    unfold CertifiedNNTransition.a CertifiedNNTransition.lowerAtLevel
    rw [hgain]
    exact left_a_mem_of_gains hv12 hv23
  have hQ := coupling_box_bounds 48 48 hv12 hv23 hg ha hb
    (by norm_num [leftG12]) (by norm_num [leftG23]) (by norm_num [leftGamma])
    (by norm_num [leftGamma, leftA]) (by norm_num [leftA, leftBeta])
    (by norm_num [leftBeta])
  unfold CertifiedNNTransition.residual
  apply sub_neg.mpr
  rw [hgain, hk]
  exact hQ.2.trans_lt left_couplingBoxUpper_lt

/-- The actual adjacent-branch residual is strictly positive at the manuscript upper cost.
No numerical pair value, root enclosure, or residual sign is an input. -/
theorem residual_right_pos : 0 < CertifiedNNTransition.residual 2 (3 / 2) rightCost := by
  have h12 := ShapeTwoNNPrecisePairs.pair12_right rightCost ⟨le_rfl, le_rfl⟩
  have h23 := ShapeTwoNNPrecisePair23.pair23_right rightCost ⟨le_rfl, le_rfl⟩
  let g12 := PairPremiumRegularity.value 2 rightCost 1 2 (3 / 2)
  let g23 := PairPremiumRegularity.value 2 rightCost 2 3 (3 / 2)
  have hv12 : g12 ∈ Icc rightG12.1 rightG12.2 := h12.2.1
  have hv23 : g23 ∈ Icc rightG23.1 rightG23.2 := h23.2.1
  have hgain : CertifiedNNTransition.gain 2 (3 / 2) rightCost = g12 + g23 - 1 := by
    dsimp [CertifiedNNTransition.gain, CertifiedNNTransition.auxiliary,
      CertifiedNNTransition.pairValue, g12, g23]
    norm_num [PairCost.meanReward]
    ring
  have hk : CertifiedNNTransition.auxiliary 2 (3 / 2) rightCost = g23 - 1 := by
    norm_num [CertifiedNNTransition.auxiliary, CertifiedNNTransition.pairValue,
      PairCost.meanReward, g23]
  have hg : CertifiedNNTransition.gamma 2 (3 / 2) rightCost ∈
      Icc rightGamma.1 rightGamma.2 := h23.2.2.1
  have hb : CertifiedNNTransition.beta 2 (3 / 2) rightCost ∈
      Icc rightBeta.1 rightBeta.2 := h12.2.2.2
  have ha : CertifiedNNTransition.a 2 (3 / 2) rightCost ∈ Icc rightA.1 rightA.2 := by
    unfold CertifiedNNTransition.a CertifiedNNTransition.lowerAtLevel
    rw [hgain]
    exact right_a_mem_of_gains hv12 hv23
  have hQ := coupling_box_bounds 48 48 hv12 hv23 hg ha hb
    (by norm_num [rightG12]) (by norm_num [rightG23]) (by norm_num [rightGamma])
    (by norm_num [rightGamma, rightA]) (by norm_num [rightA, rightBeta])
    (by norm_num [rightBeta])
  unfold CertifiedNNTransition.residual
  apply sub_pos.mpr
  rw [hgain, hk]
  exact right_couplingBoxLower_gt.trans_le hQ.1

end ItoPort.ShapeTwoNNPreciseEndpoint
