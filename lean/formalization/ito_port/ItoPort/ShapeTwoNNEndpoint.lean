import ItoPort.ShapeTwoResidualBounds
import ItoPort.ShapeTwoCurveBounds
import ItoPort.ShapeTwoPairCertificate
import ItoPort.ShapeTwoPair23Certificate
import ItoPort.CertifiedNNTransition

/-!
# Actual nearest-neighbour residual signs at 0.0607 and 0.0608

The numerical expressions are evaluated with exact rational arithmetic and
the proved shape-two kernel bounds. The outer root used here is the root at
the adjacent-sum height, not the optimal outer-pair root at the same cost.
-/

noncomputable section
namespace ItoPort.ShapeTwoNNEndpoint
open Switching Set
open ShapeTwoResidualBounds ShapeTwoIntervalKernel ShapeTwoCurveBounds

def leftG12 : ℝ × ℝ := (21531 / 16000, 3364219 / 2500000)
def leftG23 : ℝ × ℝ := (5687699 / 5000000, 11375399 / 10000000)
def leftGamma : ℝ × ℝ := (407480829 / 1250000000, 3259848781 / 10000000000)
def leftA : ℝ × ℝ := (2582297601 / 5000000000, 2582299057 / 5000000000)
def leftBeta : ℝ × ℝ := (7281739641 / 5000000000, 14563483899 / 10000000000)

def rightG12 : ℝ × ℝ := (13456239 / 10000000, 168203 / 125000)
def rightG23 : ℝ × ℝ := (113747 / 100000, 11374701 / 10000000)
def rightGamma : ℝ × ℝ := (3258347133 / 10000000000, 1629174641 / 5000000000)
def rightA : ℝ × ℝ := (5162654113 / 10000000000, 5162657023 / 10000000000)
def rightBeta : ℝ × ℝ := (14566414609 / 10000000000, 1820802403 / 1250000000)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem left_a_curve_signs :
    PairArea.curve 2 (3 / 2) 1 3 leftA.1 < leftG12.1 + leftG23.1 - 1 ∧
    leftG12.2 + leftG23.2 - 1 < PairArea.curve 2 (3 / 2) 1 3 leftA.2 := by
  constructor
  · apply curve_lt_of_polynomial_neg 20 (by norm_num [leftA])
      (by norm_num [PairCost.meanReward, leftG12, leftG23])
    norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, leftA, leftG12, leftG23]
  · apply curve_gt_of_polynomialTail_pos 20 (by norm_num [leftA])
      (by norm_num [PairCost.meanReward, leftG12, leftG23]) (by norm_num [leftA])
    norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, leftA, leftG12, leftG23]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem right_a_curve_signs :
    PairArea.curve 2 (3 / 2) 1 3 rightA.1 < rightG12.1 + rightG23.1 - 1 ∧
    rightG12.2 + rightG23.2 - 1 < PairArea.curve 2 (3 / 2) 1 3 rightA.2 := by
  constructor
  · apply curve_lt_of_polynomial_neg 20 (by norm_num [rightA])
      (by norm_num [PairCost.meanReward, rightG12, rightG23])
    norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, rightA, rightG12, rightG23]
  · apply curve_gt_of_polynomialTail_pos 20 (by norm_num [rightA])
      (by norm_num [PairCost.meanReward, rightG12, rightG23]) (by norm_num [rightA])
    norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ, rightA, rightG12, rightG23]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem left_couplingBoxUpper_lt :
    couplingBoxUpper 20 20 leftG12 leftG23 leftGamma leftA leftBeta < 607 / 10000 := by
  norm_num [couplingBoxUpper, leftG12, leftG23, leftGamma, leftA, leftBeta,
    durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
    ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem right_couplingBoxLower_gt :
    (38 / 625 : ℝ) < couplingBoxLower 20 20 rightG12 rightG23 rightGamma rightA rightBeta := by
  norm_num [couplingBoxLower, rightG12, rightG23, rightGamma, rightA, rightBeta,
    durationLower, durationUpper, logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
    ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial_succ]

/-- Identifying the actual inverse root only requires a finite sign bracket
strictly inside the increasing branch. -/
theorem lower_inverse_mem_of_bracket {eta i j g gL gU aL aU : ℝ}
    (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (haL : 0 < aL) (haLU : aL < aU) (haU : aU < PairArea.peak eta i j)
    (hg : g ∈ Icc gL gU) (hl : PairArea.curve 2 eta i j aL < gL)
    (hu : gU < PairArea.curve 2 eta i j aU) :
    Function.invFunOn (PairArea.curve 2 eta i j) (Ioo 0 (PairArea.peak eta i j)) g ∈
      Icc aL aU := by
  obtain ⟨a, ha, he⟩ := exists_root_of_upcrossing haLU (hl.trans_le hg.1) (hg.2.trans_lt hu)
  have hin : a ∈ Ioo 0 (PairArea.peak eta i j) :=
    ⟨haL.trans ha.1, ha.2.trans haU⟩
  have hm := ((PairArea.curve_strictMonoOn (by norm_num : (1 : ℝ) < 2)
    heta hij hm).mono Ioo_subset_Icc_self).injOn.leftInvOn_invFunOn hin
  rw [he] at hm
  rw [hm]
  exact ⟨ha.1.le, ha.2.le⟩

theorem left_a_mem_of_gains {g12 g23 : ℝ}
    (h12 : g12 ∈ Icc leftG12.1 leftG12.2) (h23 : g23 ∈ Icc leftG23.1 leftG23.2) :
    Function.invFunOn (PairArea.curve 2 (3 / 2) 1 3)
      (Ioo 0 (PairArea.peak (3 / 2) 1 3)) (g12 + g23 - 1) ∈ Icc leftA.1 leftA.2 := by
  apply lower_inverse_mem_of_bracket (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [leftA]) (by norm_num [leftA]) (by norm_num [leftA, PairArea.peak])
    (gL := leftG12.1 + leftG23.1 - 1) (gU := leftG12.2 + leftG23.2 - 1)
  · exact ⟨by linarith [h12.1, h23.1], by linarith [h12.2, h23.2]⟩
  · exact left_a_curve_signs.1
  · exact left_a_curve_signs.2

theorem right_a_mem_of_gains {g12 g23 : ℝ}
    (h12 : g12 ∈ Icc rightG12.1 rightG12.2) (h23 : g23 ∈ Icc rightG23.1 rightG23.2) :
    Function.invFunOn (PairArea.curve 2 (3 / 2) 1 3)
      (Ioo 0 (PairArea.peak (3 / 2) 1 3)) (g12 + g23 - 1) ∈ Icc rightA.1 rightA.2 := by
  apply lower_inverse_mem_of_bracket (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [rightA]) (by norm_num [rightA]) (by norm_num [rightA, PairArea.peak])
    (gL := rightG12.1 + rightG23.1 - 1) (gU := rightG12.2 + rightG23.2 - 1)
  · exact ⟨by linarith [h12.1, h23.1], by linarith [h12.2, h23.2]⟩
  · exact right_a_curve_signs.1
  · exact right_a_curve_signs.2

/-- The actual adjacent-branch residual is strictly negative at 0.0607.
All pair values and roots are derived from the certified actual area tests. -/
theorem residual_left_neg : CertifiedNNTransition.residual 2 (3 / 2) (607 / 10000) < 0 := by
  have h12 := ShapeTwoPairCertificate.pair12_left (607 / 10000) ⟨le_rfl, le_rfl⟩
  have h23 := ShapeTwoPair23Certificate.pair23_left
  let g12 := PairPremiumRegularity.value 2 (607 / 10000) 1 2 (3 / 2)
  let g23 := PairPremiumRegularity.value 2 (607 / 10000) 2 3 (3 / 2)
  have hv12 : g12 ∈ Icc leftG12.1 leftG12.2 := h12.2.1
  have hv23 : g23 ∈ Icc leftG23.1 leftG23.2 := h23.2.1
  have hgain : CertifiedNNTransition.gain 2 (3 / 2) (607 / 10000) = g12 + g23 - 1 := by
    dsimp [CertifiedNNTransition.gain, CertifiedNNTransition.auxiliary,
      CertifiedNNTransition.pairValue, g12, g23]
    norm_num [PairCost.meanReward]
    ring
  have hk : CertifiedNNTransition.auxiliary 2 (3 / 2) (607 / 10000) = g23 - 1 := by
    norm_num [CertifiedNNTransition.auxiliary, CertifiedNNTransition.pairValue,
      PairCost.meanReward, g23]
  have hg : CertifiedNNTransition.gamma 2 (3 / 2) (607 / 10000) ∈
      Icc leftGamma.1 leftGamma.2 := h23.2.2.1
  have hb : CertifiedNNTransition.beta 2 (3 / 2) (607 / 10000) ∈
      Icc leftBeta.1 leftBeta.2 := h12.2.2.2
  have ha : CertifiedNNTransition.a 2 (3 / 2) (607 / 10000) ∈ Icc leftA.1 leftA.2 := by
    unfold CertifiedNNTransition.a CertifiedNNTransition.lowerAtLevel
    rw [hgain]
    exact left_a_mem_of_gains hv12 hv23
  have hQ := coupling_box_bounds 20 20 hv12 hv23 hg ha hb
    (by norm_num [leftG12]) (by norm_num [leftG23]) (by norm_num [leftGamma])
    (by norm_num [leftGamma, leftA]) (by norm_num [leftA, leftBeta])
    (by norm_num [leftBeta])
  unfold CertifiedNNTransition.residual
  apply sub_neg.mpr
  rw [hgain, hk]
  exact hQ.2.trans_lt left_couplingBoxUpper_lt

/-- The actual adjacent-branch residual is strictly positive at 0.0608.
No numerical pair value, root enclosure, or residual sign is an input. -/
theorem residual_right_pos : 0 < CertifiedNNTransition.residual 2 (3 / 2) (38 / 625) := by
  have h12 := ShapeTwoPairCertificate.pair12_right (38 / 625) ⟨le_rfl, le_rfl⟩
  have h23 := ShapeTwoPair23Certificate.pair23_right
  let g12 := PairPremiumRegularity.value 2 (38 / 625) 1 2 (3 / 2)
  let g23 := PairPremiumRegularity.value 2 (38 / 625) 2 3 (3 / 2)
  have hv12 : g12 ∈ Icc rightG12.1 rightG12.2 := h12.2.1
  have hv23 : g23 ∈ Icc rightG23.1 rightG23.2 := h23.2.1
  have hgain : CertifiedNNTransition.gain 2 (3 / 2) (38 / 625) = g12 + g23 - 1 := by
    dsimp [CertifiedNNTransition.gain, CertifiedNNTransition.auxiliary,
      CertifiedNNTransition.pairValue, g12, g23]
    norm_num [PairCost.meanReward]
    ring
  have hk : CertifiedNNTransition.auxiliary 2 (3 / 2) (38 / 625) = g23 - 1 := by
    norm_num [CertifiedNNTransition.auxiliary, CertifiedNNTransition.pairValue,
      PairCost.meanReward, g23]
  have hg : CertifiedNNTransition.gamma 2 (3 / 2) (38 / 625) ∈
      Icc rightGamma.1 rightGamma.2 := h23.2.2.1
  have hb : CertifiedNNTransition.beta 2 (3 / 2) (38 / 625) ∈
      Icc rightBeta.1 rightBeta.2 := h12.2.2.2
  have ha : CertifiedNNTransition.a 2 (3 / 2) (38 / 625) ∈ Icc rightA.1 rightA.2 := by
    unfold CertifiedNNTransition.a CertifiedNNTransition.lowerAtLevel
    rw [hgain]
    exact right_a_mem_of_gains hv12 hv23
  have hQ := coupling_box_bounds 20 20 hv12 hv23 hg ha hb
    (by norm_num [rightG12]) (by norm_num [rightG23]) (by norm_num [rightGamma])
    (by norm_num [rightGamma, rightA]) (by norm_num [rightA, rightBeta])
    (by norm_num [rightBeta])
  unfold CertifiedNNTransition.residual
  apply sub_pos.mpr
  rw [hgain, hk]
  exact right_couplingBoxLower_gt.trans_le hQ.1

end ItoPort.ShapeTwoNNEndpoint
