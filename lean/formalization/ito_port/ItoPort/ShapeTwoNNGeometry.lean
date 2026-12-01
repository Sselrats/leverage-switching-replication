import ItoPort.ShapeTwoPairCertificate
import ItoPort.ShapeTwoPair23Certificate
import ItoPort.ShapeTwoResidualBounds
import ItoPort.CertifiedNNTransition

/-!
# Certified actual adjacent-branch geometry near the shape-two transition

All boxes enclose the literal optimal pair values and canonical roots. The
outer roots here are evaluated at the adjacent sum, not at the optimal
outer-pair value. Finite Taylor/logarithm bounds prove the positive cost
slope on the complete closed interval [0.0607,0.0608].
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace ItoPort.ShapeTwoNNGeometry
open Switching Set CertifiedNNTransition ShapeTwoIntervalKernel

private theorem outer_signs :
    PairArea.curve 2 (3/2) 1 3 (5162/10000) < 37077/25000 ∧
    (5933/4000 : ℝ) < PairArea.curve 2 (3/2) 1 3 (5165/10000) ∧
    (5933/4000 : ℝ) < PairArea.curve 2 (3/2) 1 3 (10098/10000) ∧
    PairArea.curve 2 (3/2) 1 3 (10103/10000) < 37077/25000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ShapeTwoCurveBounds.curve_lt_of_polynomial_neg 20 (by norm_num) (by norm_num [PairCost.meanReward])
    norm_num [ShapeTwoCurveBounds.polynomialValue, ShapeTwoCurveBounds.rationalPart,
      PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply ShapeTwoCurveBounds.curve_gt_of_polynomialTail_pos 20 (by norm_num) (by norm_num [PairCost.meanReward]) (by norm_num)
    norm_num [ShapeTwoCurveBounds.polynomialTailValue, ShapeTwoCurveBounds.polynomialValue,
      ShapeTwoCurveBounds.rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply ShapeTwoCurveBounds.curve_gt_of_polynomialTail_pos 20 (by norm_num) (by norm_num [PairCost.meanReward]) (by norm_num)
    norm_num [ShapeTwoCurveBounds.polynomialTailValue, ShapeTwoCurveBounds.polynomialValue,
      ShapeTwoCurveBounds.rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply ShapeTwoCurveBounds.curve_lt_of_polynomial_neg 20 (by norm_num) (by norm_num [PairCost.meanReward])
    norm_num [ShapeTwoCurveBounds.polynomialValue, ShapeTwoCurveBounds.rationalPart,
      PairCost.meanReward, ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

theorem outer_boxes {g : ℝ} (hg : g ∈ Icc (37077/25000) (5933/4000)) :
    lowerAtLevel 2 (3/2) 1 3 g ∈ Icc (5162/10000) (5165/10000) ∧
    upperAtLevel 2 (3/2) 1 3 g ∈ Icc (10098/10000) (10103/10000) ∧
    PairArea.curve 2 (3/2) 1 3 (lowerAtLevel 2 (3/2) 1 3 g) = g ∧
    PairArea.curve 2 (3/2) 1 3 (upperAtLevel 2 (3/2) 1 3 g) = g := by
  obtain ⟨l, hl, heL⟩ := ShapeTwoCurveBounds.exists_root_of_upcrossing (by norm_num : (5162/10000:ℝ) < 5165/10000)
    (outer_signs.1.trans_le hg.1) (hg.2.trans_lt outer_signs.2.1)
  obtain ⟨r, hr, heR⟩ := ShapeTwoCurveBounds.exists_root_of_downcrossing (by norm_num : (10098/10000:ℝ) < 10103/10000)
    (hg.2.trans_lt outer_signs.2.2.1) (outer_signs.2.2.2.trans_le hg.1)
  have hlEq := lowerAtLevel_eq_of_root (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<3/2)
    (by norm_num : (1:ℝ)<3) (by norm_num : (0:ℝ)<(1+3)/2)
    (by linarith [hl.1] : 0<l) (by norm_num [PairArea.peak]; linarith [hl.2] : l<PairArea.peak (3/2) 1 3) heL
  have hrEq := upperAtLevel_eq_of_root (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<3/2)
    (by norm_num : (1:ℝ)<3) (by norm_num : (0:ℝ)<(1+3)/2)
    (by norm_num [PairArea.peak]; linarith [hr.1] : PairArea.peak (3/2) 1 3<r) heR
  rw [hlEq, hrEq]
  exact ⟨⟨hl.1.le,hl.2.le⟩,⟨hr.1.le,hr.2.le⟩,heL,heR⟩

/-- Coarse rational boxes, proved for every cost in the entire interval. -/
structure Boxes (c : ℝ) : Prop where
  active12 : PairPremiumRegularity.Active 2 c 1 2 (3/2)
  active23 : PairPremiumRegularity.Active 2 c 2 3 (3/2)
  gain12 : pairValue 2 (3/2) 1 2 c ∈ Icc (67281/50000) (13457/10000)
  gain23 : pairValue 2 (3/2) 2 3 c ∈ Icc (56873/50000) (22751/20000)
  gamma : gamma 2 (3/2) c ∈ Icc (3258/10000) (3261/10000)
  a : a 2 (3/2) c ∈ Icc (5162/10000) (5165/10000)
  u : u 2 (3/2) c ∈ Icc (6505/10000) (6508/10000)
  zeta : zeta 2 (3/2) c ∈ Icc (888/1000) (8883/10000)
  b : b 2 (3/2) c ∈ Icc (10098/10000) (10103/10000)
  beta : beta 2 (3/2) c ∈ Icc (14562/10000) (14567/10000)
  a_root : PairArea.curve 2 (3/2) 1 3 (CertifiedNNTransition.a 2 (3/2) c) = gain 2 (3/2) c
  b_root : PairArea.curve 2 (3/2) 1 3 (CertifiedNNTransition.b 2 (3/2) c) = gain 2 (3/2) c

theorem actual_boxes {c : ℝ} (hc : c ∈ Icc (607/10000) (38/625)) : Boxes c := by
  obtain ⟨ha12,hv12,hu,hβ⟩ := ShapeTwoPairCertificate.pair12_tube c hc
  obtain ⟨ha23,hv23,hγ,hζ⟩ := ShapeTwoPair23Certificate.pair23_tube c hc
  have hg : gain 2 (3/2) c ∈ Icc (37077/25000) (5933/4000) := by
    dsimp [gain,auxiliary,pairValue,PairCost.meanReward]
    constructor <;> linarith [hv12.1,hv12.2,hv23.1,hv23.2]
  obtain ⟨ha,hb,har,hbr⟩ := outer_boxes hg
  refine ⟨ha12,ha23,hv12,hv23,?_,ha,?_,?_,hb,?_,har,hbr⟩
  · change PairPremiumRegularity.lower 2 c 2 3 (3/2) ∈ _
    constructor <;> linarith [hγ.1,hγ.2]
  · change PairPremiumRegularity.lower 2 c 1 2 (3/2) ∈ _
    constructor <;> linarith [hu.1,hu.2]
  · change PairPremiumRegularity.upper 2 c 2 3 (3/2) ∈ _
    constructor <;> linarith [hζ.1,hζ.2]
  · change PairPremiumRegularity.upper 2 c 1 2 (3/2) ∈ _
    constructor <;> linarith [hβ.1,hβ.2]

theorem ordered {c : ℝ} (hc : c ∈ Icc (607/10000) (38/625)) : Ordered 2 (3/2) c := by
  have h := actual_boxes hc
  have hcp : 0<c := by linarith [hc.1]
  have h12 := PairPremiumRegularity.roots_spec (by norm_num : (1:ℝ)<2) hcp (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<2) h.active12
  have h23 := PairPremiumRegularity.roots_spec (by norm_num : (1:ℝ)<2) hcp (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)<3) h.active23
  refine ⟨by norm_num,by norm_num,?_,?_,?_,?_,?_,?_,?_,?_,h.a_root,h.b_root,?_,?_,?_,?_⟩
  · linarith [h.gamma.1]
  · linarith [h.gamma.2,h.a.1]
  · linarith [h.a.2,h.u.1]
  · linarith [h.u.2,h.zeta.1]
  · linarith [h.zeta.2,h.b.1]
  · linarith [h.b.2,h.beta.1]
  · exact h23.2.1
  · exact h12.2.2.1
  · simpa only [gain,add_sub_cancel_right,u,lowerAtLevel,pairValue,PairPremiumRegularity.lower]
      using h12.2.2.2.1
  · simpa only [gain,add_sub_cancel_right,beta,upperAtLevel,pairValue,PairPremiumRegularity.upper]
      using h12.2.2.2.2.1
  · exact congrArg (fun y=>y-PairCost.meanReward (3/2) 2) h23.2.2.2.1
  · exact congrArg (fun y=>y-PairCost.meanReward (3/2) 2) h23.2.2.2.2.1

private theorem duration12 {x y : ℝ} (hx : x ∈ Icc (6505/10000) (6508/10000)) (hy : y ∈ Icc (14562/10000) (14567/10000)) :
    (314/100 : ℝ) ≤ CycleNumerator.duration 2 x y ∧ CycleNumerator.duration 2 x y ≤ 315/100 := by
  have hb := ShapeTwoResidualBounds.duration_box_bounds 20 20 (by norm_num) hx hy (by norm_num) (by norm_num)
  have hl : (314/100:ℝ) ≤ durationLower 20 20 (6508/10000) (14562/10000) := by
    norm_num [durationLower, logLower, thetaIntegralLower, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  have hu : durationUpper 20 20 (6505/10000) (14567/10000) ≤ (315/100:ℝ) := by
    norm_num [durationUpper, logUpper, logLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  exact ⟨hl.trans hb.1,hb.2.trans hu⟩

private theorem duration23 {x y : ℝ} (hx : x ∈ Icc (3258/10000) (3261/10000)) (hy : y ∈ Icc (888/1000) (8883/10000)) :
    (286/100 : ℝ) ≤ CycleNumerator.duration 2 x y ∧ CycleNumerator.duration 2 x y ≤ 287/100 := by
  have hb := ShapeTwoResidualBounds.duration_box_bounds 20 20 (by norm_num) hx hy (by norm_num) (by norm_num)
  have hl : (286/100:ℝ) ≤ durationLower 20 20 (3261/10000) (888/1000) := by
    norm_num [durationLower, logLower, thetaIntegralLower, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  have hu : durationUpper 20 20 (3258/10000) (8883/10000) ≤ (287/100:ℝ) := by
    norm_num [durationUpper, logUpper, logLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  exact ⟨hl.trans hb.1,hb.2.trans hu⟩

private theorem durationA {x y : ℝ} (hx : x ∈ Icc (5162/10000) (5165/10000)) (hy : y ∈ Icc (14562/10000) (14567/10000)) :
    (378/100 : ℝ) ≤ CycleNumerator.duration 2 x y ∧ CycleNumerator.duration 2 x y ≤ 379/100 := by
  have hb := ShapeTwoResidualBounds.duration_box_bounds 20 20 (by norm_num) hx hy (by norm_num) (by norm_num)
  have hl : (378/100:ℝ) ≤ durationLower 20 20 (5165/10000) (14562/10000) := by
    norm_num [durationLower, logLower, thetaIntegralLower, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  have hu : durationUpper 20 20 (5162/10000) (14567/10000) ≤ (379/100:ℝ) := by
    norm_num [durationUpper, logUpper, logLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  exact ⟨hl.trans hb.1,hb.2.trans hu⟩

private theorem durationGap {x y : ℝ} (hx : x ∈ Icc (3258/10000) (3261/10000)) (hy : y ∈ Icc (5162/10000) (5165/10000)) :
    (128/100 : ℝ) ≤ CycleNumerator.duration 2 x y ∧ CycleNumerator.duration 2 x y ≤ 129/100 := by
  have hb := ShapeTwoResidualBounds.duration_box_bounds 20 20 (by norm_num) hx hy (by norm_num) (by norm_num)
  have hl : (128/100:ℝ) ≤ durationLower 20 20 (3261/10000) (5162/10000) := by
    norm_num [durationLower, logLower, thetaIntegralLower, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  have hu : durationUpper 20 20 (3258/10000) (5165/10000) ≤ (129/100:ℝ) := by
    norm_num [durationUpper, logUpper, logLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  exact ⟨hl.trans hb.1,hb.2.trans hu⟩

theorem slope_positive {c : ℝ} (hc : c ∈ Icc (607/10000) (38/625)) :
    0 < slopeNumerator 2 (3/2) c := by
  have h := actual_boxes hc
  have ho := ordered hc
  have h12 := duration12 h.u h.beta
  have h23 := duration23 h.gamma h.zeta
  have hA := durationA h.a h.beta
  have hgap := durationGap h.gamma h.a
  have e12 : J12 2 (3/2) c = CycleNumerator.duration 2 (u 2 (3/2) c) (beta 2 (3/2) c) :=
    ContactArea.E_sub_eq_duration ho.parameter ho.u_pos ho.beta_pos
  have e23 : J23 2 (3/2) c = CycleNumerator.duration 2 (gamma 2 (3/2) c) (zeta 2 (3/2) c) :=
    ContactArea.E_sub_eq_duration ho.parameter ho.gamma_pos ho.zeta_pos
  have eA : A 2 (3/2) c = CycleNumerator.duration 2 (a 2 (3/2) c) (beta 2 (3/2) c) :=
    ContactArea.E_sub_eq_duration ho.parameter ho.a_pos ho.beta_pos
  have eG : leftGap 2 (3/2) c = CycleNumerator.duration 2 (gamma 2 (3/2) c) (a 2 (3/2) c) :=
    ContactArea.E_sub_eq_duration ho.parameter ho.gamma_pos ho.a_pos
  rw [←e12] at h12
  rw [←e23] at h23
  rw [←eA] at hA
  rw [←eG] at hgap
  have hpos := mul_le_mul hA.1 h23.1 (by norm_num : (0:ℝ)≤286/100) (by linarith : 0≤A 2 (3/2) c)
  have hneg1 := mul_le_mul hgap.2 h12.2 (by linarith : 0≤J12 2 (3/2) c) (by norm_num : (0:ℝ)≤129/100)
  have hneg2 := mul_le_mul h12.2 h23.2 (by linarith : 0≤J23 2 (3/2) c) (by norm_num : (0:ℝ)≤315/100)
  unfold slopeNumerator
  nlinarith

end ItoPort.ShapeTwoNNGeometry
