import ItoPort.Shape124ContactGeometry

/-! A finite signed-area enclosure proves the strict remaining 1--2 area
margin throughout the premium tube. The actual positive-part area is bounded
by a lower test level over two fixed positive endpoints. -/
noncomputable section
namespace ItoPort.Shape124ContactArea
open Switching Set Shape124ContactBoxes RationalPairQuadrature
open NormalizedCouplingBounds NormalizedFourThresholdChecker
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

def shadow : ℝ := (533890211178449/10000000000000000)

private theorem lower_curve : shadow ≤ NormalizedPairArea.curve (124/45) (34907951/25000000) 1 2 whole_u.lower.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40
    (by norm_num : (1:ℝ)≤2) whole_u.lower.positive whole_u.lower.powerLo_pos.le whole_u.lower.power
    (by change 0 < RationalPowerBounds.expLower 40 ((124/45)*(327901453633277/625000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(327901453633277/625000000000000)/(40+1)≤1/2; norm_num)
    (by change 0 ≤ coefficientLower (124/45) (34907951/25000000) 1 2 40 (327901453633277/625000000000000); norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (533890211178449/10000000000000000) ≤ curveLower (124/45) (34907951/25000000) 1 2 40 (327901453633277/625000000000000) (84535248212636257080179/500000000000000000000000)
  norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem upper_curve : shadow ≤ NormalizedPairArea.curve (124/45) (34907951/25000000) 1 2 whole_beta.upper.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40
    (by norm_num : (1:ℝ)≤2) whole_beta.upper.positive whole_beta.upper.powerLo_pos.le whole_beta.upper.power
    (by change 0 < RationalPowerBounds.expLower 40 ((124/45)*(72981071901151/50000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(72981071901151/50000000000000)/(40+1)≤1/2; norm_num)
    (by change 0 ≤ coefficientLower (124/45) (34907951/25000000) 1 2 40 (72981071901151/50000000000000); norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (533890211178449/10000000000000000) ≤ curveLower (124/45) (34907951/25000000) 1 2 40 (72981071901151/50000000000000) (708782679610208398952347/250000000000000000000000)
  norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem signed_area_lt :
    PairArea.bandArea (124/45) (69815903/50000000) 1 2 whole_u.lower.x whole_beta.upper.x
      (NormalizedPairArea.gain (124/45) (69815903/50000000) 1 shadow) < 2*NominalLogCost.cost := by
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45)
    (69815903/50000000) 1 2 shadow 40 whole_u.lower.positive
    (by change (327901453633277/625000000000000) ≤ (72981071901151/50000000000000); norm_num)
    whole_u.lower.powerLo_pos whole_beta.upper.powerLo_pos
    whole_u.lower.power whole_beta.upper.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(72981071901151/50000000000000)/(40+1)≤1/2; norm_num)
  have hn : areaUpper (124/45) (69815903/50000000) 1 2 shadow 40
      whole_u.lower.x whole_beta.upper.x whole_u.lower.powerLo whole_u.lower.powerHi
      whole_beta.upper.powerLo whole_beta.upper.powerHi < 2*(139625700863684/1000000000000000:ℝ) := by
    change areaUpper (124/45) (69815903/50000000) 1 2 (533890211178449/10000000000000000) 40 (327901453633277/625000000000000) (72981071901151/50000000000000) (84535248212636257080179/500000000000000000000000) (169070496425272514160359/1000000000000000000000000) (708782679610208398952347/250000000000000000000000) (2835130718440833595809389/1000000000000000000000000) < 2*(139625700863684/1000000000000000:ℝ)
    norm_num [areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,
      tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,
      RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,
      RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]
  exact (h.2.trans_lt hn).trans_le (mul_le_mul_of_nonneg_left
    NominalLogCost.cost_bounds.1 (by norm_num))

theorem area_lt {eta z : ℝ} (heta : eta ∈ Icc (34907951/25000000) (69815903/50000000))
    (hz : z ∈ Icc (533900211178449/10000000000000000) (33368777513357/625000000000000)) :
    PairArea.area (124/45) eta 1 2 (NormalizedPairArea.gain (124/45) eta 1 z) <
      2*NominalLogCost.cost := by
  let P := whole_middle eta heta
  have he : 0 < eta := (by norm_num : (0:ℝ)<(34907951/25000000)).trans_le heta.1
  have hm := (gain_strictMono (by norm_num : (1:ℝ)<124/45) eta 1).monotone
  have hlow : shadow ≤ NormalizedPairArea.curve (124/45) eta 1 2 whole_u.lower.x :=
    lower_curve.trans (NormalizedPremiumPairCertificate.curve_premium_mono
      (by norm_num) whole_u.lower.positive (by norm_num : (1:ℝ)≤2) heta.1)
  have hupp : shadow ≤ NormalizedPairArea.curve (124/45) eta 1 2 whole_beta.upper.x :=
    upper_curve.trans (NormalizedPremiumPairCertificate.curve_premium_mono
      (by norm_num) whole_beta.upper.positive (by norm_num : (1:ℝ)≤2) heta.1)
  have h := CertifiedPairBrackets.area_le_bandArea
    (g0 := NormalizedPairArea.gain (124/45) eta 1 shadow)
    (a := whole_u.lower.x) (b := whole_beta.upper.x)
    (by norm_num : (1:ℝ)<124/45) he (by norm_num) (by norm_num)
    whole_u.lower.positive (P.lower.ordered.trans P.lower_peak.le)
    (P.upper_peak.le.trans P.upper.ordered)
    (hm ((by norm_num [shadow] : shadow ≤ (533900211178449/10000000000000000)).trans hz.1))
    (by rw [NormalizedPairArea.actual_curve_eq (by norm_num) whole_u.lower.positive]; exact hm hlow)
    (by rw [NormalizedPairArea.actual_curve_eq (by norm_num) whole_u.lower.positive]; exact hm (P.lower_left.le.trans hz.1))
    (by rw [NormalizedPairArea.actual_curve_eq (by norm_num) whole_beta.upper.positive]; exact hm hupp)
    (by rw [NormalizedPairArea.actual_curve_eq (by norm_num) whole_beta.upper.positive]; exact hm (P.upper_right.le.trans hz.1))
  exact (h.trans (NormalizedPremiumPairCertificate.bandArea_premium_mono
    (by norm_num) whole_u.lower.positive
    (by change (327901453633277/625000000000000) ≤ (72981071901151/50000000000000); norm_num) (by norm_num : (1:ℝ)≤2) shadow heta.2)).trans_lt signed_area_lt

end ItoPort.Shape124ContactArea
