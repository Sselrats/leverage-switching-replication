import ItoPort.Shape124CanonicalHighBoxes

/-! Exact finite coupling and area checks for fixed-outer-gain shooting.
No auxiliary root, canonical middle, or target numerical conclusion is assumed. -/
noncomputable section
namespace ItoPort.Shape124CanonicalHighNumbers
open Switching Set Shape124CanonicalHighBoxes RationalPairQuadrature
open NormalizedFourThresholdChecker NormalizedCouplingBounds
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

private theorem upper_of_box {F eta i j zL zU z shadow : ℝ}
    (hF : 1 < F) (he : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (P : PairBox F eta i j zL zU) (hz : zL ≤ z)
    (hs : shadow ≤ zL)
    (ha : shadow ≤ NormalizedPairArea.curve F eta i j P.lower.lower.x)
    (hb : shadow ≤ NormalizedPairArea.curve F eta i j P.upper.upper.x) :
    PairArea.area F eta i j (NormalizedPairArea.gain F eta i z) ≤
      PairArea.bandArea F eta i j P.lower.lower.x P.upper.upper.x
        (NormalizedPairArea.gain F eta i shadow) := by
  have hm := (gain_strictMono hF eta i).monotone
  exact CertifiedPairBrackets.area_le_bandArea hF he hi hij P.lower.lower.positive
    (P.lower.ordered.trans P.lower_peak.le) (P.upper_peak.le.trans P.upper.ordered)
    (hm (hs.trans hz))
    (by rw [NormalizedPairArea.actual_curve_eq hF P.lower.lower.positive]; exact hm ha)
    (by rw [NormalizedPairArea.actual_curve_eq hF P.lower.lower.positive]; exact hm (P.lower_left.le.trans hz))
    (by rw [NormalizedPairArea.actual_curve_eq hF P.upper.upper.positive]; exact hm hb)
    (by rw [NormalizedPairArea.actual_curve_eq hF P.upper.upper.positive]; exact hm (P.upper_right.le.trans hz))

private theorem bandArea_anti_z {F eta i j a b z z' : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (hz : z ≤ z') :
    PairArea.bandArea F eta i j a b (NormalizedPairArea.gain F eta i z') ≤
      PairArea.bandArea F eta i j a b (NormalizedPairArea.gain F eta i z) := by
  rw [RationalPairQuadrature.bandArea_eq hF ha hab,
    RationalPairQuadrature.bandArea_eq hF ha hab]
  have hn : 0 ≤ ∫x in a..b, RationalScaleBounds.integrand F x :=
    intervalIntegral.integral_nonneg hab (by
      intro x hx
      exact mul_nonneg (Real.rpow_nonneg (ha.trans_le hx.1).le _) (Real.exp_pos _).le)
  have hh := mul_le_mul_of_nonneg_right hz hn
  linarith

theorem low_coupling : couplingHi eta 40 (zLo-wLo,zHi-wLo) (wLo,wLo) low23.lower pair13.lower low12.upper < (139625700863684/10^15:ℝ) := by
  change -(zLo-wLo)*(durationLower (124/45) 40 (225549250927807/500000000000000) (782696294283583/500000000000000) (111513024112366388332497/1000000000000000000000000) (55756512056183194166249/500000000000000000000000) (859478961987205771142017/250000000000000000000000) (3437915847948823084568069/1000000000000000000000000))+wLo*(durationUpper (124/45) 40 (24201837079191/100000000000000) (225549250927807/500000000000000) (20052099505650031586091/1000000000000000000000000) (5013024876412507896523/250000000000000000000000) (111513024112366388332497/1000000000000000000000000) (55756512056183194166249/500000000000000000000000))+max ((eta-3/2)*(thetaIntegralLower (124/45) 40 (225549250927807/500000000000000) (782696294283583/500000000000000))) ((eta-3/2)*(thetaIntegralUpper (124/45) 40 (451098501855481/1000000000000000) (195674073570951/125000000000000)))+max ((5/2-eta)*(thetaIntegralLower (124/45) 40 (48403674158383/200000000000000) (451098501855481/1000000000000000))) ((5/2-eta)*(thetaIntegralUpper (124/45) 40 (24201837079191/100000000000000) (225549250927807/500000000000000)))+3/2*(195674073570951/125000000000000)-4*(451098501855481/1000000000000000)+5/2*(48403674158383/200000000000000) < (139625700863684/10^15:ℝ)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem high_coupling : (139625700863685/10^15:ℝ) < couplingLo eta 40 (zLo-wHi,zHi-wHi) (wHi,wHi) high23.lower pair13.lower high12.upper := by
  change (139625700863685/10^15:ℝ) < -(zHi-wHi)*(durationUpper (124/45) 40 (451098501855481/1000000000000000) (12229629598753/7812500000000) (6969564007017236942579/62500000000000000000000) (22302604822455158216253/200000000000000000000000) (3437915848391920280562643/1000000000000000000000000) (859478962097980070140661/250000000000000000000000))+wHi*(durationLower (124/45) 40 (60504592709897/250000000000000) (451098501855481/1000000000000000) (10026049758267644689409/500000000000000000000000) (20052099516535289378819/1000000000000000000000000) (6969564007017236942579/62500000000000000000000) (22302604822455158216253/200000000000000000000000))+min ((eta-3/2)*(thetaIntegralLower (124/45) 40 (225549250927807/500000000000000) (782696294319971/500000000000000))) ((eta-3/2)*(thetaIntegralUpper (124/45) 40 (451098501855481/1000000000000000) (12229629598753/7812500000000)))+min ((5/2-eta)*(thetaIntegralLower (124/45) 40 (60504592709897/250000000000000) (451098501855481/1000000000000000))) ((5/2-eta)*(thetaIntegralUpper (124/45) 40 (242018370839583/1000000000000000) (225549250927807/500000000000000)))+3/2*(782696294319971/500000000000000)-4*(225549250927807/500000000000000)+5/2*(242018370839583/1000000000000000)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

def pair12Shadow : ℝ := (6903126877433/100000000000000)

private theorem pair12_left : pair12Shadow ≤ NormalizedPairArea.curve (124/45) eta 1 2 pair12.lower.lower.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (1:ℝ)≤2)
    pair12.lower.lower.positive pair12.lower.lower.powerLo_pos.le pair12.lower.lower.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(295271417506877/500000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(295271417506877/500000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) eta 1 2 40 (295271417506877/500000000000000); norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (6903126877433/100000000000000) ≤ curveLower (124/45) eta 1 2 40 (295271417506877/500000000000000) (46849022399651997191851/200000000000000000000000)
  norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem pair12_right : pair12Shadow ≤ NormalizedPairArea.curve (124/45) eta 1 2 pair12.upper.upper.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (1:ℝ)≤2)
    pair12.upper.upper.positive pair12.upper.upper.powerLo_pos.le pair12.upper.upper.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(12229629598753/7812500000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(12229629598753/7812500000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) eta 1 2 40 (12229629598753/7812500000000); norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (6903126877433/100000000000000) ≤ curveLower (124/45) eta 1 2 40 (12229629598753/7812500000000) (3437915848391920280562643/1000000000000000000000000)
  norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem pair12_area_lt {z : ℝ} (hz : zLo-wHi ≤ z) :
    PairArea.area (124/45) eta 1 2 (NormalizedPairArea.gain (124/45) eta 1 z) < (55418417/200000000) := by
  have hh := upper_of_box (by norm_num : (1:ℝ)<124/45) (by norm_num [eta]) (by norm_num) (by norm_num)
    pair12 hz (by norm_num [pair12Shadow,zLo,zHi,wLo,wHi]) pair12_left pair12_right
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45) eta 1 2 pair12Shadow 40
    pair12.lower.lower.positive (by change (295271417506877/500000000000000)≤(12229629598753/7812500000000); norm_num)
    pair12.lower.lower.powerLo_pos pair12.upper.upper.powerLo_pos
    pair12.lower.lower.power pair12.upper.upper.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(12229629598753/7812500000000)/(40+1)≤1/2; norm_num)
  apply (hh.trans h.2).trans_lt
  change areaUpper (124/45) eta 1 2 (6903126877433/100000000000000) 40 (295271417506877/500000000000000) (12229629598753/7812500000000) (46849022399651997191851/200000000000000000000000) (29280638999782498244907/125000000000000000000000) (3437915848391920280562643/1000000000000000000000000) (859478962097980070140661/250000000000000000000000) < (55418417/200000000)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem pair12_area_gt {z : ℝ} (hz : z ∈ Icc (zLo-wHi) (zHi-wLo)) :
    (277092083/1000000000) < PairArea.area (124/45) eta 1 2 (NormalizedPairArea.gain (124/45) eta 1 z) := by
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num [zLo,wHi,wLo]) hz.1
  have hprod := mul_pos (NormalizedPairArea.qScale_pos (by norm_num : (1:ℝ)<124/45)) hzpos
  have hbest : max (PairCost.meanReward eta 1) (PairCost.meanReward eta 2) <
      NormalizedPairArea.gain (124/45) eta 1 z := by
    norm_num [eta,PairCost.meanReward,NormalizedPairArea.gain]
    linarith
  have hupper := CertifiedPairBrackets.bandArea_le_area (by norm_num : (1:ℝ)<124/45)
    (by norm_num [eta]) (by norm_num) (by norm_num) hbest pair12.lower.upper.positive
    (by change (590542835051897/1000000000000000)≤(782696294283583/500000000000000); norm_num)
  have hmono := bandArea_anti_z (eta := eta) (i := 1) (j := 2) (by norm_num : (1:ℝ)<124/45) pair12.lower.upper.positive
    (by change (590542835051897/1000000000000000)≤(782696294283583/500000000000000); norm_num) hz.2
  apply lt_of_lt_of_le ?_ (hmono.trans hupper)
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45) eta 1 2 (zHi-wLo) 40
    pair12.lower.upper.positive (by change (590542835051897/1000000000000000)≤(782696294283583/500000000000000); norm_num)
    pair12.lower.upper.powerLo_pos pair12.upper.lower.powerLo_pos
    pair12.lower.upper.power pair12.upper.lower.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(782696294283583/500000000000000)/(40+1)≤1/2; norm_num)
  apply lt_of_lt_of_le ?_ h.1
  change (277092083/1000000000) < areaLower (124/45) eta 1 2 (zHi-wLo) 40 (590542835051897/1000000000000000) (782696294283583/500000000000000) (234245112039951066565673/1000000000000000000000000) (117122556019975533282837/500000000000000000000000) (859478961987205771142017/250000000000000000000000) (3437915847948823084568069/1000000000000000000000000)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

def pair23Shadow : ℝ := (133221540519/10000000000000)

private theorem pair23_left : pair23Shadow ≤ NormalizedPairArea.curve (124/45) eta 2 3 pair23.lower.lower.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (2:ℝ)≤3)
    pair23.lower.lower.positive pair23.lower.lower.powerLo_pos.le pair23.lower.lower.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(24201837079191/100000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(24201837079191/100000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) eta 2 3 40 (24201837079191/100000000000000); norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (133221540519/10000000000000) ≤ curveLower (124/45) eta 2 3 40 (24201837079191/100000000000000) (20052099505650031586091/1000000000000000000000000)
  norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem pair23_right : pair23Shadow ≤ NormalizedPairArea.curve (124/45) eta 2 3 pair23.upper.upper.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (2:ℝ)≤3)
    pair23.upper.upper.positive pair23.upper.upper.powerLo_pos.le pair23.upper.upper.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(230899450038297/250000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(230899450038297/250000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) eta 2 3 40 (230899450038297/250000000000000); norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (133221540519/10000000000000) ≤ curveLower (124/45) eta 2 3 40 (230899450038297/250000000000000) (50207223206422156723851/62500000000000000000000)
  norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem pair23_area_lt {z : ℝ} (hz : wLo ≤ z) :
    PairArea.area (124/45) eta 2 3 (NormalizedPairArea.gain (124/45) eta 2 z) < (58914881/200000000) := by
  have hh := upper_of_box (by norm_num : (1:ℝ)<124/45) (by norm_num [eta]) (by norm_num) (by norm_num)
    pair23 hz (by norm_num [pair23Shadow,zLo,zHi,wLo,wHi]) pair23_left pair23_right
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45) eta 2 3 pair23Shadow 40
    pair23.lower.lower.positive (by change (24201837079191/100000000000000)≤(230899450038297/250000000000000); norm_num)
    pair23.lower.lower.powerLo_pos pair23.upper.upper.powerLo_pos
    pair23.lower.lower.power pair23.upper.upper.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(230899450038297/250000000000000)/(40+1)≤1/2; norm_num)
  apply (hh.trans h.2).trans_lt
  change areaUpper (124/45) eta 2 3 (133221540519/10000000000000) 40 (24201837079191/100000000000000) (230899450038297/250000000000000) (20052099505650031586091/1000000000000000000000000) (5013024876412507896523/250000000000000000000000) (50207223206422156723851/62500000000000000000000) (803315571302754507581617/1000000000000000000000000) < (58914881/200000000)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem pair23_area_gt {z : ℝ} (hz : z ∈ Icc (wLo) (wHi)) :
    (147287201/500000000) < PairArea.area (124/45) eta 2 3 (NormalizedPairArea.gain (124/45) eta 2 z) := by
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num [zLo,wHi,wLo]) hz.1
  have hprod := mul_pos (NormalizedPairArea.qScale_pos (by norm_num : (1:ℝ)<124/45)) hzpos
  have hbest : max (PairCost.meanReward eta 2) (PairCost.meanReward eta 3) <
      NormalizedPairArea.gain (124/45) eta 2 z := by
    norm_num [eta,PairCost.meanReward,NormalizedPairArea.gain]
    linarith
  have hupper := CertifiedPairBrackets.bandArea_le_area (by norm_num : (1:ℝ)<124/45)
    (by norm_num [eta]) (by norm_num) (by norm_num) hbest pair23.lower.upper.positive
    (by change (60504592709897/250000000000000)≤(923597800120321/1000000000000000); norm_num)
  have hmono := bandArea_anti_z (eta := eta) (i := 2) (j := 3) (by norm_num : (1:ℝ)<124/45) pair23.lower.upper.positive
    (by change (60504592709897/250000000000000)≤(923597800120321/1000000000000000); norm_num) hz.2
  apply lt_of_lt_of_le ?_ (hmono.trans hupper)
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45) eta 2 3 (wHi) 40
    pair23.lower.upper.positive (by change (60504592709897/250000000000000)≤(923597800120321/1000000000000000); norm_num)
    pair23.lower.upper.powerLo_pos pair23.upper.lower.powerLo_pos
    pair23.lower.upper.power pair23.upper.lower.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(923597800120321/1000000000000000)/(40+1)≤1/2; norm_num)
  apply lt_of_lt_of_le ?_ h.1
  change (147287201/500000000) < areaLower (124/45) eta 2 3 (wHi) 40 (60504592709897/250000000000000) (923597800120321/1000000000000000) (10026049758267644689409/500000000000000000000000) (20052099516535289378819/1000000000000000000000000) (200828892805995596993309/250000000000000000000000) (803315571223982387973237/1000000000000000000000000)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

end ItoPort.Shape124CanonicalHighNumbers
