import ItoPort.Shape124CanonicalLowBoxes

/-! Exact finite coupling and area checks for fixed-outer-gain shooting.
No auxiliary root, canonical middle, or target numerical conclusion is assumed. -/
noncomputable section
namespace ItoPort.Shape124CanonicalLowNumbers
open Switching Set Shape124CanonicalLowBoxes RationalPairQuadrature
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
  change -(zLo-wLo)*(durationLower (124/45) 40 (571284521681/3125000000000) (12477208140879/12500000000000) (9255645492502772067519/1000000000000000000000000) (28923892164071162711/3125000000000000000000) (994983699014051351831637/1000000000000000000000000) (497491849507025675915819/500000000000000000000000))+wLo*(durationUpper (124/45) 40 (59769858419137/1000000000000000) (571284521681/3125000000000) (17005476082351712289/40000000000000000000000) (212568451029396403613/500000000000000000000000) (9255645492502772067519/1000000000000000000000000) (28923892164071162711/3125000000000000000000))+max ((eta-3/2)*(thetaIntegralLower (124/45) 40 (571284521681/3125000000000) (12477208140879/12500000000000))) ((eta-3/2)*(thetaIntegralUpper (124/45) 40 (182811046937611/1000000000000000) (998176651270637/1000000000000000)))+max ((5/2-eta)*(thetaIntegralLower (124/45) 40 (29884929209571/500000000000000) (182811046937611/1000000000000000))) ((5/2-eta)*(thetaIntegralUpper (124/45) 40 (59769858419137/1000000000000000) (571284521681/3125000000000)))+3/2*(998176651270637/1000000000000000)-4*(182811046937611/1000000000000000)+5/2*(29884929209571/500000000000000) < (139625700863684/10^15:ℝ)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem high_coupling : (139625700863685/10^15:ℝ) < couplingLo eta 40 (zLo-wHi,zHi-wHi) (wHi,wHi) high23.lower pair13.lower high12.upper := by
  change (139625700863685/10^15:ℝ) < -(zHi-wHi)*(durationUpper (124/45) 40 (182811046937611/1000000000000000) (124772081415337/125000000000000) (4627822746229831336307/500000000000000000000000) (1851129098491932534523/200000000000000000000000) (994983699157914665077159/1000000000000000000000000) (24874592478947866626929/25000000000000000000000))+wHi*(durationLower (124/45) 40 (59769858794841/1000000000000000) (182811046937611/1000000000000000) (212568454711292881177/500000000000000000000000) (85027381884517152471/200000000000000000000000) (4627822746229831336307/500000000000000000000000) (1851129098491932534523/200000000000000000000000))+min ((eta-3/2)*(thetaIntegralLower (124/45) 40 (571284521681/3125000000000) (998176651322379/1000000000000000))) ((eta-3/2)*(thetaIntegralUpper (124/45) 40 (182811046937611/1000000000000000) (124772081415337/125000000000000)))+min ((5/2-eta)*(thetaIntegralLower (124/45) 40 (59769858794841/1000000000000000) (182811046937611/1000000000000000))) ((5/2-eta)*(thetaIntegralUpper (124/45) 40 (14942464698709/250000000000000) (571284521681/3125000000000)))+3/2*(998176651322379/1000000000000000)-4*(571284521681/3125000000000)+5/2*(14942464698709/250000000000000)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

def pair12Shadow : ℝ := (21377980707/2500000000000)

private theorem pair12_left : pair12Shadow ≤ NormalizedPairArea.curve (124/45) eta 1 2 pair12.lower.lower.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (1:ℝ)≤2)
    pair12.lower.lower.positive pair12.lower.lower.powerLo_pos.le pair12.lower.lower.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(120553865463229/500000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(120553865463229/500000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) eta 1 2 40 (120553865463229/500000000000000); norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (21377980707/2500000000000) ≤ curveLower (124/45) eta 1 2 40 (120553865463229/500000000000000) (992243968627987364913/50000000000000000000000)
  norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem pair12_right : pair12Shadow ≤ NormalizedPairArea.curve (124/45) eta 1 2 pair12.upper.upper.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (1:ℝ)≤2)
    pair12.upper.upper.positive pair12.upper.upper.powerLo_pos.le pair12.upper.upper.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(124772081415337/125000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(124772081415337/125000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) eta 1 2 40 (124772081415337/125000000000000); norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (21377980707/2500000000000) ≤ curveLower (124/45) eta 1 2 40 (124772081415337/125000000000000) (994983699157914665077159/1000000000000000000000000)
  norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem pair12_area_lt {z : ℝ} (hz : zLo-wHi ≤ z) :
    PairArea.area (124/45) eta 1 2 (NormalizedPairArea.gain (124/45) eta 1 z) < (226004899/1000000000) := by
  have hh := upper_of_box (by norm_num : (1:ℝ)<124/45) (by norm_num [eta]) (by norm_num) (by norm_num)
    pair12 hz (by norm_num [pair12Shadow,zLo,zHi,wLo,wHi]) pair12_left pair12_right
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45) eta 1 2 pair12Shadow 40
    pair12.lower.lower.positive (by change (120553865463229/500000000000000)≤(124772081415337/125000000000000); norm_num)
    pair12.lower.lower.powerLo_pos pair12.upper.upper.powerLo_pos
    pair12.lower.lower.power pair12.upper.upper.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(124772081415337/125000000000000)/(40+1)≤1/2; norm_num)
  apply (hh.trans h.2).trans_lt
  change areaUpper (124/45) eta 1 2 (21377980707/2500000000000) 40 (120553865463229/500000000000000) (124772081415337/125000000000000) (992243968627987364913/50000000000000000000000) (19844879372559747298261/1000000000000000000000000) (994983699157914665077159/1000000000000000000000000) (24874592478947866626929/25000000000000000000000) < (226004899/1000000000)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem pair12_area_gt {z : ℝ} (hz : z ∈ Icc (zLo-wHi) (zHi-wLo)) :
    (226004897/1000000000) < PairArea.area (124/45) eta 1 2 (NormalizedPairArea.gain (124/45) eta 1 z) := by
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num [zLo,wHi,wLo]) hz.1
  have hprod := mul_pos (NormalizedPairArea.qScale_pos (by norm_num : (1:ℝ)<124/45)) hzpos
  have hbest : max (PairCost.meanReward eta 1) (PairCost.meanReward eta 2) <
      NormalizedPairArea.gain (124/45) eta 1 z := by
    norm_num [eta,PairCost.meanReward,NormalizedPairArea.gain]
    linarith
  have hupper := CertifiedPairBrackets.bandArea_le_area (by norm_num : (1:ℝ)<124/45)
    (by norm_num [eta]) (by norm_num) (by norm_num) hbest pair12.lower.upper.positive
    (by change (241107730999717/1000000000000000)≤(12477208140879/12500000000000); norm_num)
  have hmono := bandArea_anti_z (eta := eta) (i := 1) (j := 2) (by norm_num : (1:ℝ)<124/45) pair12.lower.upper.positive
    (by change (241107730999717/1000000000000000)≤(12477208140879/12500000000000); norm_num) hz.2
  apply lt_of_lt_of_le ?_ (hmono.trans hupper)
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45) eta 1 2 (zHi-wLo) 40
    pair12.lower.upper.positive (by change (241107730999717/1000000000000000)≤(12477208140879/12500000000000); norm_num)
    pair12.lower.upper.powerLo_pos pair12.upper.lower.powerLo_pos
    pair12.lower.upper.power pair12.upper.lower.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(12477208140879/12500000000000)/(40+1)≤1/2; norm_num)
  apply lt_of_lt_of_le ?_ h.1
  change (226004897/1000000000) < areaLower (124/45) eta 1 2 (zHi-wLo) 40 (241107730999717/1000000000000000) (12477208140879/12500000000000) (3968975877835004088141/200000000000000000000000) (9922439694587510220353/500000000000000000000000) (994983699014051351831637/1000000000000000000000000) (497491849507025675915819/500000000000000000000000)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

def pair23Shadow : ℝ := (3171662649/10000000000000)

private theorem pair23_left : pair23Shadow ≤ NormalizedPairArea.curve (124/45) eta 2 3 pair23.lower.lower.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (2:ℝ)≤3)
    pair23.lower.lower.positive pair23.lower.lower.powerLo_pos.le pair23.lower.lower.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(59769858419137/1000000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(59769858419137/1000000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) eta 2 3 40 (59769858419137/1000000000000000); norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (3171662649/10000000000000) ≤ curveLower (124/45) eta 2 3 40 (59769858419137/1000000000000000) (17005476082351712289/40000000000000000000000)
  norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem pair23_right : pair23Shadow ≤ NormalizedPairArea.curve (124/45) eta 2 3 pair23.upper.upper.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (2:ℝ)≤3)
    pair23.upper.upper.positive pair23.upper.upper.powerLo_pos.le pair23.upper.upper.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(572215000664319/1000000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(572215000664319/1000000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) eta 2 3 40 (572215000664319/1000000000000000); norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (3171662649/10000000000000) ≤ curveLower (124/45) eta 2 3 40 (572215000664319/1000000000000000) (214753877135924166431083/1000000000000000000000000)
  norm_num [eta,curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem pair23_area_lt {z : ℝ} (hz : wLo ≤ z) :
    PairArea.area (124/45) eta 2 3 (NormalizedPairArea.gain (124/45) eta 2 z) < (215968531/1000000000) := by
  have hh := upper_of_box (by norm_num : (1:ℝ)<124/45) (by norm_num [eta]) (by norm_num) (by norm_num)
    pair23 hz (by norm_num [pair23Shadow,zLo,zHi,wLo,wHi]) pair23_left pair23_right
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45) eta 2 3 pair23Shadow 40
    pair23.lower.lower.positive (by change (59769858419137/1000000000000000)≤(572215000664319/1000000000000000); norm_num)
    pair23.lower.lower.powerLo_pos pair23.upper.upper.powerLo_pos
    pair23.lower.lower.power pair23.upper.upper.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(572215000664319/1000000000000000)/(40+1)≤1/2; norm_num)
  apply (hh.trans h.2).trans_lt
  change areaUpper (124/45) eta 2 3 (3171662649/10000000000000) 40 (59769858419137/1000000000000000) (572215000664319/1000000000000000) (17005476082351712289/40000000000000000000000) (212568451029396403613/500000000000000000000000) (214753877135924166431083/1000000000000000000000000) (53688469283981041607771/250000000000000000000000) < (215968531/1000000000)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem pair23_area_gt {z : ℝ} (hz : z ∈ Icc (wLo) (wHi)) :
    (215968529/1000000000) < PairArea.area (124/45) eta 2 3 (NormalizedPairArea.gain (124/45) eta 2 z) := by
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num [zLo,wHi,wLo]) hz.1
  have hprod := mul_pos (NormalizedPairArea.qScale_pos (by norm_num : (1:ℝ)<124/45)) hzpos
  have hbest : max (PairCost.meanReward eta 2) (PairCost.meanReward eta 3) <
      NormalizedPairArea.gain (124/45) eta 2 z := by
    norm_num [eta,PairCost.meanReward,NormalizedPairArea.gain]
    linarith
  have hupper := CertifiedPairBrackets.bandArea_le_area (by norm_num : (1:ℝ)<124/45)
    (by norm_num [eta]) (by norm_num) (by norm_num) hbest pair23.lower.upper.positive
    (by change (59769858794841/1000000000000000)≤(71526875076953/125000000000000); norm_num)
  have hmono := bandArea_anti_z (eta := eta) (i := 2) (j := 3) (by norm_num : (1:ℝ)<124/45) pair23.lower.upper.positive
    (by change (59769858794841/1000000000000000)≤(71526875076953/125000000000000); norm_num) hz.2
  apply lt_of_lt_of_le ?_ (hmono.trans hupper)
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45) eta 2 3 (wHi) 40
    pair23.lower.upper.positive (by change (59769858794841/1000000000000000)≤(71526875076953/125000000000000); norm_num)
    pair23.lower.upper.powerLo_pos pair23.upper.lower.powerLo_pos
    pair23.lower.upper.power pair23.upper.lower.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(71526875076953/125000000000000)/(40+1)≤1/2; norm_num)
  apply lt_of_lt_of_le ?_ h.1
  change (215968529/1000000000) < areaLower (124/45) eta 2 3 (wHi) 40 (59769858794841/1000000000000000) (71526875076953/125000000000000) (212568454711292881177/500000000000000000000000) (85027381884517152471/200000000000000000000000) (214753877085565373000009/1000000000000000000000000) (21475387708556537300001/100000000000000000000000)
  norm_num [eta,zLo,zHi,wLo,wHi,areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

end ItoPort.Shape124CanonicalLowNumbers
