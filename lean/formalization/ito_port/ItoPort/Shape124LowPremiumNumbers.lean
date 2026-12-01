import ItoPort.Shape124LowPremiumBoxes

/-! Exact rational area and coupling bounds for the fixed-gamma deletion
supersolution. Positive-part areas are bounded by actual signed integrals
at smaller test gains; no root or target area is assumed. -/
noncomputable section
namespace ItoPort.Shape124LowPremiumNumbers
open Switching Set Shape124LowPremiumBoxes RationalPairQuadrature
open NormalizedFourThresholdChecker NormalizedCouplingBounds
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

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

theorem coupling_lo : (139987/1000000:ℝ) < couplingLo (19/20) 40 (zLo-wHi,zHi-wLo) (wLo,wHi) gammaBox pair13.lower pair12.upper := by
  change (139987/1000000:ℝ) < -(zHi-wLo)*(durationUpper (124/45) 40 (2924976751/16000000000) (4991043131461/5000000000000) (4627822746222088386737/500000000000000000000000) (370225819697767070939/40000000000000000000000) (497535764295615627461253/500000000000000000000000) (995071528591231254922507/1000000000000000000000000))+(3202373922381/10000000000000000)*(durationLower (124/45) 40 (3/50) (2924976751/16000000000) (42966293419670584627/100000000000000000000000) (429662934196705846271/1000000000000000000000000) (4627822746222088386737/500000000000000000000000) (370225819697767070939/40000000000000000000000))+min ((19/20-3/2)*(thetaIntegralLower (124/45) 40 (1828110469381/10000000000000) (2495521565729/2500000000000))) ((19/20-3/2)*(thetaIntegralUpper (124/45) 40 (2924976751/16000000000) (4991043131461/5000000000000)))+min ((5/2-19/20)*(thetaIntegralLower (124/45) 40 (3/50) (2924976751/16000000000))) ((5/2-19/20)*(thetaIntegralUpper (124/45) 40 (3/50) (1828110469381/10000000000000)))+3/2*(2495521565729/2500000000000)-4*(1828110469381/10000000000000)+5/2*(3/50)
  norm_num [zLo,zHi,wLo,wHi,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem coupling_hi : couplingHi (19/20) 40 (zLo-wHi,zHi-wLo) (wLo,wHi) gammaBox pair13.lower pair12.upper < (139991/1000000:ℝ) := by
  change -(zLo-wHi)*(durationLower (124/45) 40 (1828110469381/10000000000000) (2495521565729/2500000000000) (1851129098505576867279/200000000000000000000000) (2313911373131971084099/250000000000000000000000) (248767882147395779391327/250000000000000000000000) (995071528589583117565309/1000000000000000000000000))+(200148370149/625000000000000)*(durationUpper (124/45) 40 (3/50) (1828110469381/10000000000000) (42966293419670584627/100000000000000000000000) (429662934196705846271/1000000000000000000000000) (1851129098505576867279/200000000000000000000000) (2313911373131971084099/250000000000000000000000))+max ((19/20-3/2)*(thetaIntegralLower (124/45) 40 (1828110469381/10000000000000) (2495521565729/2500000000000))) ((19/20-3/2)*(thetaIntegralUpper (124/45) 40 (2924976751/16000000000) (4991043131461/5000000000000)))+max ((5/2-19/20)*(thetaIntegralLower (124/45) 40 (3/50) (2924976751/16000000000))) ((5/2-19/20)*(thetaIntegralUpper (124/45) 40 (3/50) (1828110469381/10000000000000)))+3/2*(4991043131461/5000000000000)-4*(2924976751/16000000000)+5/2*(3/50) < (139991/1000000:ℝ)
  norm_num [zLo,zHi,wLo,wHi,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

def pair12Shadow : ℝ := (10685150200827/1250000000000000)

private theorem pair12_left : pair12Shadow ≤ NormalizedPairArea.curve (124/45) (19/20) 1 2 pair12.lower.lower.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (1:ℝ)≤2)
    pair12.lower.lower.positive pair12.lower.lower.powerLo_pos.le pair12.lower.lower.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(9416523543/39062500000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(9416523543/39062500000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) (19/20) 1 2 40 (9416523543/39062500000); norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (10685150200827/1250000000000000) ≤ curveLower (124/45) (19/20) 1 2 40 (9416523543/39062500000) (19834736582246902041079/1000000000000000000000000)
  norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem pair12_right : pair12Shadow ≤ NormalizedPairArea.curve (124/45) (19/20) 1 2 pair12.upper.upper.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (1:ℝ)≤2)
    pair12.upper.upper.positive pair12.upper.upper.powerLo_pos.le pair12.upper.upper.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(4991043131461/5000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(4991043131461/5000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) (19/20) 1 2 40 (4991043131461/5000000000000); norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (10685150200827/1250000000000000) ≤ curveLower (124/45) (19/20) 1 2 40 (4991043131461/5000000000000) (497535764295615627461253/500000000000000000000000)
  norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem pair12_area_lt {z : ℝ} (hz : zLo-wHi ≤ z) :
    PairArea.area (124/45) (19/20) 1 2 (NormalizedPairArea.gain (124/45) (19/20) 1 z) < (113037/500000) := by
  have hh := upper_of_box (by norm_num : (1:ℝ)<124/45) (by norm_num) (by norm_num) (by norm_num)
    pair12 hz (by norm_num [pair12Shadow,zLo,zHi,wLo,wHi]) pair12_left pair12_right
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45) (19/20) 1 2 pair12Shadow 40
    pair12.lower.lower.positive (by change (9416523543/39062500000)≤(4991043131461/5000000000000); norm_num)
    pair12.lower.lower.powerLo_pos pair12.upper.upper.powerLo_pos
    pair12.lower.lower.power pair12.upper.upper.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(4991043131461/5000000000000)/(40+1)≤1/2; norm_num)
  apply (hh.trans h.2).trans_lt
  change areaUpper (124/45) (19/20) 1 2 (10685150200827/1250000000000000) 40 (9416523543/39062500000) (4991043131461/5000000000000) (19834736582246902041079/1000000000000000000000000) (495868414556172551027/25000000000000000000000) (497535764295615627461253/500000000000000000000000) (995071528591231254922507/1000000000000000000000000) < (113037/500000)
  norm_num [zLo,zHi,wLo,wHi,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

def pair23Shadow : ℝ := (3202363922381/10000000000000000)

private theorem pair23_left : pair23Shadow ≤ NormalizedPairArea.curve (124/45) (19/20) 2 3 pair23.lower.lower.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (2:ℝ)≤3)
    pair23.lower.lower.positive pair23.lower.lower.powerLo_pos.le pair23.lower.lower.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(299999999999/5000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(299999999999/5000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) (19/20) 2 3 40 (299999999999/5000000000000); norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (3202363922381/10000000000000000) ≤ curveLower (124/45) (19/20) 2 3 40 (299999999999/5000000000000) (107415733548189828163/250000000000000000000000)
  norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem pair23_right : pair23Shadow ≤ NormalizedPairArea.curve (124/45) (19/20) 2 3 pair23.upper.upper.x := by
  have h := RationalPairQuadrature.curve_bounds (by norm_num : (1:ℝ)<124/45) 40 (by norm_num : (2:ℝ)≤3)
    pair23.upper.upper.positive pair23.upper.upper.powerLo_pos.le pair23.upper.upper.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(5721850919323/10000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(5721850919323/10000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) (19/20) 2 3 40 (5721850919323/10000000000000); norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (3202363922381/10000000000000000) ≤ curveLower (124/45) (19/20) 2 3 40 (5721850919323/10000000000000) (42944589582413951343333/200000000000000000000000)
  norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

theorem pair23_area_lt {z : ℝ} (hz : wLo ≤ z) :
    PairArea.area (124/45) (19/20) 2 3 (NormalizedPairArea.gain (124/45) (19/20) 2 z) < (21563/100000) := by
  have hh := upper_of_box (by norm_num : (1:ℝ)<124/45) (by norm_num) (by norm_num) (by norm_num)
    pair23 hz (by norm_num [pair23Shadow,zLo,zHi,wLo,wHi]) pair23_left pair23_right
  have h := RationalPairQuadrature.bandArea_bounds (by norm_num : (1:ℝ)<124/45) (19/20) 2 3 pair23Shadow 40
    pair23.lower.lower.positive (by change (299999999999/5000000000000)≤(5721850919323/10000000000000); norm_num)
    pair23.lower.lower.powerLo_pos pair23.upper.upper.powerLo_pos
    pair23.lower.lower.power pair23.upper.upper.power RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(5721850919323/10000000000000)/(40+1)≤1/2; norm_num)
  apply (hh.trans h.2).trans_lt
  change areaUpper (124/45) (19/20) 2 3 (3202363922381/10000000000000000) 40 (299999999999/5000000000000) (5721850919323/10000000000000) (107415733548189828163/250000000000000000000000) (429662934192759312653/1000000000000000000000000) (42944589582413951343333/200000000000000000000000) (107361473956034878358333/500000000000000000000000) < (21563/100000)
  norm_num [zLo,zHi,wLo,wHi,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

end ItoPort.Shape124LowPremiumNumbers
