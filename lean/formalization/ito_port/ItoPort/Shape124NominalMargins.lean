import ItoPort.Shape124NominalFourData
import ItoPort.NominalLogCost
import ItoPort.ContactTransition

/-! The three printed strict area margins at the actual nominal calibrated
gain. These sharpen the finite certificate, using fresh exact signed-area
arithmetic at fixed test levels. The entire certified shooting gain interval
is covered, hence in particular its actual calibrated optimum. -/
noncomputable section
namespace ItoPort.Shape124NominalMargins
open Switching Set CompatibleAreas NormalizedFourThresholdChecker
open NormalizedCouplingBounds RationalPairQuadrature
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false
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

private abbrev cert := Shape124NominalFourData.certificate
local notation "F" => (124/45:ℝ)
local notation "eta" => (3/2:ℝ)
local notation "c" => NominalLogCost.cost

private theorem cost_mem : c ∈ Icc (34906425215921/250000000000000) (27925140172737/200000000000000) := by
  convert NominalLogCost.cost_bounds using 1
  norm_num

private theorem outer_lower : (2657/10000) < PairArea.bandArea F eta 1 3 cert.high13.lower.upper.x cert.high13.upper.lower.x (NormalizedPairArea.gain F eta 1 cert.zHi) := by
  have h := RationalPairQuadrature.bandArea_bounds cert.parameter eta 1 3 cert.zHi 40
    cert.high13.lower.upper.positive (by change (28502672033/62500000000)≤(10659944691653/10000000000000); norm_num)
    cert.high13.lower.upper.powerLo_pos cert.high13.upper.lower.powerLo_pos cert.high13.lower.upper.power cert.high13.upper.lower.power
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(10659944691653/10000000000000)/(40+1)≤1/2; norm_num)
  apply lt_of_lt_of_le ?_ h.1
  change (2657/10000) < areaLower (124/45) (3/2) 1 3 (83508755901/1000000000000) 40 (28502672033/62500000000) (10659944691653/10000000000000) (448880672526235490693/3906250000000000000000) (114913452166716285617409/1000000000000000000000000) (47702407913094555006741/40000000000000000000000) (596280098913681937584263/500000000000000000000000)
  norm_num [areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem outer_upper : PairArea.bandArea F eta 1 3 cert.low13.lower.lower.x cert.low13.upper.upper.x (NormalizedPairArea.gain F eta 1 cert.outerTest) < (26571/100000) := by
  have h := RationalPairQuadrature.bandArea_bounds cert.parameter eta 1 3 cert.outerTest 40
    cert.low13.lower.lower.positive (by change (4560427439161/10000000000000)≤(2131988957709/2000000000000); norm_num)
    cert.low13.lower.lower.powerLo_pos cert.low13.upper.upper.powerLo_pos cert.low13.lower.lower.power cert.low13.upper.upper.power
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(2131988957709/2000000000000)/(40+1)≤1/2; norm_num)
  apply lt_of_le_of_lt h.2
  change areaUpper (124/45) (3/2) 1 3 (417543769/5000000000) 40 (4560427439161/10000000000000) (2131988957709/2000000000000) (114913446187098075298551/1000000000000000000000000) (14364180773387259412319/125000000000000000000000) (1192560227696485718285773/1000000000000000000000000) (596280113848242859142887/500000000000000000000000) < (26571/100000)
  norm_num [areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

def middleShadow : ℝ := (6942934595801/100000000000000)

private theorem middle_upper : PairArea.bandArea F eta 1 2 cert.rectangle.pair12.lower.lower.x cert.rectangle.pair12.upper.upper.x (NormalizedPairArea.gain F eta 1 middleShadow) < (2703/10000) := by
  have h := RationalPairQuadrature.bandArea_bounds cert.parameter eta 1 2 middleShadow 40
    cert.rectangle.pair12.lower.lower.positive (by change (1187142647961/2000000000000)≤(15595960955867/10000000000000); norm_num)
    cert.rectangle.pair12.lower.lower.powerLo_pos cert.rectangle.pair12.upper.upper.powerLo_pos cert.rectangle.pair12.lower.lower.power cert.rectangle.pair12.upper.upper.power
    RationalScaleBounds.shape124_nonresonant
    (by change (124/45:ℝ)*(15595960955867/10000000000000)/(40+1)≤1/2; norm_num)
  apply lt_of_le_of_lt h.2
  change areaUpper (124/45) (3/2) 1 2 (6942934595801/100000000000000) 40 (1187142647961/2000000000000) (15595960955867/10000000000000) (237570232669963561143253/1000000000000000000000000) (118785116334981780571627/500000000000000000000000) (3402950820088239088733153/1000000000000000000000000) (1701475410044119544366577/500000000000000000000000) < (2703/10000)
  norm_num [areaLower,areaUpper,durationLower,durationUpper,primitiveLower,primitiveUpper,tailPrimitiveLower,tailPrimitiveUpper,thetaIntegralLower,thetaIntegralUpper,RationalScaleBounds.rationalPrimitive,RationalThetaBounds.primitive,RationalThetaBounds.primitiveTerm,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem middle_left : middleShadow ≤ NormalizedPairArea.curve F eta 1 2 cert.rectangle.pair12.lower.lower.x := by
  have h := RationalPairQuadrature.curve_bounds cert.parameter 40 (by norm_num : (1:ℝ)≤2)
    cert.rectangle.pair12.lower.lower.positive cert.rectangle.pair12.lower.lower.powerLo_pos.le cert.rectangle.pair12.lower.lower.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(1187142647961/2000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(1187142647961/2000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) (3/2) 1 2 40 (1187142647961/2000000000000); norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (6942934595801/100000000000000) ≤ curveLower (124/45) (3/2) 1 2 40 (1187142647961/2000000000000) (237570232669963561143253/1000000000000000000000000)
  norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

private theorem middle_right : middleShadow ≤ NormalizedPairArea.curve F eta 1 2 cert.rectangle.pair12.upper.upper.x := by
  have h := RationalPairQuadrature.curve_bounds cert.parameter 40 (by norm_num : (1:ℝ)≤2)
    cert.rectangle.pair12.upper.upper.positive cert.rectangle.pair12.upper.upper.powerLo_pos.le cert.rectangle.pair12.upper.upper.power
    (by change 0<RationalPowerBounds.expLower 40 ((124/45)*(15595960955867/10000000000000)); norm_num [RationalPowerBounds.expLower,Finset.sum_range_succ,Nat.factorial_succ])
    (by change (124/45:ℝ)*(15595960955867/10000000000000)/(40+1)≤1/2; norm_num)
    (by change 0≤coefficientLower (124/45) (3/2) 1 2 40 (15595960955867/10000000000000); norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ])
  apply le_trans ?_ h.1
  change (6942934595801/100000000000000) ≤ curveLower (124/45) (3/2) 1 2 40 (15595960955867/10000000000000) (3402950820088239088733153/1000000000000000000000000)
  norm_num [curveLower,fluxLower,coefficientLower,RationalPowerBounds.expUpper,RationalPowerBounds.expLower,RationalThetaBounds.poly,RationalThetaBounds.term,ascPochhammer_succ_eval,Finset.sum_range_succ,Nat.factorial_succ]

def outerArea (z : ℝ) : ℝ := area13 F eta (NormalizedPairArea.gain F eta 1 z)
  (FourThresholdShooting.a F eta c (NormalizedPairArea.gain F eta 1 z))
  (FourThresholdShooting.b F eta c (NormalizedPairArea.gain F eta 1 z))

def middleArea (z : ℝ) : ℝ := area12 F eta (NormalizedPairArea.gain F eta 1 z)
  (CertifiedNNTransition.auxiliary F eta c)
  (FourThresholdShooting.u F eta c (NormalizedPairArea.gain F eta 1 z))
  (FourThresholdShooting.beta F eta c (NormalizedPairArea.gain F eta 1 z))

private theorem base_lt : max (PairCost.meanReward eta 1) (PairCost.meanReward eta 3) <
    NormalizedPairArea.gain F eta 1 cert.zLo := by
  have h := mul_pos (NormalizedPairArea.qScale_pos cert.parameter) cert.zLo_pos
  norm_num [PairCost.meanReward,NormalizedPairArea.gain]
  linarith

/-- The exact three strict margins printed for the nominal four-threshold
certificate, valid for every gain in its certified shooting box. -/
theorem margins {z : ℝ} (hz : z ∈ Icc cert.zLo cert.zHi) :
    1260/10000 < outerArea z-c ∧ 135/10000 < 2*c-outerArea z ∧
      89/10000 < 2*c-middleArea z := by
  have hm := (gain_strictMono cert.parameter eta 1).monotone
  have hg := show NormalizedPairArea.gain F eta 1 z ∈
    Icc (NormalizedPairArea.gain F eta 1 cert.zLo) (NormalizedPairArea.gain F eta 1 cert.zHi)
    from ⟨hm hz.1,hm hz.2⟩
  have ho := cert.ordered_actual cost_mem hg
  have hp : NormalizedPairArea.gain F eta 1 cert.zHi ≤
      PairArea.curve F eta 1 3 (PairArea.peak eta 1 3) :=
    (cert.high13.toActual cert.parameter).lower_right.le.trans
      (PairArea.curve_le_peak cert.parameter cert.premium (by norm_num) (by norm_num)
        cert.high13.lower.upper.positive.le)
  have harea := FourThresholdAreaBounds.area13_between_endpoint_areas ho hg base_lt hp
  have hlo := outer_lower.trans_le (CertifiedPairBrackets.bandArea_le_area cert.parameter cert.premium
    (by norm_num) (by norm_num) (base_lt.trans (gain_strictMono cert.parameter eta 1 cert.gain_order))
    cert.high13.lower.upper.positive (cert.high13.lower_peak.trans cert.high13.upper_peak).le)
  have hhi := (upper_of_box cert.parameter cert.premium (by norm_num) (by norm_num) cert.low13 le_rfl
    cert.outerTest_le cert.outerTest_left cert.outerTest_right).trans_lt outer_upper
  have hout : (2657/10000:ℝ)<outerArea z ∧ outerArea z<26571/100000 :=
    ⟨hlo.trans_le harea.1,harea.2.trans_lt hhi⟩
  have hw := (cert.pair23 c cost_mem).2
  have hwz : cert.zLo-cert.wHi ≤ z-NormalizedPairCertificate.value F c eta 2 3 := sub_le_sub hz.1 hw.2
  have hmarea := (upper_of_box cert.parameter cert.premium (by norm_num) (by norm_num)
    cert.rectangle.pair12 hwz (by norm_num [middleShadow,Shape124NominalFourData.certificate])
    middle_left middle_right).trans_lt middle_upper
  have he : middleArea z = PairArea.area F eta 1 2
      (NormalizedPairArea.gain F eta 1 (z-NormalizedPairCertificate.value F c eta 2 3)) := by
    rw [middleArea,ContactTransition.area12_eq_bandArea,
      ← PairArea.area_eq_bandArea_of_roots ho.parameter ho.premium (by norm_num) (by norm_num)
        ho.u_pos (CompatibleBiasStrip.lower_peaks ho).1 (CompatibleBiasStrip.lower_peaks ho).2
        ho.u_root ho.beta_root, auxiliary_eq cert.parameter, gain_sub_scale]
  rw [← he] at hmarea
  have hc := NominalLogCost.cost_bounds
  constructor
  · linarith [hout.1,hc.2]
  constructor
  · linarith [hout.2,hc.1]
  · linarith [hc.1]

/-- The two actual optimal adjacent bands overlap at x=3/4. -/
theorem adjacent_bands_contain :
    (PairPremiumRegularity.lower F c 1 2 eta < 3/4 ∧
      3/4 < PairPremiumRegularity.upper F c 1 2 eta) ∧
    (PairPremiumRegularity.lower F c 2 3 eta < 3/4 ∧
      3/4 < PairPremiumRegularity.upper F c 2 3 eta) := by
  have h12 := Shape124NominalPairs.pair12_tube c cost_mem
  have h23 := Shape124NominalPairs.pair23_tube c cost_mem
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith [h12.2.2.1.2]
  · linarith [h12.2.2.2.1]
  · linarith [h23.2.2.1.2]
  · linarith [h23.2.2.2.1]

/-- In particular the actual calibrated four-threshold optimum satisfies
all three printed strict margins. -/
theorem exists_calibrated_with_margins :
    ∃ z ∈ Ioo cert.zLo cert.zHi, Calibration F eta c z ∧
      1260/10000 < outerArea z-c ∧ 135/10000 < 2*c-outerArea z ∧
      89/10000 < 2*c-middleArea z := by
  obtain ⟨z,hz,H⟩ := cert.calibrated cost_mem
  exact ⟨z,hz,H,margins ⟨hz.1.le,hz.2.le⟩⟩

end ItoPort.Shape124NominalMargins
