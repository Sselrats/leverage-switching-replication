import ItoPort.AdjacentIntervalCertificate
import ItoPort.Shape124NumericKernel
import ItoPort.ShapeTwoNormalizedQuadrature

/-! Finite rational witnesses for the explicit adjacent cost interval.
Python supplies candidates only; every power, series and scalar comparison
below is checked by Lean norm_num. -/
noncomputable section
namespace ItoPort.Shape124AdjacentPair2Data
open Switching Set Shape124NumericKernel RationalPairQuadrature AdjacentIntervalCertificate
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

private def p0 : Point := ⟨(3/5), (244727878557087240305913/1000000000000000000000000), (122363939278543620152957/500000000000000000000000)⟩
private theorem p0_valid : p0.Valid := by norm_num [Point.Valid, p0]

private theorem p0_curve : NormalizedPairArea.curve (124/45) (3/2) 2 3 (3/5) ∈ Icc (3977811111453/100000000000000) (124306597233/3125000000000) := by
  have h := Point.curve_bounds p0_valid 40 (3/2) 2 3 (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, p0, Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [p0])
    (by norm_num [coefficientLower, p0, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p1 : Point := ⟨(64343/125000), (80212820884678148234147/500000000000000000000000), (32085128353871259293659/200000000000000000000000)⟩
private theorem p1_valid : p1.Valid := by norm_num [Point.Valid, p1]

private theorem p1_curve : NormalizedPairArea.curve (124/45) (3/2) 2 3 (64343/125000) ∈ Icc (473258969753/12500000000000) (3786071758027/100000000000000) := by
  have h := Point.curve_bounds p1_valid 40 (3/2) 2 3 (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, p1, Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [p1])
    (by norm_num [coefficientLower, p1, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p2 : Point := ⟨(684377/1000000), (351679732271804933273177/1000000000000000000000000), (175839866135902466636589/500000000000000000000000)⟩
private theorem p2_valid : p2.Valid := by norm_num [Point.Valid, p2]

private theorem p2_curve : NormalizedPairArea.curve (124/45) (3/2) 2 3 (684377/1000000) ∈ Icc (3786068319643/100000000000000) (1893034159823/50000000000000) := by
  have h := Point.curve_bounds p2_valid 40 (3/2) 2 3 (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, p2, Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [p2])
    (by norm_num [coefficientLower, p2, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private theorem p1_flux : NormalizedPairArea.flux (124/45) (64343/125000) ∈ Icc (3883899839723/100000000000000) (1941949919863/50000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := (124/45)) (by norm_num) 40 p1_valid.1 p1_valid.2.1.le (Point.power_bounds p1_valid)
    (by norm_num [p1, RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [p1])
  exact ⟨le_trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private theorem p2_flux : NormalizedPairArea.flux (124/45) (684377/1000000) ∈ Icc (2667521574131/50000000000000) (1067008629653/20000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := (124/45)) (by norm_num) 40 p2_valid.1 p2_valid.2.1.le (Point.power_bounds p2_valid)
    (by norm_num [p2, RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [p2])
  exact ⟨le_trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p3 : Point := ⟨(17/25), (21594791798401874225543/62500000000000000000000), (345516668774429987608689/1000000000000000000000000)⟩
private theorem p3_valid : p3.Valid := by norm_num [Point.Valid, p3]

private theorem p3_flux : NormalizedPairArea.flux (124/45) (17/25) ∈ Icc (5305149839577/100000000000000) (265257491979/5000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := (124/45)) (by norm_num) 40 p3_valid.1 p3_valid.2.1.le (Point.power_bounds p3_valid)
    (by norm_num [p3, RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [p3])
  exact ⟨le_trans (by norm_num [p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p4 : Point := ⟨(13/25), (164980051863500317808313/1000000000000000000000000), (82490025931750158904157/500000000000000000000000)⟩
private theorem p4_valid : p4.Valid := by norm_num [Point.Valid, p4]

private theorem p4_curve : NormalizedPairArea.curve (124/45) (3/2) 2 3 (13/25) ∈ Icc (3808683569903/100000000000000) (1904341784953/50000000000000) := by
  have h := Point.curve_bounds p4_valid 40 (3/2) 2 3 (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, p4, Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [p4])
    (by norm_num [coefficientLower, p4, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p4, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p4, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p5 : Point := ⟨(579550466674253/1125899906842624), (16042582866751185393011/100000000000000000000000), (160425828667511853930111/1000000000000000000000000)⟩
private theorem p5_valid : p5.Valid := by norm_num [Point.Valid, p5]

private def p6 : Point := ⟨(1541077813102353/2251799813685248), (351678356407053481925291/1000000000000000000000000), (87919589101763370481323/250000000000000000000000)⟩
private theorem p6_valid : p6.Valid := by norm_num [Point.Valid, p6]

private theorem top_area : 2*(233/100000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (579550466674253/1125899906842624) (1541077813102353/2251799813685248) (NormalizedPairArea.gain (124/45) (3/2) 2 (23946075332375/632477955070627)) := by
  have h := Point.bandArea_bounds p5_valid p6_valid 40 (3/2) 2 3 (23946075332375/632477955070627) (by norm_num [p5, p6]) (by norm_num [p6])
  exact le_trans (by norm_num [p5, p6, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def top : Test (124/45) (3/2) 2 3 (233/100000) where
  level := (23946075332375/632477955070627)
  left := (579550466674253/1125899906842624)
  right := (1541077813102353/2251799813685248)
  level_pos := by norm_num
  below_peak := by
    norm_num [PairArea.peak]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num
  ordered := by norm_num
  area_lower := top_area

private def p7 : Point := ⟨(2525401629223399/4503599627370496), (101553211219015268413119/500000000000000000000000), (203106422438030536826239/1000000000000000000000000)⟩
private theorem p7_valid : p7.Valid := by norm_num [Point.Valid, p7]

private def p8 : Point := ⟨(1439060415663507/2251799813685248), (291192477131029799441673/1000000000000000000000000), (145596238565514899720837/500000000000000000000000)⟩
private theorem p8_valid : p8.Valid := by norm_num [Point.Valid, p8]

private theorem tail_area : 2*(229715335467/1000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (2525401629223399/4503599627370496) (1439060415663507/2251799813685248) (NormalizedPairArea.gain (124/45) (3/2) 2 (5673311865429319/144115188075855872)) := by
  have h := Point.bandArea_bounds p7_valid p8_valid 40 (3/2) 2 3 (5673311865429319/144115188075855872) (by norm_num [p7, p8]) (by norm_num [p8])
  exact le_trans (by norm_num [p7, p8, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def tail : Test (124/45) (3/2) 2 3 (229715335467/1000000000000000) where
  level := (5673311865429319/144115188075855872)
  left := (2525401629223399/4503599627370496)
  right := (1439060415663507/2251799813685248)
  level_pos := by norm_num
  below_peak := by
    norm_num [PairArea.peak]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num
  ordered := by norm_num
  area_lower := tail_area

private def p9 : Point := ⟨(2318202270910591/4503599627370496), (3208518114955458312893/20000000000000000000000), (160425905747772915644651/1000000000000000000000000)⟩
private theorem p9_valid : p9.Valid := by norm_num [Point.Valid, p9]

private def p10 : Point := ⟨(770538807720935/1125899906842624), (8791955802827172428399/25000000000000000000000), (351678232113086897135961/1000000000000000000000000)⟩
private theorem p10_valid : p10.Valid := by norm_num [Point.Valid, p10]

private theorem row0_area : 2*(233/100000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (2318202270910591/4503599627370496) (770538807720935/1125899906842624) (NormalizedPairArea.gain (124/45) (3/2) 2 (2728153198919339/72057594037927936)) := by
  have h := Point.bandArea_bounds p9_valid p10_valid 40 (3/2) 2 3 (2728153198919339/72057594037927936) (by norm_num [p9, p10]) (by norm_num [p10])
  exact le_trans (by norm_num [p9, p10, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row0 : Cell := ⟨(2306183672263271/1000000000000000000), (233/100000), (2728153198919339/72057594037927936), (2318202270910591/4503599627370496), (770538807720935/1125899906842624)⟩
private theorem row0_valid : row0.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row0]
  level_pos := by norm_num [row0]
  below_peak := by
    norm_num [PairArea.peak, row0]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row0]
  ordered := by norm_num [row0]
  area_lower := row0_area
  error_check := by norm_num [row0]

private def p11 : Point := ⟨(579881148081905/1125899906842624), (2510596688420350265377/15625000000000000000000), (160678188058902416984129/1000000000000000000000000)⟩
private theorem p11_valid : p11.Valid := by norm_num [Point.Valid, p11]

private def p12 : Point := ⟨(3080861937553183/4503599627370496), (43908969244087243363121/125000000000000000000000), (351271753952697946904969/1000000000000000000000000)⟩
private theorem p12_valid : p12.Valid := by norm_num [Point.Valid, p12]

private theorem row1_area : 2*(2306183672263271/1000000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (579881148081905/1125899906842624) (3080861937553183/4503599627370496) (NormalizedPairArea.gain (124/45) (3/2) 2 (5458178500260405/144115188075855872)) := by
  have h := Point.bandArea_bounds p11_valid p12_valid 40 (3/2) 2 3 (5458178500260405/144115188075855872) (by norm_num [p11, p12]) (by norm_num [p12])
  exact le_trans (by norm_num [p11, p12, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row1 : Cell := ⟨(2275040568725539/1000000000000000000), (2306183672263271/1000000000000000000), (5458178500260405/144115188075855872), (579881148081905/1125899906842624), (3080861937553183/4503599627370496)⟩
private theorem row1_valid : row1.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row1]
  level_pos := by norm_num [row1]
  below_peak := by
    norm_num [PairArea.peak, row1]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row1]
  ordered := by norm_num [row1]
  area_lower := row1_area
  error_check := by norm_num [row1]

private def p13 : Point := ⟨(2321267390265393/4503599627370496), (161011077899876098414653/1000000000000000000000000), (80505538949938049207327/500000000000000000000000)⟩
private theorem p13_valid : p13.Valid := by norm_num [Point.Valid, p13]

private def p14 : Point := ⟨(3079157206985027/4503599627370496), (350736419796318141829483/1000000000000000000000000), (87684104949079535457371/250000000000000000000000)⟩
private theorem p14_valid : p14.Valid := by norm_num [Point.Valid, p14]

private theorem row2_area : 2*(2275040568725539/1000000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (2321267390265393/4503599627370496) (3079157206985027/4503599627370496) (NormalizedPairArea.gain (124/45) (3/2) 2 (2730318290446457/72057594037927936)) := by
  have h := Point.bandArea_bounds p13_valid p14_valid 40 (3/2) 2 3 (2730318290446457/72057594037927936) (by norm_num [p13, p14]) (by norm_num [p14])
  exact le_trans (by norm_num [p13, p14, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row2 : Cell := ⟨(1117235494834483/500000000000000000), (2275040568725539/1000000000000000000), (2730318290446457/72057594037927936), (2321267390265393/4503599627370496), (3079157206985027/4503599627370496)⟩
private theorem row2_valid : row2.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row2]
  level_pos := by norm_num [row2]
  below_peak := by
    norm_num [PairArea.peak, row2]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row2]
  ordered := by norm_num [row2]
  area_lower := row2_area
  error_check := by norm_num [row2]

private def p15 : Point := ⟨(2323561505594865/4503599627370496), (4036248591291311211587/25000000000000000000000), (161449943651652448463481/1000000000000000000000000)⟩
private theorem p15_valid : p15.Valid := by norm_num [Point.Valid, p15]

private def p16 : Point := ⟨(3076912870787223/4503599627370496), (175016213520173259925741/500000000000000000000000), (350032427040346519851483/1000000000000000000000000)⟩
private theorem p16_valid : p16.Valid := by norm_num [Point.Valid, p16]

private theorem row3_area : 2*(1117235494834483/500000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (2323561505594865/4503599627370496) (3076912870787223/4503599627370496) (NormalizedPairArea.gain (124/45) (3/2) 2 (5463856081988939/144115188075855872)) := by
  have h := Point.bandArea_bounds p15_valid p16_valid 40 (3/2) 2 3 (5463856081988939/144115188075855872) (by norm_num [p15, p16]) (by norm_num [p16])
  exact le_trans (by norm_num [p15, p16, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row3 : Cell := ⟨(1090943289367381/500000000000000000), (1117235494834483/500000000000000000), (5463856081988939/144115188075855872), (2323561505594865/4503599627370496), (3076912870787223/4503599627370496)⟩
private theorem row3_valid : row3.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row3]
  level_pos := by norm_num [row3]
  below_peak := by
    norm_num [PairArea.peak, row3]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row3]
  ordered := by norm_num [row3]
  area_lower := row3_area
  error_check := by norm_num [row3]

private def p17 : Point := ⟨(581644089719993/1125899906842624), (20253480605282806946793/125000000000000000000000), (32405568968452491114869/200000000000000000000000)⟩
private theorem p17_valid : p17.Valid := by norm_num [Point.Valid, p17]

private def p18 : Point := ⟨(3073962866626523/4503599627370496), (174554226973498431382729/500000000000000000000000), (349108453946996862765459/1000000000000000000000000)⟩
private theorem p18_valid : p18.Valid := by norm_num [Point.Valid, p18]

private theorem row4_area : 2*(1090943289367381/500000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (581644089719993/1125899906842624) (3073962866626523/4503599627370496) (NormalizedPairArea.gain (124/45) (3/2) 2 (170876846063571/4503599627370496)) := by
  have h := Point.bandArea_bounds p17_valid p18_valid 40 (3/2) 2 3 (170876846063571/4503599627370496) (by norm_num [p17, p18]) (by norm_num [p18])
  exact le_trans (by norm_num [p17, p18, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row4 : Cell := ⟨(1057090484602727/500000000000000000), (1090943289367381/500000000000000000), (170876846063571/4503599627370496), (581644089719993/1125899906842624), (3073962866626523/4503599627370496)⟩
private theorem row4_valid : row4.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row4]
  level_pos := by norm_num [row4]
  below_peak := by
    norm_num [PairArea.peak, row4]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row4]
  ordered := by norm_num [row4]
  area_lower := row4_area
  error_check := by norm_num [row4]

private def p19 : Point := ⟨(2330529727856267/4503599627370496), (162787639835220702978403/1000000000000000000000000), (40696909958805175744601/250000000000000000000000)⟩
private theorem p19_valid : p19.Valid := by norm_num [Point.Valid, p19]

private def p20 : Point := ⟨(383761694946721/562949953421312), (347898903031778327874709/1000000000000000000000000), (34789890303177832787471/100000000000000000000000)⟩
private theorem p20_valid : p20.Valid := by norm_num [Point.Valid, p20]

private theorem row5_area : 2*(1057090484602727/500000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (2330529727856267/4503599627370496) (383761694946721/562949953421312) (NormalizedPairArea.gain (124/45) (3/2) 2 (2736761118399109/72057594037927936)) := by
  have h := Point.bandArea_bounds p19_valid p20_valid 40 (3/2) 2 3 (2736761118399109/72057594037927936) (by norm_num [p19, p20]) (by norm_num [p20])
  exact le_trans (by norm_num [p19, p20, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row5 : Cell := ⟨(2027770368817921/1000000000000000000), (1057090484602727/500000000000000000), (2736761118399109/72057594037927936), (2330529727856267/4503599627370496), (383761694946721/562949953421312)⟩
private theorem row5_valid : row5.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row5]
  level_pos := by norm_num [row5]
  below_peak := by
    norm_num [PairArea.peak, row5]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row5]
  ordered := by norm_num [row5]
  area_lower := row5_area
  error_check := by norm_num [row5]

private def p21 : Point := ⟨(1167849388028059/2251799813685248), (163784494175093515762353/1000000000000000000000000), (81892247087546757881177/500000000000000000000000)⟩
private theorem p21_valid : p21.Valid := by norm_num [Point.Valid, p21]

private def p22 : Point := ⟨(3065032765231131/4503599627370496), (346320925861159587315833/1000000000000000000000000), (173160462930579793657917/500000000000000000000000)⟩
private theorem p22_valid : p22.Valid := by norm_num [Point.Valid, p22]

private theorem row6_area : 2*(2027770368817921/1000000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (1167849388028059/2251799813685248) (3065032765231131/4503599627370496) (NormalizedPairArea.gain (124/45) (3/2) 2 (5480582686632217/144115188075855872)) := by
  have h := Point.bandArea_bounds p21_valid p22_valid 40 (3/2) 2 3 (5480582686632217/144115188075855872) (by norm_num [p21, p22]) (by norm_num [p22])
  exact le_trans (by norm_num [p21, p22, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row6 : Cell := ⟨(1918766219317301/1000000000000000000), (2027770368817921/1000000000000000000), (5480582686632217/144115188075855872), (1167849388028059/2251799813685248), (3065032765231131/4503599627370496)⟩
private theorem row6_valid : row6.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row6]
  level_pos := by norm_num [row6]
  below_peak := by
    norm_num [PairArea.peak, row6]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row6]
  ordered := by norm_num [row6]
  area_lower := row6_area
  error_check := by norm_num [row6]

private def p23 : Point := ⟨(585607860955849/1125899906842624), (82544356652492438703377/500000000000000000000000), (33017742660996975481351/200000000000000000000000)⟩
private theorem p23_valid : p23.Valid := by norm_num [Point.Valid, p23]

private def p24 : Point := ⟨(3058438304486079/4503599627370496), (68854319496931082828611/200000000000000000000000), (21516974842790963383941/62500000000000000000000)⟩
private theorem p24_valid : p24.Valid := by norm_num [Point.Valid, p24]

private theorem row7_area : 2*(1918766219317301/1000000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (585607860955849/1125899906842624) (3058438304486079/4503599627370496) (NormalizedPairArea.gain (124/45) (3/2) 2 (5489638123845637/144115188075855872)) := by
  have h := Point.bandArea_bounds p23_valid p24_valid 40 (3/2) 2 3 (5489638123845637/144115188075855872) (by norm_num [p23, p24]) (by norm_num [p24])
  exact le_trans (by norm_num [p23, p24, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row7 : Cell := ⟨(27865154078497/15625000000000000), (1918766219317301/1000000000000000000), (5489638123845637/144115188075855872), (585607860955849/1125899906842624), (3058438304486079/4503599627370496)⟩
private theorem row7_valid : row7.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row7]
  level_pos := by norm_num [row7]
  below_peak := by
    norm_num [PairArea.peak, row7]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row7]
  ordered := by norm_num [row7]
  area_lower := row7_area
  error_check := by norm_num [row7]

private def p25 : Point := ⟨(73473632170609/140737488355328), (166788652307344746466263/1000000000000000000000000), (20848581538418093308283/125000000000000000000000)⟩
private theorem p25_valid : p25.Valid := by norm_num [Point.Valid, p25]

private def p26 : Point := ⟨(3049887968778611/4503599627370496), (34162597722058048490651/100000000000000000000000), (341625977220580484906511/1000000000000000000000000)⟩
private theorem p26_valid : p26.Valid := by norm_num [Point.Valid, p26]

private theorem row8_area : 2*(27865154078497/15625000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (73473632170609/140737488355328) (3049887968778611/4503599627370496) (NormalizedPairArea.gain (124/45) (3/2) 2 (687641920742249/18014398509481984)) := by
  have h := Point.bandArea_bounds p25_valid p26_valid 40 (3/2) 2 3 (687641920742249/18014398509481984) (by norm_num [p25, p26]) (by norm_num [p26])
  exact le_trans (by norm_num [p25, p26, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row8 : Cell := ⟨(1618600854895633/1000000000000000000), (27865154078497/15625000000000000), (687641920742249/18014398509481984), (73473632170609/140737488355328), (3049887968778611/4503599627370496)⟩
private theorem row8_valid : row8.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row8]
  level_pos := by norm_num [row8]
  below_peak := by
    norm_num [PairArea.peak, row8]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row8]
  ordered := by norm_num [row8]
  area_lower := row8_area
  error_check := by norm_num [row8]

private def p27 : Point := ⟨(2362386568686933/4503599627370496), (168993133040222040141933/1000000000000000000000000), (84496566520111020070967/500000000000000000000000)⟩
private theorem p27_valid : p27.Valid := by norm_num [Point.Valid, p27]

private def p28 : Point := ⟨(1519437277200129/2251799813685248), (338237374744943250400121/1000000000000000000000000), (169118687372471625200061/500000000000000000000000)⟩
private theorem p28_valid : p28.Valid := by norm_num [Point.Valid, p28]

private theorem row9_area : 2*(1618600854895633/1000000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (2362386568686933/4503599627370496) (1519437277200129/2251799813685248) (NormalizedPairArea.gain (124/45) (3/2) 2 (5515538137933629/144115188075855872)) := by
  have h := Point.bandArea_bounds p27_valid p28_valid 40 (3/2) 2 3 (5515538137933629/144115188075855872) (by norm_num [p27, p28]) (by norm_num [p28])
  exact le_trans (by norm_num [p27, p28, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row9 : Cell := ⟨(1423459078668683/1000000000000000000), (1618600854895633/1000000000000000000), (5515538137933629/144115188075855872), (2362386568686933/4503599627370496), (1519437277200129/2251799813685248)⟩
private theorem row9_valid : row9.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row9]
  level_pos := by norm_num [row9]
  below_peak := by
    norm_num [PairArea.peak, row9]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row9]
  ordered := by norm_num [row9]
  area_lower := row9_area
  error_check := by norm_num [row9]

private def p29 : Point := ⟨(594178295451541/1125899906842624), (171832228770037174365729/1000000000000000000000000), (17183222877003717436573/100000000000000000000000)⟩
private theorem p29_valid : p29.Valid := by norm_num [Point.Valid, p29]

private def p30 : Point := ⟨(3024812433605221/4503599627370496), (13357679130833436897897/40000000000000000000000), (166970989135417961223713/500000000000000000000000)⟩
private theorem p30_valid : p30.Valid := by norm_num [Point.Valid, p30]

private theorem row10_area : 2*(1423459078668683/1000000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (594178295451541/1125899906842624) (3024812433605221/4503599627370496) (NormalizedPairArea.gain (124/45) (3/2) 2 (1383315412893179/36028797018963968)) := by
  have h := Point.bandArea_bounds p29_valid p30_valid 40 (3/2) 2 3 (1383315412893179/36028797018963968) (by norm_num [p29, p30]) (by norm_num [p30])
  exact le_trans (by norm_num [p29, p30, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row10 : Cell := ⟨(300130628433869/250000000000000000), (1423459078668683/1000000000000000000), (1383315412893179/36028797018963968), (594178295451541/1125899906842624), (3024812433605221/4503599627370496)⟩
private theorem row10_valid : row10.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row10]
  level_pos := by norm_num [row10]
  below_peak := by
    norm_num [PairArea.peak, row10]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row10]
  ordered := by norm_num [row10]
  area_lower := row10_area
  error_check := by norm_num [row10]

private def p31 : Point := ⟨(2394773746455011/4503599627370496), (175454333995696232490747/1000000000000000000000000), (43863583498924058122687/250000000000000000000000)⟩
private theorem p31_valid : p31.Valid := by norm_num [Point.Valid, p31]

private def p32 : Point := ⟨(751766540164385/1125899906842624), (328571043304304249385319/1000000000000000000000000), (8214276082607606234633/25000000000000000000000)⟩
private theorem p32_valid : p32.Valid := by norm_num [Point.Valid, p32]

private theorem row11_area : 2*(300130628433869/250000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (2394773746455011/4503599627370496) (751766540164385/1125899906842624) (NormalizedPairArea.gain (124/45) (3/2) 2 (5554560131767137/144115188075855872)) := by
  have h := Point.bandArea_bounds p31_valid p32_valid 40 (3/2) 2 3 (5554560131767137/144115188075855872) (by norm_num [p31, p32]) (by norm_num [p32])
  exact le_trans (by norm_num [p31, p32, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row11 : Cell := ⟨(239430102497451/250000000000000000), (300130628433869/250000000000000000), (5554560131767137/144115188075855872), (2394773746455011/4503599627370496), (751766540164385/1125899906842624)⟩
private theorem row11_valid : row11.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row11]
  level_pos := by norm_num [row11]
  below_peak := by
    norm_num [PairArea.peak, row11]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row11]
  ordered := by norm_num [row11]
  area_lower := row11_area
  error_check := by norm_num [row11]

private def p33 : Point := ⟨(2417184467354047/4503599627370496), (90008012382745798470229/500000000000000000000000), (180016024765491596940459/1000000000000000000000000)⟩
private theorem p33_valid : p33.Valid := by norm_num [Point.Valid, p33]

private def p34 : Point := ⟨(1492508267235669/2251799813685248), (321974786162059123829943/1000000000000000000000000), (40246848270257390478743/125000000000000000000000)⟩
private theorem p34_valid : p34.Valid := by norm_num [Point.Valid, p34]

private theorem row12_area : 2*(239430102497451/250000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (2417184467354047/4503599627370496) (1492508267235669/2251799813685248) (NormalizedPairArea.gain (124/45) (3/2) 2 (697419860973005/18014398509481984)) := by
  have h := Point.bandArea_bounds p33_valid p34_valid 40 (3/2) 2 3 (697419860973005/18014398509481984) (by norm_num [p33, p34]) (by norm_num [p34])
  exact le_trans (by norm_num [p33, p34, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row12 : Cell := ⟨(709542572014119/1000000000000000000), (239430102497451/250000000000000000), (697419860973005/18014398509481984), (2417184467354047/4503599627370496), (1492508267235669/2251799813685248)⟩
private theorem row12_valid : row12.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row12]
  level_pos := by norm_num [row12]
  below_peak := by
    norm_num [PairArea.peak, row12]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row12]
  ordered := by norm_num [row12]
  area_lower := row12_area
  error_check := by norm_num [row12]

private def p35 : Point := ⟨(2444414410048193/4503599627370496), (185659448583330991922109/1000000000000000000000000), (18565944858333099192211/100000000000000000000000)⟩
private theorem p35_valid : p35.Valid := by norm_num [Point.Valid, p35]

private def p36 : Point := ⟨(369772949017917/562949953421312), (314062171609350410481347/1000000000000000000000000), (78515542902337602620337/250000000000000000000000)⟩
private theorem p36_valid : p36.Valid := by norm_num [Point.Valid, p36]

private theorem row13_area : 2*(709542572014119/1000000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (2444414410048193/4503599627370496) (369772949017917/562949953421312) (NormalizedPairArea.gain (124/45) (3/2) 2 (21902512857241/562949953421312)) := by
  have h := Point.bandArea_bounds p35_valid p36_valid 40 (3/2) 2 3 (21902512857241/562949953421312) (by norm_num [p35, p36]) (by norm_num [p36])
  exact le_trans (by norm_num [p35, p36, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row13 : Cell := ⟨(476370821700957/1000000000000000000), (709542572014119/1000000000000000000), (21902512857241/562949953421312), (2444414410048193/4503599627370496), (369772949017917/562949953421312)⟩
private theorem row13_valid : row13.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row13]
  level_pos := by norm_num [row13]
  below_peak := by
    norm_num [PairArea.peak, row13]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row13]
  ordered := by norm_num [row13]
  area_lower := row13_area
  error_check := by norm_num [row13]

private def p37 : Point := ⟨(1238292869309093/2251799813685248), (24058834292038080181011/125000000000000000000000), (192470674336304641448089/1000000000000000000000000)⟩
private theorem p37_valid : p37.Valid := by norm_num [Point.Valid, p37]

private def p38 : Point := ⟨(731606087406531/1125899906842624), (60971667226242868222741/200000000000000000000000), (152429168065607170556853/500000000000000000000000)⟩
private theorem p38_valid : p38.Valid := by norm_num [Point.Valid, p38]

private theorem row14_area : 2*(476370821700957/1000000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (1238292869309093/2251799813685248) (731606087406531/1125899906842624) (NormalizedPairArea.gain (124/45) (3/2) 2 (44033304789307/1125899906842624)) := by
  have h := Point.bandArea_bounds p37_valid p38_valid 40 (3/2) 2 3 (44033304789307/1125899906842624) (by norm_num [p37, p38]) (by norm_num [p38])
  exact le_trans (by norm_num [p37, p38, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row14 : Cell := ⟨(140243998950349/500000000000000000), (476370821700957/1000000000000000000), (44033304789307/1125899906842624), (1238292869309093/2251799813685248), (731606087406531/1125899906842624)⟩
private theorem row14_valid : row14.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row14]
  level_pos := by norm_num [row14]
  below_peak := by
    norm_num [PairArea.peak, row14]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row14]
  ordered := by norm_num [row14]
  area_lower := row14_area
  error_check := by norm_num [row14]

private def p39 : Point := ⟨(39268765903341/70368744177664), (200414016146820827242083/1000000000000000000000000), (50103504036705206810521/250000000000000000000000)⟩
private theorem p39_valid : p39.Valid := by norm_num [Point.Valid, p39]

private def p40 : Point := ⟨(1445102914400949/2251799813685248), (294574108737610307954007/1000000000000000000000000), (36821763592201288494251/125000000000000000000000)⟩
private theorem p40_valid : p40.Valid := by norm_num [Point.Valid, p40]

private theorem row15_area : 2*(140243998950349/500000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 2 3 (39268765903341/70368744177664) (1445102914400949/2251799813685248) (NormalizedPairArea.gain (124/45) (3/2) 2 (2832440244338949/72057594037927936)) := by
  have h := Point.bandArea_bounds p39_valid p40_valid 40 (3/2) 2 3 (2832440244338949/72057594037927936) (by norm_num [p39, p40]) (by norm_num [p40])
  exact le_trans (by norm_num [p39, p40, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row15 : Cell := ⟨(229715335467/1000000000000000), (140243998950349/500000000000000000), (2832440244338949/72057594037927936), (39268765903341/70368744177664), (1445102914400949/2251799813685248)⟩
private theorem row15_valid : row15.Valid (124/45) (3/2) 2 3 (684377/1000000) (3883899839723/100000000000000) (124306597233/3125000000000) (65623/250000) where
  cost_pos := by norm_num [row15]
  level_pos := by norm_num [row15]
  below_peak := by
    norm_num [PairArea.peak, row15]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row15]
  ordered := by norm_num [row15]
  area_lower := row15_area
  error_check := by norm_num [row15]

def certificate : Pair (124/45) (3/2) 2 3 (233/100000) where
  a := (64343/125000)
  b := (684377/1000000)
  delta := (65623/250000)
  q := (3883899839723/100000000000000)
  P := (124306597233/3125000000000)
  parameter := by norm_num [PairArea.peak]
  premium := by norm_num [PairArea.peak]
  nonnegative := by norm_num [PairArea.peak]
  labels := by norm_num [PairArea.peak]
  premium_le := by norm_num [PairArea.peak]
  left_pos := by norm_num [PairArea.peak]
  left_peak := by norm_num [PairArea.peak]
  peak_right := by norm_num [PairArea.peak]
  gap_pos := by norm_num [PairArea.peak]
  flux_pos := by norm_num [PairArea.peak]
  flux_left := le_trans (by norm_num) p1_flux.1
  flux_right := le_trans (by norm_num) p2_flux.1
  peak_upper := by
    norm_num [PairArea.peak]
    exact p0_curve.2
  top := top
  top_left := le_trans p1_curve.2 (by norm_num [top])
  top_right := le_trans p2_curve.2 (by norm_num [top])
  tailCost := (229715335467/1000000000000000)
  radius := (2/25)
  Q := (53051498397/1000000000000)
  tail_pos := by norm_num [PairArea.peak]
  radius_nonneg := by norm_num [PairArea.peak]
  local_left_pos := by norm_num [PairArea.peak]
  local_flux_pos := by norm_num [PairArea.peak]
  local_flux := by
    left
    constructor
    · norm_num [PairArea.peak]
    · norm_num [PairArea.peak]
      exact p3_flux.2.trans (by norm_num)
  tail := tail
  tail_left := by
    norm_num [PairArea.peak]
    exact le_trans p4_curve.2 (by norm_num [tail])
  tail_check := by norm_num [PairArea.peak]
  cells := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]
  cells_valid := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row0_valid
    · exact row1_valid
    · exact row2_valid
    · exact row3_valid
    · exact row4_valid
    · exact row5_valid
    · exact row6_valid
    · exact row7_valid
    · exact row8_valid
    · exact row9_valid
    · exact row10_valid
    · exact row11_valid
    · exact row12_valid
    · exact row13_valid
    · exact row14_valid
    · exact row15_valid
  cover := by
    intro c hc
    by_cases h0 : (2306183672263271/1000000000000000000) ≤ c
    · refine ⟨row0, by simp, ?_⟩
      change (2306183672263271/1000000000000000000) ≤ c ∧ c ≤ (233/100000)
      constructor
      · exact h0
      · exact hc.2
    by_cases h1 : (2275040568725539/1000000000000000000) ≤ c
    · refine ⟨row1, by simp, ?_⟩
      change (2275040568725539/1000000000000000000) ≤ c ∧ c ≤ (2306183672263271/1000000000000000000)
      constructor
      · exact h1
      · linarith [h0]
    by_cases h2 : (1117235494834483/500000000000000000) ≤ c
    · refine ⟨row2, by simp, ?_⟩
      change (1117235494834483/500000000000000000) ≤ c ∧ c ≤ (2275040568725539/1000000000000000000)
      constructor
      · exact h2
      · linarith [h1]
    by_cases h3 : (1090943289367381/500000000000000000) ≤ c
    · refine ⟨row3, by simp, ?_⟩
      change (1090943289367381/500000000000000000) ≤ c ∧ c ≤ (1117235494834483/500000000000000000)
      constructor
      · exact h3
      · linarith [h2]
    by_cases h4 : (1057090484602727/500000000000000000) ≤ c
    · refine ⟨row4, by simp, ?_⟩
      change (1057090484602727/500000000000000000) ≤ c ∧ c ≤ (1090943289367381/500000000000000000)
      constructor
      · exact h4
      · linarith [h3]
    by_cases h5 : (2027770368817921/1000000000000000000) ≤ c
    · refine ⟨row5, by simp, ?_⟩
      change (2027770368817921/1000000000000000000) ≤ c ∧ c ≤ (1057090484602727/500000000000000000)
      constructor
      · exact h5
      · linarith [h4]
    by_cases h6 : (1918766219317301/1000000000000000000) ≤ c
    · refine ⟨row6, by simp, ?_⟩
      change (1918766219317301/1000000000000000000) ≤ c ∧ c ≤ (2027770368817921/1000000000000000000)
      constructor
      · exact h6
      · linarith [h5]
    by_cases h7 : (27865154078497/15625000000000000) ≤ c
    · refine ⟨row7, by simp, ?_⟩
      change (27865154078497/15625000000000000) ≤ c ∧ c ≤ (1918766219317301/1000000000000000000)
      constructor
      · exact h7
      · linarith [h6]
    by_cases h8 : (1618600854895633/1000000000000000000) ≤ c
    · refine ⟨row8, by simp, ?_⟩
      change (1618600854895633/1000000000000000000) ≤ c ∧ c ≤ (27865154078497/15625000000000000)
      constructor
      · exact h8
      · linarith [h7]
    by_cases h9 : (1423459078668683/1000000000000000000) ≤ c
    · refine ⟨row9, by simp, ?_⟩
      change (1423459078668683/1000000000000000000) ≤ c ∧ c ≤ (1618600854895633/1000000000000000000)
      constructor
      · exact h9
      · linarith [h8]
    by_cases h10 : (300130628433869/250000000000000000) ≤ c
    · refine ⟨row10, by simp, ?_⟩
      change (300130628433869/250000000000000000) ≤ c ∧ c ≤ (1423459078668683/1000000000000000000)
      constructor
      · exact h10
      · linarith [h9]
    by_cases h11 : (239430102497451/250000000000000000) ≤ c
    · refine ⟨row11, by simp, ?_⟩
      change (239430102497451/250000000000000000) ≤ c ∧ c ≤ (300130628433869/250000000000000000)
      constructor
      · exact h11
      · linarith [h10]
    by_cases h12 : (709542572014119/1000000000000000000) ≤ c
    · refine ⟨row12, by simp, ?_⟩
      change (709542572014119/1000000000000000000) ≤ c ∧ c ≤ (239430102497451/250000000000000000)
      constructor
      · exact h12
      · linarith [h11]
    by_cases h13 : (476370821700957/1000000000000000000) ≤ c
    · refine ⟨row13, by simp, ?_⟩
      change (476370821700957/1000000000000000000) ≤ c ∧ c ≤ (709542572014119/1000000000000000000)
      constructor
      · exact h13
      · linarith [h12]
    by_cases h14 : (140243998950349/500000000000000000) ≤ c
    · refine ⟨row14, by simp, ?_⟩
      change (140243998950349/500000000000000000) ≤ c ∧ c ≤ (476370821700957/1000000000000000000)
      constructor
      · exact h14
      · linarith [h13]
    refine ⟨row15, by simp, ?_⟩
    change (229715335467/1000000000000000) ≤ c ∧ c ≤ (140243998950349/500000000000000000)
    constructor
    · exact hc.1
    · linarith [h14]

end ItoPort.Shape124AdjacentPair2Data
