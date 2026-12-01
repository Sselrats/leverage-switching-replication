import ItoPort.AdjacentIntervalCertificate
import ItoPort.Shape124NumericKernel
import ItoPort.ShapeTwoNormalizedQuadrature

/-! Finite rational witnesses for the explicit adjacent cost interval.
Python supplies candidates only; every power, series and scalar comparison
below is checked by Lean norm_num. -/
noncomputable section
namespace ItoPort.Shape124AdjacentPair1Data
open Switching Set Shape124NumericKernel RationalPairQuadrature AdjacentIntervalCertificate
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

private def p0 : Point := ⟨1, 1, (1000000000000000000000001/1000000000000000000000000)⟩
private theorem p0_valid : p0.Valid := by norm_num [Point.Valid, p0]

private theorem p0_curve : NormalizedPairArea.curve (124/45) (3/2) 1 2 1 ∈ Icc (4768026835417/50000000000000) (9536053670837/100000000000000) := by
  have h := Point.curve_bounds p0_valid 40 (3/2) 1 2 (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, p0, Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [p0])
    (by norm_num [coefficientLower, p0, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p1 : Point := ⟨(55329/62500), (714753301386470209769829/1000000000000000000000000), (71475330138647020976983/100000000000000000000000)⟩
private theorem p1_valid : p1.Valid := by norm_num [Point.Valid, p1]

private theorem p1_curve : NormalizedPairArea.curve (124/45) (3/2) 1 2 (55329/62500) ∈ Icc (9350439353831/100000000000000) (4675219676917/50000000000000) := by
  have h := Point.curve_bounds p1_valid 40 (3/2) 1 2 (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, p1, Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [p1])
    (by norm_num [coefficientLower, p1, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p2 : Point := ⟨(562123/500000), (1380865179670998121062461/1000000000000000000000000), (690432589835499060531231/500000000000000000000000)⟩
private theorem p2_valid : p2.Valid := by norm_num [Point.Valid, p2]

private theorem p2_curve : NormalizedPairArea.curve (124/45) (3/2) 1 2 (562123/500000) ∈ Icc (9350438377529/100000000000000) (2337609594383/25000000000000) := by
  have h := Point.curve_bounds p2_valid 40 (3/2) 1 2 (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, p2, Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [p2])
    (by norm_num [coefficientLower, p2, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private theorem p1_flux : NormalizedPairArea.flux (124/45) (55329/62500) ∈ Icc (6233626235887/100000000000000) (623362623589/10000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := (124/45)) (by norm_num) 40 p1_valid.1 p1_valid.2.1.le (Point.power_bounds p1_valid)
    (by norm_num [p1, RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [p1])
  exact ⟨le_trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private theorem p2_flux : NormalizedPairArea.flux (124/45) (562123/500000) ∈ Icc (6233625585019/100000000000000) (3116812792511/50000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := (124/45)) (by norm_num) 40 p2_valid.1 p2_valid.2.1.le (Point.power_bounds p2_valid)
    (by norm_num [p2, RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [p2])
  exact ⟨le_trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private theorem p0_flux : NormalizedPairArea.flux (124/45) 1 ∈ Icc (6357369113889/100000000000000) (1589342278473/25000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := (124/45)) (by norm_num) 40 p0_valid.1 p0_valid.2.1.le (Point.power_bounds p0_valid)
    (by norm_num [p0, RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [p0])
  exact ⟨le_trans (by norm_num [p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p3 : Point := ⟨(9/10), (9350238865168635912387/12500000000000000000000), (748019109213490872990961/1000000000000000000000000)⟩
private theorem p3_valid : p3.Valid := by norm_num [Point.Valid, p3]

private theorem p3_curve : NormalizedPairArea.curve (124/45) (3/2) 1 2 (9/10) ∈ Icc (9396229951519/100000000000000) (4698114975761/50000000000000) := by
  have h := Point.curve_bounds p3_valid 40 (3/2) 1 2 (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, p3, Finset.sum_range_succ, Nat.factorial_succ])
    (by norm_num [p3])
    (by norm_num [coefficientLower, p3, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p4 : Point := ⟨(3986875345819437/4503599627370496), (357376829843507940690079/500000000000000000000000), (714753659687015881380159/1000000000000000000000000)⟩
private theorem p4_valid : p4.Valid := by norm_num [Point.Valid, p4]

private def p5 : Point := ⟨(2531575735978583/2251799813685248), (1380863380000123758863423/1000000000000000000000000), (21575990312501933732241/15625000000000000000000)⟩
private theorem p5_valid : p5.Valid := by norm_num [Point.Valid, p5]

private theorem top_area : 2*(233/100000) ≤ PairArea.bandArea (124/45) (3/2) 1 2 (3986875345819437/4503599627370496) (2531575735978583/2251799813685248) (NormalizedPairArea.gain (124/45) (3/2) 1 (31086647753905/332461874673054)) := by
  have h := Point.bandArea_bounds p4_valid p5_valid 40 (3/2) 1 2 (31086647753905/332461874673054) (by norm_num [p4, p5]) (by norm_num [p5])
  exact le_trans (by norm_num [p4, p5, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def top : Test (124/45) (3/2) 1 2 (233/100000) where
  level := (31086647753905/332461874673054)
  left := (3986875345819437/4503599627370496)
  right := (2531575735978583/2251799813685248)
  level_pos := by norm_num
  below_peak := by
    norm_num [PairArea.peak]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num
  ordered := by norm_num
  area_lower := top_area

private def p6 : Point := ⟨(4275336187785485/4503599627370496), (6931757397365742245779/8000000000000000000000), (108308709333839722590297/125000000000000000000000)⟩
private theorem p6_valid : p6.Valid := by norm_num [Point.Valid, p6]

private def p7 : Point := ⟨(2369923373910291/2251799813685248), (575646419610390362349617/500000000000000000000000), (230258567844156144939847/200000000000000000000000)⟩
private theorem p7_valid : p7.Valid := by norm_num [Point.Valid, p7]

private theorem tail_area : 2*(23582693651/125000000000000) ≤ PairArea.bandArea (124/45) (3/2) 1 2 (4275336187785485/4503599627370496) (2369923373910291/2251799813685248) (NormalizedPairArea.gain (124/45) (3/2) 1 (6846321577179011/72057594037927936)) := by
  have h := Point.bandArea_bounds p6_valid p7_valid 40 (3/2) 1 2 (6846321577179011/72057594037927936) (by norm_num [p6, p7]) (by norm_num [p7])
  exact le_trans (by norm_num [p6, p7, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def tail : Test (124/45) (3/2) 1 2 (23582693651/125000000000000) where
  level := (6846321577179011/72057594037927936)
  left := (4275336187785485/4503599627370496)
  right := (2369923373910291/2251799813685248)
  level_pos := by norm_num
  below_peak := by
    norm_num [PairArea.peak]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num
  ordered := by norm_num
  area_lower := tail_area

private def p8 : Point := ⟨(1993438315875997/2251799813685248), (89344286868323316941229/125000000000000000000000), (714754294946586535529833/1000000000000000000000000)⟩
private theorem p8_valid : p8.Valid := by norm_num [Point.Valid, p8]

private def p9 : Point := ⟨(632893745484419/562949953421312), (55234489866035852948207/40000000000000000000000), (172607780831362040463147/125000000000000000000000)⟩
private theorem p9_valid : p9.Valid := by norm_num [Point.Valid, p9]

private theorem row0_area : 2*(233/100000) ≤ PairArea.bandArea (124/45) (3/2) 1 2 (1993438315875997/2251799813685248) (632893745484419/562949953421312) (NormalizedPairArea.gain (124/45) (3/2) 1 (1684425676237699/18014398509481984)) := by
  have h := Point.bandArea_bounds p8_valid p9_valid 40 (3/2) 1 2 (1684425676237699/18014398509481984) (by norm_num [p8, p9]) (by norm_num [p9])
  exact le_trans (by norm_num [p8, p9, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row0 : Cell := ⟨(668633185054781/1000000000000000000), (233/100000), (1684425676237699/18014398509481984), (1993438315875997/2251799813685248), (632893745484419/562949953421312)⟩
private theorem row0_valid : row0.Valid (124/45) (3/2) 1 2 (562123/500000) (6233625585019/100000000000000) (9536053670837/100000000000000) (8454/15625) where
  cost_pos := by norm_num [row0]
  level_pos := by norm_num [row0]
  below_peak := by
    norm_num [PairArea.peak, row0]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row0]
  ordered := by norm_num [row0]
  area_lower := row0_area
  error_check := by norm_num [row0]

private def p10 : Point := ⟨(4158526464029041/4503599627370496), (100348720508317109181367/125000000000000000000000), (802789764066536873450937/1000000000000000000000000)⟩
private theorem p10_valid : p10.Valid := by norm_num [Point.Valid, p10]

private def p11 : Point := ⟨(2433626874177761/2251799813685248), (619296960940110780831973/500000000000000000000000), (1238593921880221561663947/1000000000000000000000000)⟩
private theorem p11_valid : p11.Valid := by norm_num [Point.Valid, p11]

private theorem row1_area : 2*(668633185054781/1000000000000000000) ≤ PairArea.bandArea (124/45) (3/2) 1 2 (4158526464029041/4503599627370496) (2433626874177761/2251799813685248) (NormalizedPairArea.gain (124/45) (3/2) 1 (6813105429524613/72057594037927936)) := by
  have h := Point.bandArea_bounds p10_valid p11_valid 40 (3/2) 1 2 (6813105429524613/72057594037927936) (by norm_num [p10, p11]) (by norm_num [p11])
  exact le_trans (by norm_num [p10, p11, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, RationalScaleBounds.rationalPrimitive, thetaIntegralLower, thetaIntegralUpper, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row1 : Cell := ⟨(23582693651/125000000000000), (668633185054781/1000000000000000000), (6813105429524613/72057594037927936), (4158526464029041/4503599627370496), (2433626874177761/2251799813685248)⟩
private theorem row1_valid : row1.Valid (124/45) (3/2) 1 2 (562123/500000) (6233625585019/100000000000000) (9536053670837/100000000000000) (8454/15625) where
  cost_pos := by norm_num [row1]
  level_pos := by norm_num [row1]
  below_peak := by
    norm_num [PairArea.peak, row1]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row1]
  ordered := by norm_num [row1]
  area_lower := row1_area
  error_check := by norm_num [row1]

def certificate : Pair (124/45) (3/2) 1 2 (233/100000) where
  a := (55329/62500)
  b := (562123/500000)
  delta := (8454/15625)
  q := (6233625585019/100000000000000)
  P := (9536053670837/100000000000000)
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
  tailCost := (23582693651/125000000000000)
  radius := (1/10)
  Q := (3178684557/50000000000)
  tail_pos := by norm_num [PairArea.peak]
  radius_nonneg := by norm_num [PairArea.peak]
  local_left_pos := by norm_num [PairArea.peak]
  local_flux_pos := by norm_num [PairArea.peak]
  local_flux := by
    right; right
    exact p0_flux.2.trans (by norm_num)
  tail := tail
  tail_left := by
    norm_num [PairArea.peak]
    exact le_trans p3_curve.2 (by norm_num [tail])
  tail_check := by norm_num [PairArea.peak]
  cells := [row0, row1]
  cells_valid := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact row0_valid
    · exact row1_valid
  cover := by
    intro c hc
    by_cases h0 : (668633185054781/1000000000000000000) ≤ c
    · refine ⟨row0, by simp, ?_⟩
      change (668633185054781/1000000000000000000) ≤ c ∧ c ≤ (233/100000)
      constructor
      · exact h0
      · exact hc.2
    refine ⟨row1, by simp, ?_⟩
    change (23582693651/125000000000000) ≤ c ∧ c ≤ (668633185054781/1000000000000000000)
    constructor
    · exact hc.1
    · linarith [h0]

end ItoPort.Shape124AdjacentPair1Data
