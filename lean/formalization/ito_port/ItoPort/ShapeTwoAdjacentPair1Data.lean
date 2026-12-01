import ItoPort.AdjacentIntervalCertificate
import ItoPort.Shape124NumericKernel
import ItoPort.ShapeTwoNormalizedQuadrature

/-! Finite rational witnesses for the explicit adjacent cost interval.
Python supplies candidates only; every power, series and scalar comparison
below is checked by Lean norm_num. -/
noncomputable section
namespace ItoPort.ShapeTwoAdjacentPair1Data
open Switching Set Shape124NumericKernel RationalPairQuadrature AdjacentIntervalCertificate
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

private def p0 : ℝ := (122/125)

private theorem p0_curve : NormalizedPairArea.curve 2 (61/50) 1 (3/2) (122/125) ∈ Icc (1603574126353/20000000000000) (1002233828971/12500000000000) := by
  have h := RationalPairQuadrature.curve_bounds (F := 2) (by norm_num) 40 (eta := (61/50)) (i := 1) (j := (3/2)) (x := (122/125)) (pL := (14884/15625)) (pU := (14884/15625)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
    (by norm_num [coefficientLower, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p1 : ℝ := (448633/500000)

private theorem p1_curve : NormalizedPairArea.curve 2 (61/50) 1 (3/2) (448633/500000) ∈ Icc (1990361399491/25000000000000) (7961445597967/100000000000000) := by
  have h := RationalPairQuadrature.curve_bounds (F := 2) (by norm_num) 40 (eta := (61/50)) (i := 1) (j := (3/2)) (x := (448633/500000)) (pL := (201271568689/250000000000)) (pU := (201271568689/250000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
    (by norm_num [coefficientLower, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p2 : ℝ := (1058983/1000000)

private theorem p2_curve : NormalizedPairArea.curve 2 (61/50) 1 (3/2) (1058983/1000000) ∈ Icc (1990361571381/25000000000000) (7961446285527/100000000000000) := by
  have h := RationalPairQuadrature.curve_bounds (F := 2) (by norm_num) 40 (eta := (61/50)) (i := 1) (j := (3/2)) (x := (1058983/1000000)) (pL := (1121444994289/1000000000000)) (pU := (1121444994289/1000000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
    (by norm_num [coefficientLower, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private theorem p1_flux : NormalizedPairArea.flux 2 (448633/500000) ∈ Icc (1672619249473/12500000000000) (13380953995787/100000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := 2) (by norm_num) 40 (x := (448633/500000)) (pL := (201271568689/250000000000)) (pU := (201271568689/250000000000))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
  exact ⟨le_trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private theorem p2_flux : NormalizedPairArea.flux 2 (1058983/1000000) ∈ Icc (13488294202779/100000000000000) (6744147101391/50000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := 2) (by norm_num) 40 (x := (1058983/1000000)) (pL := (1121444994289/1000000000000)) (pU := (1121444994289/1000000000000))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
  exact ⟨le_trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p3 : ℝ := 1

private theorem p3_flux : NormalizedPairArea.flux 2 1 ∈ Icc (676676416183/5000000000000) (13533528323663/100000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := 2) (by norm_num) 40 (x := 1) (pL := 1) (pU := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
  exact ⟨le_trans (by norm_num [p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p4 : ℝ := (219/250)

private theorem p4_curve : NormalizedPairArea.curve 2 (61/50) 1 (3/2) (219/250) ∈ Icc (7925672812563/100000000000000) (3962836406283/50000000000000) := by
  have h := RationalPairQuadrature.curve_bounds (F := 2) (by norm_num) 40 (eta := (61/50)) (i := 1) (j := (3/2)) (x := (219/250)) (pL := (47961/62500)) (pU := (47961/62500)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
    (by norm_num [coefficientLower, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p4, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p4, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p5 : ℝ := (4040930629891371/4503599627370496)

private def p6 : ℝ := (2384616779580829/2251799813685248)

private theorem top_area : 2*(9/40000) ≤ PairArea.bandArea 2 (61/50) 1 (3/2) (4040930629891371/4503599627370496) (2384616779580829/2251799813685248) (NormalizedPairArea.gain 2 (61/50) 1 (14206360064676/178439426310451)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) 1 (3/2) (14206360064676/178439426310451) (a := (4040930629891371/4503599627370496)) (b := (2384616779580829/2251799813685248)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def top : Test 2 (61/50) 1 (3/2) (9/40000) where
  level := (14206360064676/178439426310451)
  left := (4040930629891371/4503599627370496)
  right := (2384616779580829/2251799813685248)
  level_pos := by norm_num
  below_peak := by
    norm_num [PairArea.peak]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num
  ordered := by norm_num
  area_lower := top_area

private def p7 : ℝ := (4167205682722197/4503599627370496)

private def p8 : ℝ := (2315802122272151/2251799813685248)

private theorem tail_area : 2*(29219829949/500000000000000) ≤ PairArea.bandArea 2 (61/50) 1 (3/2) (4167205682722197/4503599627370496) (2315802122272151/2251799813685248) (NormalizedPairArea.gain 2 (61/50) 1 (720114772233775/9007199254740992)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) 1 (3/2) (720114772233775/9007199254740992) (a := (4167205682722197/4503599627370496)) (b := (2315802122272151/2251799813685248)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def tail : Test 2 (61/50) 1 (3/2) (29219829949/500000000000000) where
  level := (720114772233775/9007199254740992)
  left := (4167205682722197/4503599627370496)
  right := (2315802122272151/2251799813685248)
  level_pos := by norm_num
  below_peak := by
    norm_num [PairArea.peak]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num
  ordered := by norm_num
  area_lower := tail_area

private def p9 : ℝ := (4040933089940555/4503599627370496)

private def p10 : ℝ := (2384615413168873/2251799813685248)

private theorem row0_area : 2*(9/40000) ≤ PairArea.bandArea 2 (61/50) 1 (3/2) (4040933089940555/4503599627370496) (2384615413168873/2251799813685248) (NormalizedPairArea.gain 2 (61/50) 1 (5736827620140667/72057594037927936)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) 1 (3/2) (5736827620140667/72057594037927936) (a := (4040933089940555/4503599627370496)) (b := (2384615413168873/2251799813685248)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row0 : Cell := ⟨(29219829949/500000000000000), (9/40000), (5736827620140667/72057594037927936), (4040933089940555/4503599627370496), (2384615413168873/2251799813685248)⟩
private theorem row0_valid : row0.Valid 2 (61/50) 1 (3/2) (1058983/1000000) (1672619249473/12500000000000) (1002233828971/12500000000000) (143633/125000) where
  cost_pos := by norm_num [row0]
  level_pos := by norm_num [row0]
  below_peak := by
    norm_num [PairArea.peak, row0]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row0]
  ordered := by norm_num [row0]
  area_lower := row0_area
  error_check := by norm_num [row0]

def certificate : Pair 2 (61/50) 1 (3/2) (9/40000) where
  a := (448633/500000)
  b := (1058983/1000000)
  delta := (143633/125000)
  q := (1672619249473/12500000000000)
  P := (1002233828971/12500000000000)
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
  tailCost := (29219829949/500000000000000)
  radius := (1/10)
  Q := (67667641619/500000000000)
  tail_pos := by norm_num [PairArea.peak]
  radius_nonneg := by norm_num [PairArea.peak]
  local_left_pos := by norm_num [PairArea.peak]
  local_flux_pos := by norm_num [PairArea.peak]
  local_flux := by
    right; right
    exact p3_flux.2.trans (by norm_num)
  tail := tail
  tail_left := by
    norm_num [PairArea.peak]
    exact le_trans p4_curve.2 (by norm_num [tail])
  tail_check := by norm_num [PairArea.peak]
  cells := [row0]
  cells_valid := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    · exact row0_valid
  cover := by
    intro c hc
    refine ⟨row0, by simp, ?_⟩
    change (29219829949/500000000000000) ≤ c ∧ c ≤ (9/40000)
    constructor
    · exact hc.1
    · exact hc.2

end ItoPort.ShapeTwoAdjacentPair1Data
