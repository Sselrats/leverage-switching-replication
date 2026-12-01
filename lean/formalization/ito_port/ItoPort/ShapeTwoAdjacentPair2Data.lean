import ItoPort.AdjacentIntervalCertificate
import ItoPort.Shape124NumericKernel
import ItoPort.ShapeTwoNormalizedQuadrature

/-! Finite rational witnesses for the explicit adjacent cost interval.
Python supplies candidates only; every power, series and scalar comparison
below is checked by Lean norm_num. -/
noncomputable section
namespace ItoPort.ShapeTwoAdjacentPair2Data
open Switching Set Shape124NumericKernel RationalPairQuadrature AdjacentIntervalCertificate
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

private def p0 : ℝ := (122/225)

private theorem p0_curve : NormalizedPairArea.curve 2 (61/50) (3/2) 3 (122/225) ∈ Icc (10737808318979/100000000000000) (5368904159491/50000000000000) := by
  have h := RationalPairQuadrature.curve_bounds (F := 2) (by norm_num) 40 (eta := (61/50)) (i := (3/2)) (j := 3) (x := (122/225)) (pL := (14884/50625)) (pU := (14884/50625)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
    (by norm_num [coefficientLower, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p1 : ℝ := (126111/250000)

private theorem p1_curve : NormalizedPairArea.curve 2 (61/50) (3/2) 3 (126111/250000) ∈ Icc (5324635955183/50000000000000) (10649271910369/100000000000000) := by
  have h := RationalPairQuadrature.curve_bounds (F := 2) (by norm_num) 40 (eta := (61/50)) (i := (3/2)) (j := 3) (x := (126111/250000)) (pL := (15903984321/62500000000)) (pU := (15903984321/62500000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
    (by norm_num [coefficientLower, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p2 : ℝ := (145037/250000)

private theorem p2_curve : NormalizedPairArea.curve 2 (61/50) (3/2) 3 (145037/250000) ∈ Icc (133115877029/1250000000000) (10649270162323/100000000000000) := by
  have h := RationalPairQuadrature.curve_bounds (F := 2) (by norm_num) 40 (eta := (61/50)) (i := (3/2)) (j := 3) (x := (145037/250000)) (pL := (21035731369/62500000000)) (pU := (21035731369/62500000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
    (by norm_num [coefficientLower, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private theorem p1_flux : NormalizedPairArea.flux 2 (126111/250000) ∈ Icc (4639182255867/50000000000000) (9278364511737/100000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := 2) (by norm_num) 40 (x := (126111/250000)) (pL := (15903984321/62500000000)) (pU := (15903984321/62500000000))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
  exact ⟨le_trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private theorem p2_flux : NormalizedPairArea.flux 2 (145037/250000) ∈ Icc (5273967545693/50000000000000) (10547935091389/100000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := 2) (by norm_num) 40 (x := (145037/250000)) (pL := (21035731369/62500000000)) (pU := (21035731369/62500000000))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
  exact ⟨le_trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p3 : ℝ := (131/225)

private theorem p3_flux : NormalizedPairArea.flux 2 (131/225) ∈ Icc (10579514993307/100000000000000) (1057951499331/10000000000000) := by
  have h := RationalPairQuadrature.flux_bounds (F := 2) (by norm_num) 40 (x := (131/225)) (pL := (17161/50625)) (pU := (17161/50625))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
  exact ⟨le_trans (by norm_num [p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p4 : ℝ := (113/225)

private theorem p4_curve : NormalizedPairArea.curve 2 (61/50) (3/2) 3 (113/225) ∈ Icc (5319272211253/50000000000000) (10638544422509/100000000000000) := by
  have h := RationalPairQuadrature.curve_bounds (F := 2) (by norm_num) 40 (eta := (61/50)) (i := (3/2)) (j := 3) (x := (113/225)) (pL := (12769/50625)) (pU := (12769/50625)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num)
    (by norm_num [coefficientLower, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ])
  exact ⟨le_trans (by norm_num [p4, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1, h.2.trans (by norm_num [p4, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])⟩

private def p5 : ℝ := (2271814180951409/4503599627370496)

private def p6 : ℝ := (163297015739395/281474976710656)

private theorem top_area : 2*(9/40000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2271814180951409/4503599627370496) (163297015739395/281474976710656) (NormalizedPairArea.gain 2 (61/50) (3/2) (52292767302339/491045452192466)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (52292767302339/491045452192466) (a := (2271814180951409/4503599627370496)) (b := (163297015739395/281474976710656)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def top : Test 2 (61/50) (3/2) 3 (9/40000) where
  level := (52292767302339/491045452192466)
  left := (2271814180951409/4503599627370496)
  right := (163297015739395/281474976710656)
  level_pos := by norm_num
  below_peak := by
    norm_num [PairArea.peak]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num
  ordered := by norm_num
  area_lower := top_area

private def p7 : ℝ := (2352840413666199/4503599627370496)

private def p8 : ℝ := (632811523374599/1125899906842624)

private theorem tail_area : 2*(6448699013/200000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2352840413666199/4503599627370496) (632811523374599/1125899906842624) (NormalizedPairArea.gain 2 (61/50) (3/2) (7719921786069295/72057594037927936)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (7719921786069295/72057594037927936) (a := (2352840413666199/4503599627370496)) (b := (632811523374599/1125899906842624)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def tail : Test 2 (61/50) (3/2) 3 (6448699013/200000000000000) where
  level := (7719921786069295/72057594037927936)
  left := (2352840413666199/4503599627370496)
  right := (632811523374599/1125899906842624)
  level_pos := by norm_num
  below_peak := by
    norm_num [PairArea.peak]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num
  ordered := by norm_num
  area_lower := tail_area

private def p9 : ℝ := (2271815211884533/4503599627370496)

private def p10 : ℝ := (2612751212935517/4503599627370496)

private theorem row0_area : 2*(9/40000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2271815211884533/4503599627370496) (2612751212935517/4503599627370496) (NormalizedPairArea.gain 2 (61/50) (3/2) (7673610172890251/72057594037927936)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (7673610172890251/72057594037927936) (a := (2271815211884533/4503599627370496)) (b := (2612751212935517/4503599627370496)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row0 : Cell := ⟨(44242068642617/200000000000000000), (9/40000), (7673610172890251/72057594037927936), (2271815211884533/4503599627370496), (2612751212935517/4503599627370496)⟩
private theorem row0_valid : row0.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row0]
  level_pos := by norm_num [row0]
  below_peak := by
    norm_num [PairArea.peak, row0]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row0]
  ordered := by norm_num [row0]
  area_lower := row0_area
  error_check := by norm_num [row0]

private def p11 : ℝ := (2272774107583377/4503599627370496)

private def p12 : ℝ := (2611784931988455/4503599627370496)

private theorem row1_area : 2*(44242068642617/200000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2272774107583377/4503599627370496) (2611784931988455/4503599627370496) (NormalizedPairArea.gain 2 (61/50) (3/2) (3837163872151805/36028797018963968)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (3837163872151805/36028797018963968) (a := (2272774107583377/4503599627370496)) (b := (2611784931988455/4503599627370496)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row1 : Cell := ⟨(216262035308063/1000000000000000000), (44242068642617/200000000000000000), (3837163872151805/36028797018963968), (2272774107583377/4503599627370496), (2611784931988455/4503599627370496)⟩
private theorem row1_valid : row1.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row1]
  level_pos := by norm_num [row1]
  below_peak := by
    norm_num [PairArea.peak, row1]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row1]
  ordered := by norm_num [row1]
  area_lower := row1_area
  error_check := by norm_num [row1]

private def p13 : ℝ := (2274042834925085/4503599627370496)

private def p14 : ℝ := (1305253247441507/2251799813685248)

private theorem row2_area : 2*(216262035308063/1000000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2274042834925085/4503599627370496) (1305253247441507/2251799813685248) (NormalizedPairArea.gain 2 (61/50) (3/2) (1918817733740573/18014398509481984)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (1918817733740573/18014398509481984) (a := (2274042834925085/4503599627370496)) (b := (1305253247441507/2251799813685248)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row2 : Cell := ⟨(52460753841633/250000000000000000), (216262035308063/1000000000000000000), (1918817733740573/18014398509481984), (2274042834925085/4503599627370496), (1305253247441507/2251799813685248)⟩
private theorem row2_valid : row2.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row2]
  level_pos := by norm_num [row2]
  below_peak := by
    norm_num [PairArea.peak, row2]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row2]
  ordered := by norm_num [row2]
  area_lower := row2_area
  error_check := by norm_num [row2]

private def p15 : ℝ := (2275717868922011/4503599627370496)

private def p16 : ℝ := (1304409374719783/2251799813685248)

private theorem row3_area : 2*(52460753841633/250000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2275717868922011/4503599627370496) (1304409374719783/2251799813685248) (NormalizedPairArea.gain 2 (61/50) (3/2) (7676505297393963/72057594037927936)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (7676505297393963/72057594037927936) (a := (2275717868922011/4503599627370496)) (b := (1304409374719783/2251799813685248)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row3 : Cell := ⟨(50397119113007/250000000000000000), (52460753841633/250000000000000000), (7676505297393963/72057594037927936), (2275717868922011/4503599627370496), (1304409374719783/2251799813685248)⟩
private theorem row3_valid : row3.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row3]
  level_pos := by norm_num [row3]
  below_peak := by
    norm_num [PairArea.peak, row3]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row3]
  ordered := by norm_num [row3]
  area_lower := row3_area
  error_check := by norm_num [row3]

private def p17 : ℝ := (2277922950944589/4503599627370496)

private def p18 : ℝ := (2606597120919373/4503599627370496)

private theorem row4_area : 2*(50397119113007/250000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2277922950944589/4503599627370496) (2606597120919373/4503599627370496) (NormalizedPairArea.gain 2 (61/50) (3/2) (1919527844427049/18014398509481984)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (1919527844427049/18014398509481984) (a := (2277922950944589/4503599627370496)) (b := (2606597120919373/4503599627370496)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row4 : Cell := ⟨(95548052828059/500000000000000000), (50397119113007/250000000000000000), (1919527844427049/18014398509481984), (2277922950944589/4503599627370496), (2606597120919373/4503599627370496)⟩
private theorem row4_valid : row4.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row4]
  level_pos := by norm_num [row4]
  below_peak := by
    norm_num [PairArea.peak, row4]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row4]
  ordered := by norm_num [row4]
  area_lower := row4_area
  error_check := by norm_num [row4]

private def p19 : ℝ := (2280814664076581/4503599627370496)

private def p20 : ℝ := (1301842016106913/2251799813685248)

private theorem row5_area : 2*(95548052828059/500000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2280814664076581/4503599627370496) (1301842016106913/2251799813685248) (NormalizedPairArea.gain 2 (61/50) (3/2) (1920046259382697/18014398509481984)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (1920046259382697/18014398509481984) (a := (2280814664076581/4503599627370496)) (b := (1301842016106913/2251799813685248)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row5 : Cell := ⟨(177963817542989/1000000000000000000), (95548052828059/500000000000000000), (1920046259382697/18014398509481984), (2280814664076581/4503599627370496), (1301842016106913/2251799813685248)⟩
private theorem row5_valid : row5.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row5]
  level_pos := by norm_num [row5]
  below_peak := by
    norm_num [PairArea.peak, row5]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row5]
  ordered := by norm_num [row5]
  area_lower := row5_area
  error_check := by norm_num [row5]

private def p21 : ℝ := (571146858083539/1125899906842624)

private def p22 : ℝ := (2599883928243495/4503599627370496)

private theorem row6_area : 2*(177963817542989/1000000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (571146858083539/1125899906842624) (2599883928243495/4503599627370496) (NormalizedPairArea.gain 2 (61/50) (3/2) (1920708751285813/18014398509481984)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (1920708751285813/18014398509481984) (a := (571146858083539/1125899906842624)) (b := (2599883928243495/4503599627370496)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row6 : Cell := ⟨(80931089018621/500000000000000000), (177963817542989/1000000000000000000), (1920708751285813/18014398509481984), (571146858083539/1125899906842624), (2599883928243495/4503599627370496)⟩
private theorem row6_valid : row6.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row6]
  level_pos := by norm_num [row6]
  below_peak := by
    norm_num [PairArea.peak, row6]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row6]
  ordered := by norm_num [row6]
  area_lower := row6_area
  error_check := by norm_num [row6]

private def p23 : ℝ := (2289476208457629/4503599627370496)

private def p24 : ℝ := (2594960663464595/4503599627370496)

private theorem row7_area : 2*(80931089018621/500000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2289476208457629/4503599627370496) (2594960663464595/4503599627370496) (NormalizedPairArea.gain 2 (61/50) (3/2) (7686175373984125/72057594037927936)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (7686175373984125/72057594037927936) (a := (2289476208457629/4503599627370496)) (b := (2594960663464595/4503599627370496)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row7 : Cell := ⟨(71326564575099/500000000000000000), (80931089018621/500000000000000000), (7686175373984125/72057594037927936), (2289476208457629/4503599627370496), (2594960663464595/4503599627370496)⟩
private theorem row7_valid : row7.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row7]
  level_pos := by norm_num [row7]
  below_peak := by
    norm_num [PairArea.peak, row7]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row7]
  ordered := by norm_num [row7]
  area_lower := row7_area
  error_check := by norm_num [row7]

private def p25 : ℝ := (2295753755162367/4503599627370496)

private def p26 : ℝ := (1294320190281603/2251799813685248)

private theorem row8_area : 2*(71326564575099/500000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2295753755162367/4503599627370496) (1294320190281603/2251799813685248) (NormalizedPairArea.gain 2 (61/50) (3/2) (1922577475153401/18014398509481984)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (1922577475153401/18014398509481984) (a := (2295753755162367/4503599627370496)) (b := (1294320190281603/2251799813685248)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row8 : Cell := ⟨(3013924375829/25000000000000000), (71326564575099/500000000000000000), (1922577475153401/18014398509481984), (2295753755162367/4503599627370496), (1294320190281603/2251799813685248)⟩
private theorem row8_valid : row8.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row8]
  level_pos := by norm_num [row8]
  below_peak := by
    norm_num [PairArea.peak, row8]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row8]
  ordered := by norm_num [row8]
  area_lower := row8_area
  error_check := by norm_num [row8]

private def p27 : ℝ := (575929370317113/1125899906842624)

private def p28 : ℝ := (645156239144635/1125899906842624)

private theorem row9_area : 2*(3013924375829/25000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (575929370317113/1125899906842624) (645156239144635/1125899906842624) (NormalizedPairArea.gain 2 (61/50) (3/2) (7695304581308033/72057594037927936)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (7695304581308033/72057594037927936) (a := (575929370317113/1125899906842624)) (b := (645156239144635/1125899906842624)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row9 : Cell := ⟨(48171108985011/500000000000000000), (3013924375829/25000000000000000), (7695304581308033/72057594037927936), (575929370317113/1125899906842624), (645156239144635/1125899906842624)⟩
private theorem row9_valid : row9.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row9]
  level_pos := by norm_num [row9]
  below_peak := by
    norm_num [PairArea.peak, row9]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row9]
  ordered := by norm_num [row9]
  area_lower := row9_area
  error_check := by norm_num [row9]

private def p29 : ℝ := (2313658453250637/4503599627370496)

private def p30 : ℝ := (2570623420740433/4503599627370496)

private theorem row10_area : 2*(48171108985011/500000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (2313658453250637/4503599627370496) (2570623420740433/4503599627370496) (NormalizedPairArea.gain 2 (61/50) (3/2) (3850573174639827/36028797018963968)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (3850573174639827/36028797018963968) (a := (2313658453250637/4503599627370496)) (b := (2570623420740433/4503599627370496)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row10 : Cell := ⟨(17865349130347/250000000000000000), (48171108985011/500000000000000000), (3850573174639827/36028797018963968), (2313658453250637/4503599627370496), (2570623420740433/4503599627370496)⟩
private theorem row10_valid : row10.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row10]
  level_pos := by norm_num [row10]
  below_peak := by
    norm_num [PairArea.peak, row10]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row10]
  ordered := by norm_num [row10]
  area_lower := row10_area
  error_check := by norm_num [row10]

private def p31 : ℝ := (1162901684474627/2251799813685248)

private def p32 : ℝ := (639602632191781/1125899906842624)

private theorem row11_area : 2*(17865349130347/250000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (1162901684474627/2251799813685248) (639602632191781/1125899906842624) (NormalizedPairArea.gain 2 (61/50) (3/2) (7707690989503809/72057594037927936)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (7707690989503809/72057594037927936) (a := (1162901684474627/2251799813685248)) (b := (639602632191781/1125899906842624)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row11 : Cell := ⟨(47992985611629/1000000000000000000), (17865349130347/250000000000000000), (7707690989503809/72057594037927936), (1162901684474627/2251799813685248), (639602632191781/1125899906842624)⟩
private theorem row11_valid : row11.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row11]
  level_pos := by norm_num [row11]
  below_peak := by
    norm_num [PairArea.peak, row11]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row11]
  ordered := by norm_num [row11]
  area_lower := row11_area
  error_check := by norm_num [row11]

private def p33 : ℝ := (1170110670536231/2251799813685248)

private def p34 : ℝ := (2543920496632543/4503599627370496)

private theorem row12_area : 2*(47992985611629/1000000000000000000) ≤ PairArea.bandArea 2 (61/50) (3/2) 3 (1170110670536231/2251799813685248) (2543920496632543/4503599627370496) (NormalizedPairArea.gain 2 (61/50) (3/2) (7714614930772575/72057594037927936)) := by
  have h := ShapeTwoNormalizedQuadrature.bandArea_bounds 30 30 (61/50) (3/2) 3 (7714614930772575/72057594037927936) (a := (1170110670536231/2251799813685248)) (b := (2543920496632543/4503599627370496)) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num [ShapeTwoIntervalKernel.areaLower, ShapeTwoIntervalKernel.durationLower, ShapeTwoIntervalKernel.durationUpper, ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper, ShapeTwoIntervalKernel.thetaIntegralLower, ShapeTwoIntervalKernel.thetaIntegralUpper, ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, PairCost.meanReward, Finset.sum_range_succ, Nat.factorial_succ]) h.1

private def row12 : Cell := ⟨(6448699013/200000000000000), (47992985611629/1000000000000000000), (7714614930772575/72057594037927936), (1170110670536231/2251799813685248), (2543920496632543/4503599627370496)⟩
private theorem row12_valid : row12.Valid 2 (61/50) (3/2) 3 (145037/250000) (4639182255867/50000000000000) (5368904159491/50000000000000) (7463/62500) where
  cost_pos := by norm_num [row12]
  level_pos := by norm_num [row12]
  below_peak := by
    norm_num [PairArea.peak, row12]
    exact lt_of_lt_of_le (by norm_num) p0_curve.1
  left_pos := by norm_num [row12]
  ordered := by norm_num [row12]
  area_lower := row12_area
  error_check := by norm_num [row12]

def certificate : Pair 2 (61/50) (3/2) 3 (9/40000) where
  a := (126111/250000)
  b := (145037/250000)
  delta := (7463/62500)
  q := (4639182255867/50000000000000)
  P := (5368904159491/50000000000000)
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
  tailCost := (6448699013/200000000000000)
  radius := (1/25)
  Q := (21159029987/200000000000)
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
  cells := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12]
  cells_valid := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  cover := by
    intro c hc
    by_cases h0 : (44242068642617/200000000000000000) ≤ c
    · refine ⟨row0, by simp, ?_⟩
      change (44242068642617/200000000000000000) ≤ c ∧ c ≤ (9/40000)
      constructor
      · exact h0
      · exact hc.2
    by_cases h1 : (216262035308063/1000000000000000000) ≤ c
    · refine ⟨row1, by simp, ?_⟩
      change (216262035308063/1000000000000000000) ≤ c ∧ c ≤ (44242068642617/200000000000000000)
      constructor
      · exact h1
      · linarith [h0]
    by_cases h2 : (52460753841633/250000000000000000) ≤ c
    · refine ⟨row2, by simp, ?_⟩
      change (52460753841633/250000000000000000) ≤ c ∧ c ≤ (216262035308063/1000000000000000000)
      constructor
      · exact h2
      · linarith [h1]
    by_cases h3 : (50397119113007/250000000000000000) ≤ c
    · refine ⟨row3, by simp, ?_⟩
      change (50397119113007/250000000000000000) ≤ c ∧ c ≤ (52460753841633/250000000000000000)
      constructor
      · exact h3
      · linarith [h2]
    by_cases h4 : (95548052828059/500000000000000000) ≤ c
    · refine ⟨row4, by simp, ?_⟩
      change (95548052828059/500000000000000000) ≤ c ∧ c ≤ (50397119113007/250000000000000000)
      constructor
      · exact h4
      · linarith [h3]
    by_cases h5 : (177963817542989/1000000000000000000) ≤ c
    · refine ⟨row5, by simp, ?_⟩
      change (177963817542989/1000000000000000000) ≤ c ∧ c ≤ (95548052828059/500000000000000000)
      constructor
      · exact h5
      · linarith [h4]
    by_cases h6 : (80931089018621/500000000000000000) ≤ c
    · refine ⟨row6, by simp, ?_⟩
      change (80931089018621/500000000000000000) ≤ c ∧ c ≤ (177963817542989/1000000000000000000)
      constructor
      · exact h6
      · linarith [h5]
    by_cases h7 : (71326564575099/500000000000000000) ≤ c
    · refine ⟨row7, by simp, ?_⟩
      change (71326564575099/500000000000000000) ≤ c ∧ c ≤ (80931089018621/500000000000000000)
      constructor
      · exact h7
      · linarith [h6]
    by_cases h8 : (3013924375829/25000000000000000) ≤ c
    · refine ⟨row8, by simp, ?_⟩
      change (3013924375829/25000000000000000) ≤ c ∧ c ≤ (71326564575099/500000000000000000)
      constructor
      · exact h8
      · linarith [h7]
    by_cases h9 : (48171108985011/500000000000000000) ≤ c
    · refine ⟨row9, by simp, ?_⟩
      change (48171108985011/500000000000000000) ≤ c ∧ c ≤ (3013924375829/25000000000000000)
      constructor
      · exact h9
      · linarith [h8]
    by_cases h10 : (17865349130347/250000000000000000) ≤ c
    · refine ⟨row10, by simp, ?_⟩
      change (17865349130347/250000000000000000) ≤ c ∧ c ≤ (48171108985011/500000000000000000)
      constructor
      · exact h10
      · linarith [h9]
    by_cases h11 : (47992985611629/1000000000000000000) ≤ c
    · refine ⟨row11, by simp, ?_⟩
      change (47992985611629/1000000000000000000) ≤ c ∧ c ≤ (17865349130347/250000000000000000)
      constructor
      · exact h11
      · linarith [h10]
    refine ⟨row12, by simp, ?_⟩
    change (6448699013/200000000000000) ≤ c ∧ c ≤ (47992985611629/1000000000000000000)
    constructor
    · exact hc.1
    · linarith [h11]

end ItoPort.ShapeTwoAdjacentPair2Data
