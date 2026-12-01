import ItoPort.Shape124NominalPairs
import ItoPort.NormalizedFourThresholdChecker

/-! Kernel-checked finite normalized boxes at the exact nominal log-cost tube.
No approximate root, shooting solution, or optimal value is assumed. -/

noncomputable section
namespace ItoPort.Shape124NominalFourData
open Switching Set Shape124NumericKernel RationalPairQuadrature NormalizedCouplingBounds
open NormalizedFourThresholdChecker
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

private def endpoint (p : Point) (hp : p.Valid) : Endpoint (124/45) :=
  ⟨p.x, p.powerLo, p.powerHi, hp.1, hp.2.1, Point.power_bounds hp⟩

private def pair23_p0 : Point := ⟨(1245983898211 / 5000000000000), (5433493315983714236447 / 250000000000000000000000), (21733973263934856945789 / 1000000000000000000000000)⟩
private theorem pair23_p0_valid : pair23_p0.Valid := by
  norm_num [Point.Valid, pair23_p0]

private def pair23_p1 : Point := ⟨(622991949107 / 2500000000000), (1358373329004940890279 / 62500000000000000000000), (4346794652815810848893 / 200000000000000000000000)⟩
private theorem pair23_p1_valid : pair23_p1.Valid := by
  norm_num [Point.Valid, pair23_p1]

private def pair23_p2 : Point := ⟨(918592596251 / 1000000000000), (79137661800483311540473 / 100000000000000000000000), (791376618004833115404731 / 1000000000000000000000000)⟩
private theorem pair23_p2_valid : pair23_p2.Valid := by
  norm_num [Point.Valid, pair23_p2]

private def pair23_p3 : Point := ⟨(1837185192503 / 2000000000000), (98922077250752510575461 / 125000000000000000000000), (791376618006020084603689 / 1000000000000000000000000)⟩
private theorem pair23_p3_valid : pair23_p3.Valid := by
  norm_num [Point.Valid, pair23_p3]

private def pair23 : PairBox (124/45) (3/2) 2 3 (351985173549 / 25000000000000) (1407940694199 / 100000000000000) where
  lower := ⟨endpoint pair23_p0 pair23_p0_valid, endpoint pair23_p1 pair23_p1_valid, by norm_num [endpoint, pair23_p0, pair23_p1]⟩
  upper := ⟨endpoint pair23_p2 pair23_p2_valid, endpoint pair23_p3 pair23_p3_valid, by norm_num [endpoint, pair23_p2, pair23_p3]⟩
  lower_strict := by norm_num [endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, PairArea.peak]
  lower_peak := by norm_num [endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, PairArea.peak]
  upper_peak := by norm_num [endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, PairArea.peak]
  upper_strict := by norm_num [endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds pair23_p0_valid 40 (3/2) 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair23_p0, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair23_p0])
      (by norm_num [coefficientLower, pair23_p0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, pair23_p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds pair23_p1_valid 40 (3/2) 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair23_p1, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair23_p1])
      (by norm_num [coefficientLower, pair23_p1, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, pair23_p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds pair23_p2_valid 40 (3/2) 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair23_p2, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair23_p2])
      (by norm_num [coefficientLower, pair23_p2, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, pair23_p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds pair23_p3_valid 40 (3/2) 2 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair23_p3, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair23_p3])
      (by norm_num [coefficientLower, pair23_p3, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, pair23_p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def pair13_p0 : Point := ⟨(4560427439161 / 10000000000000), (114913446187098075298551 / 1000000000000000000000000), (14364180773387259412319 / 125000000000000000000000)⟩
private theorem pair13_p0_valid : pair13_p0.Valid := by
  norm_num [Point.Valid, pair13_p0]

private def pair13_p1 : Point := ⟨(28502672033 / 62500000000), (448880672526235490693 / 3906250000000000000000), (114913452166716285617409 / 1000000000000000000000000)⟩
private theorem pair13_p1_valid : pair13_p1.Valid := by
  norm_num [Point.Valid, pair13_p1]

private def pair13_p2 : Point := ⟨(10659944691653 / 10000000000000), (47702407913094555006741 / 40000000000000000000000), (596280098913681937584263 / 500000000000000000000000)⟩
private theorem pair13_p2_valid : pair13_p2.Valid := by
  norm_num [Point.Valid, pair13_p2]

private def pair13_p3 : Point := ⟨(2131988957709 / 2000000000000), (1192560227696485718285773 / 1000000000000000000000000), (596280113848242859142887 / 500000000000000000000000)⟩
private theorem pair13_p3_valid : pair13_p3.Valid := by
  norm_num [Point.Valid, pair13_p3]

private def pair13 : PairBox (124/45) (3/2) 1 3 (835087539 / 10000000000) (83508755901 / 1000000000000) where
  lower := ⟨endpoint pair13_p0 pair13_p0_valid, endpoint pair13_p1 pair13_p1_valid, by norm_num [endpoint, pair13_p0, pair13_p1]⟩
  upper := ⟨endpoint pair13_p2 pair13_p2_valid, endpoint pair13_p3 pair13_p3_valid, by norm_num [endpoint, pair13_p2, pair13_p3]⟩
  lower_strict := by norm_num [endpoint, pair13_p0, pair13_p1, pair13_p2, pair13_p3, PairArea.peak]
  lower_peak := by norm_num [endpoint, pair13_p0, pair13_p1, pair13_p2, pair13_p3, PairArea.peak]
  upper_peak := by norm_num [endpoint, pair13_p0, pair13_p1, pair13_p2, pair13_p3, PairArea.peak]
  upper_strict := by norm_num [endpoint, pair13_p0, pair13_p1, pair13_p2, pair13_p3, PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds pair13_p0_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair13_p0, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair13_p0])
      (by norm_num [coefficientLower, pair13_p0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, pair13_p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds pair13_p1_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair13_p1, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair13_p1])
      (by norm_num [coefficientLower, pair13_p1, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, pair13_p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds pair13_p2_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair13_p2, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair13_p2])
      (by norm_num [coefficientLower, pair13_p2, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, pair13_p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds pair13_p3_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair13_p3, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair13_p3])
      (by norm_num [coefficientLower, pair13_p3, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, pair13_p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def pair12_p0 : Point := ⟨(1187142647961 / 2000000000000), (237570232669963561143253 / 1000000000000000000000000), (118785116334981780571627 / 500000000000000000000000)⟩
private theorem pair12_p0_valid : pair12_p0.Valid := by
  norm_num [Point.Valid, pair12_p0]

private def pair12_p1 : Point := ⟨(5935713392561 / 10000000000000), (118785124758559255326467 / 500000000000000000000000), (47514049903423702130587 / 200000000000000000000000)⟩
private theorem pair12_p1_valid : pair12_p1.Valid := by
  norm_num [Point.Valid, pair12_p1]

private def pair12_p2 : Point := ⟨(3898990166091 / 2500000000000), (3402950644823025556673481 / 1000000000000000000000000), (1701475322411512778336741 / 500000000000000000000000)⟩
private theorem pair12_p2_valid : pair12_p2.Valid := by
  norm_num [Point.Valid, pair12_p2]

private def pair12_p3 : Point := ⟨(15595960955867 / 10000000000000), (3402950820088239088733153 / 1000000000000000000000000), (1701475410044119544366577 / 500000000000000000000000)⟩
private theorem pair12_p3_valid : pair12_p3.Valid := by
  norm_num [Point.Valid, pair12_p3]

private def pair12 : PairBox (124/45) (3/2) 1 2 ((835087539 / 10000000000) - (1407940694199 / 100000000000000)) ((83508755901 / 1000000000000) - (351985173549 / 25000000000000)) where
  lower := ⟨endpoint pair12_p0 pair12_p0_valid, endpoint pair12_p1 pair12_p1_valid, by norm_num [endpoint, pair12_p0, pair12_p1]⟩
  upper := ⟨endpoint pair12_p2 pair12_p2_valid, endpoint pair12_p3 pair12_p3_valid, by norm_num [endpoint, pair12_p2, pair12_p3]⟩
  lower_strict := by norm_num [endpoint, pair12_p0, pair12_p1, pair12_p2, pair12_p3, PairArea.peak]
  lower_peak := by norm_num [endpoint, pair12_p0, pair12_p1, pair12_p2, pair12_p3, PairArea.peak]
  upper_peak := by norm_num [endpoint, pair12_p0, pair12_p1, pair12_p2, pair12_p3, PairArea.peak]
  upper_strict := by norm_num [endpoint, pair12_p0, pair12_p1, pair12_p2, pair12_p3, PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds pair12_p0_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair12_p0, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair12_p0])
      (by norm_num [coefficientLower, pair12_p0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, pair12_p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds pair12_p1_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair12_p1, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair12_p1])
      (by norm_num [coefficientLower, pair12_p1, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, pair12_p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds pair12_p2_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair12_p2, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair12_p2])
      (by norm_num [coefficientLower, pair12_p2, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, pair12_p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds pair12_p3_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, pair12_p3, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [pair12_p3])
      (by norm_num [coefficientLower, pair12_p3, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, pair12_p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def low13_p0 : Point := ⟨(4560427439161 / 10000000000000), (114913446187098075298551 / 1000000000000000000000000), (14364180773387259412319 / 125000000000000000000000)⟩
private theorem low13_p0_valid : low13_p0.Valid := by
  norm_num [Point.Valid, low13_p0]

private def low13_p1 : Point := ⟨(1140106859791 / 2500000000000), (57456723093653189197329 / 500000000000000000000000), (114913446187306378394659 / 1000000000000000000000000)⟩
private theorem low13_p1_valid : low13_p1.Valid := by
  norm_num [Point.Valid, low13_p1]

private def low13_p2 : Point := ⟨(5329972394271 / 5000000000000), (596280113847780450655889 / 500000000000000000000000), (1192560227695560901311779 / 1000000000000000000000000)⟩
private theorem low13_p2_valid : low13_p2.Valid := by
  norm_num [Point.Valid, low13_p2]

private def low13_p3 : Point := ⟨(2131988957709 / 2000000000000), (1192560227696485718285773 / 1000000000000000000000000), (596280113848242859142887 / 500000000000000000000000)⟩
private theorem low13_p3_valid : low13_p3.Valid := by
  norm_num [Point.Valid, low13_p3]

private def low13 : PairBox (124/45) (3/2) 1 3 (835087539 / 10000000000) (835087539 / 10000000000) where
  lower := ⟨endpoint low13_p0 low13_p0_valid, endpoint low13_p1 low13_p1_valid, by norm_num [endpoint, low13_p0, low13_p1]⟩
  upper := ⟨endpoint low13_p2 low13_p2_valid, endpoint low13_p3 low13_p3_valid, by norm_num [endpoint, low13_p2, low13_p3]⟩
  lower_strict := by norm_num [endpoint, low13_p0, low13_p1, low13_p2, low13_p3, PairArea.peak]
  lower_peak := by norm_num [endpoint, low13_p0, low13_p1, low13_p2, low13_p3, PairArea.peak]
  upper_peak := by norm_num [endpoint, low13_p0, low13_p1, low13_p2, low13_p3, PairArea.peak]
  upper_strict := by norm_num [endpoint, low13_p0, low13_p1, low13_p2, low13_p3, PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds low13_p0_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, low13_p0, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [low13_p0])
      (by norm_num [coefficientLower, low13_p0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, low13_p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds low13_p1_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, low13_p1, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [low13_p1])
      (by norm_num [coefficientLower, low13_p1, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, low13_p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds low13_p2_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, low13_p2, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [low13_p2])
      (by norm_num [coefficientLower, low13_p2, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, low13_p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds low13_p3_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, low13_p3, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [low13_p3])
      (by norm_num [coefficientLower, low13_p3, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, low13_p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def low12_p0 : Point := ⟨(1187142647961 / 2000000000000), (237570232669963561143253 / 1000000000000000000000000), (118785116334981780571627 / 500000000000000000000000)⟩
private theorem low12_p0_valid : low12_p0.Valid := by
  norm_num [Point.Valid, low12_p0]

private def low12_p1 : Point := ⟨(5935713239811 / 10000000000000), (47514046534125057835257 / 200000000000000000000000), (118785116335312644588143 / 500000000000000000000000)⟩
private theorem low12_p1_valid : low12_p1.Valid := by
  norm_num [Point.Valid, low12_p1]

private def low12_p2 : Point := ⟨(15595960955859 / 10000000000000), (1701475410041714557571827 / 500000000000000000000000), (680590164016685823028731 / 200000000000000000000000)⟩
private theorem low12_p2_valid : low12_p2.Valid := by
  norm_num [Point.Valid, low12_p2]

private def low12_p3 : Point := ⟨(15595960955867 / 10000000000000), (3402950820088239088733153 / 1000000000000000000000000), (1701475410044119544366577 / 500000000000000000000000)⟩
private theorem low12_p3_valid : low12_p3.Valid := by
  norm_num [Point.Valid, low12_p3]

private def low12 : PairBox (124/45) (3/2) 1 2 ((835087539 / 10000000000) - (1407940694199 / 100000000000000)) ((835087539 / 10000000000) - (351985173549 / 25000000000000)) where
  lower := ⟨endpoint low12_p0 low12_p0_valid, endpoint low12_p1 low12_p1_valid, by norm_num [endpoint, low12_p0, low12_p1]⟩
  upper := ⟨endpoint low12_p2 low12_p2_valid, endpoint low12_p3 low12_p3_valid, by norm_num [endpoint, low12_p2, low12_p3]⟩
  lower_strict := by norm_num [endpoint, low12_p0, low12_p1, low12_p2, low12_p3, PairArea.peak]
  lower_peak := by norm_num [endpoint, low12_p0, low12_p1, low12_p2, low12_p3, PairArea.peak]
  upper_peak := by norm_num [endpoint, low12_p0, low12_p1, low12_p2, low12_p3, PairArea.peak]
  upper_strict := by norm_num [endpoint, low12_p0, low12_p1, low12_p2, low12_p3, PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds low12_p0_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, low12_p0, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [low12_p0])
      (by norm_num [coefficientLower, low12_p0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, low12_p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds low12_p1_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, low12_p1, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [low12_p1])
      (by norm_num [coefficientLower, low12_p1, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, low12_p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds low12_p2_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, low12_p2, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [low12_p2])
      (by norm_num [coefficientLower, low12_p2, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, low12_p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds low12_p3_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, low12_p3, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [low12_p3])
      (by norm_num [coefficientLower, low12_p3, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, low12_p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def high13_p0 : Point := ⟨(4560427525277 / 10000000000000), (28728363041626995628599 / 250000000000000000000000), (114913452166507982514397 / 1000000000000000000000000)⟩
private theorem high13_p0_valid : high13_p0.Valid := by
  norm_num [Point.Valid, high13_p0]

private def high13_p1 : Point := ⟨(28502672033 / 62500000000), (448880672526235490693 / 3906250000000000000000), (114913452166716285617409 / 1000000000000000000000000)⟩
private theorem high13_p1_valid : high13_p1.Valid := by
  norm_num [Point.Valid, high13_p1]

private def high13_p2 : Point := ⟨(10659944691653 / 10000000000000), (47702407913094555006741 / 40000000000000000000000), (596280098913681937584263 / 500000000000000000000000)⟩
private theorem high13_p2_valid : high13_p2.Valid := by
  norm_num [Point.Valid, high13_p2]

private def high13_p3 : Point := ⟨(1332493086457 / 1250000000000), (1192560197828288692127763 / 1000000000000000000000000), (298140049457072173031941 / 250000000000000000000000)⟩
private theorem high13_p3_valid : high13_p3.Valid := by
  norm_num [Point.Valid, high13_p3]

private def high13 : PairBox (124/45) (3/2) 1 3 (83508755901 / 1000000000000) (83508755901 / 1000000000000) where
  lower := ⟨endpoint high13_p0 high13_p0_valid, endpoint high13_p1 high13_p1_valid, by norm_num [endpoint, high13_p0, high13_p1]⟩
  upper := ⟨endpoint high13_p2 high13_p2_valid, endpoint high13_p3 high13_p3_valid, by norm_num [endpoint, high13_p2, high13_p3]⟩
  lower_strict := by norm_num [endpoint, high13_p0, high13_p1, high13_p2, high13_p3, PairArea.peak]
  lower_peak := by norm_num [endpoint, high13_p0, high13_p1, high13_p2, high13_p3, PairArea.peak]
  upper_peak := by norm_num [endpoint, high13_p0, high13_p1, high13_p2, high13_p3, PairArea.peak]
  upper_strict := by norm_num [endpoint, high13_p0, high13_p1, high13_p2, high13_p3, PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds high13_p0_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, high13_p0, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [high13_p0])
      (by norm_num [coefficientLower, high13_p0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, high13_p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds high13_p1_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, high13_p1, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [high13_p1])
      (by norm_num [coefficientLower, high13_p1, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, high13_p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds high13_p2_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, high13_p2, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [high13_p2])
      (by norm_num [coefficientLower, high13_p2, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, high13_p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds high13_p3_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, high13_p3, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [high13_p3])
      (by norm_num [coefficientLower, high13_p3, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, high13_p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def high12_p0 : Point := ⟨(1483928348139 / 2500000000000), (47514049903313414120099 / 200000000000000000000000), (14848140594785441912531 / 62500000000000000000000)⟩
private theorem high12_p0_valid : high12_p0.Valid := by
  norm_num [Point.Valid, high12_p0]

private def high12_p1 : Point := ⟨(5935713392561 / 10000000000000), (118785124758559255326467 / 500000000000000000000000), (47514049903423702130587 / 200000000000000000000000)⟩
private theorem high12_p1_valid : high12_p1.Valid := by
  norm_num [Point.Valid, high12_p1]

private def high12_p2 : Point := ⟨(3898990166091 / 2500000000000), (3402950644823025556673481 / 1000000000000000000000000), (1701475322411512778336741 / 500000000000000000000000)⟩
private theorem high12_p2_valid : high12_p2.Valid := by
  norm_num [Point.Valid, high12_p2]

private def high12_p3 : Point := ⟨(15595960664371 / 10000000000000), (680590128965446856685239 / 200000000000000000000000), (850737661206808570856549 / 250000000000000000000000)⟩
private theorem high12_p3_valid : high12_p3.Valid := by
  norm_num [Point.Valid, high12_p3]

private def high12 : PairBox (124/45) (3/2) 1 2 ((83508755901 / 1000000000000) - (1407940694199 / 100000000000000)) ((83508755901 / 1000000000000) - (351985173549 / 25000000000000)) where
  lower := ⟨endpoint high12_p0 high12_p0_valid, endpoint high12_p1 high12_p1_valid, by norm_num [endpoint, high12_p0, high12_p1]⟩
  upper := ⟨endpoint high12_p2 high12_p2_valid, endpoint high12_p3 high12_p3_valid, by norm_num [endpoint, high12_p2, high12_p3]⟩
  lower_strict := by norm_num [endpoint, high12_p0, high12_p1, high12_p2, high12_p3, PairArea.peak]
  lower_peak := by norm_num [endpoint, high12_p0, high12_p1, high12_p2, high12_p3, PairArea.peak]
  upper_peak := by norm_num [endpoint, high12_p0, high12_p1, high12_p2, high12_p3, PairArea.peak]
  upper_strict := by norm_num [endpoint, high12_p0, high12_p1, high12_p2, high12_p3, PairArea.peak]
  lower_left := by
    have h := Point.curve_bounds high12_p0_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, high12_p0, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [high12_p0])
      (by norm_num [coefficientLower, high12_p0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, high12_p0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  lower_right := by
    have h := Point.curve_bounds high12_p1_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, high12_p1, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [high12_p1])
      (by norm_num [coefficientLower, high12_p1, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, high12_p1, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_left := by
    have h := Point.curve_bounds high12_p2_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, high12_p2, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [high12_p2])
      (by norm_num [coefficientLower, high12_p2, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_lt_of_le (by norm_num [endpoint, high12_p2, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  upper_right := by
    have h := Point.curve_bounds high12_p3_valid 40 (3/2) 1 2 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, high12_p3, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [high12_p3])
      (by norm_num [coefficientLower, high12_p3, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact lt_of_le_of_lt h.2 (by norm_num [endpoint, high12_p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

def certificate : Certificate (124/45) (3/2) 40 (34906425215921 / 250000000000000) (27925140172737 / 200000000000000) where
  parameter := by norm_num
  premium := by norm_num
  premium_le_two := by norm_num
  cost_pos := by norm_num
  zLo := (835087539 / 10000000000)
  zHi := (83508755901 / 1000000000000)
  wLo := (351985173549 / 25000000000000)
  wHi := (1407940694199 / 100000000000000)
  adjacentHi := (3445285980767 / 50000000000000)
  zLo_pos := by norm_num
  gain_order := by norm_num
  pair12 := by
    intro cost hc
    have h := Shape124NominalPairs.pair12_tube cost hc
    exact ⟨h.1, h.2.1.2⟩
  pair23 := by
    intro cost hc
    have h := Shape124NominalPairs.pair23_tube cost hc
    exact ⟨h.1, h.2.1⟩
  nn_le := by norm_num
  nonnegative := by norm_num
  rectangle := {
    pair23 := pair23
    pair13 := pair13
    pair12 := pair12
    gamma_a := by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3]
    a_u := by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3]
    u_zeta := by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3]
    zeta_b := by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3]
    b_beta := by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3]
  }
  low13 := low13
  low12 := low12
  high13 := high13
  high12 := high12
  low_geometry := by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3]
  high_geometry := by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3]
  nonresonant := RationalScaleBounds.shape124_nonresonant
  lowerQ := by norm_num [couplingLo, durationLo, durationHi, thetaLo, thetaHi, pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3, RationalPairQuadrature.areaLower, RationalPairQuadrature.areaUpper, RationalPairQuadrature.durationLower, RationalPairQuadrature.durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  upperQ := by norm_num [couplingHi, durationLo, durationHi, thetaLo, thetaHi, pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3, RationalPairQuadrature.areaLower, RationalPairQuadrature.areaUpper, RationalPairQuadrature.durationLower, RationalPairQuadrature.durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]
  outerLower := by
    have h := Point.bandArea_bounds high13_p1_valid high13_p2_valid 40 (3/2) 1 3 (83508755901 / 1000000000000)
      (by norm_num [high13_p1, high13_p2]) (by norm_num [high13_p2])
    exact le_trans (by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3, RationalPairQuadrature.areaLower, RationalPairQuadrature.areaUpper, RationalPairQuadrature.durationLower, RationalPairQuadrature.durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  outerTest := (417543769 / 5000000000)
  outerTest_le := by norm_num
  outerTest_left := by
    have h := Point.curve_bounds low13_p0_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, low13_p0, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [low13_p0])
      (by norm_num [coefficientLower, low13_p0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact le_trans (by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  outerTest_right := by
    have h := Point.curve_bounds low13_p3_valid 40 (3/2) 1 3 (by norm_num)
      (by norm_num [RationalPowerBounds.expLower, low13_p3, Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [low13_p3])
      (by norm_num [coefficientLower, low13_p3, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    exact le_trans (by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
  outerUpper := by
    have h := Point.bandArea_bounds low13_p0_valid low13_p3_valid 40 (3/2) 1 3 (417543769 / 5000000000)
      (by norm_num [low13_p0, low13_p3]) (by norm_num [low13_p3])
    exact h.2.trans (by norm_num [pair23, pair13, pair12, low13, low12, high13, high12, endpoint, pair23_p0, pair23_p1, pair23_p2, pair23_p3, pair13_p0, pair13_p1, pair13_p2, pair13_p3, pair12_p0, pair12_p1, pair12_p2, pair12_p3, low13_p0, low13_p1, low13_p2, low13_p3, low12_p0, low12_p1, low12_p2, low12_p3, high13_p0, high13_p1, high13_p2, high13_p3, high12_p0, high12_p1, high12_p2, high12_p3, RationalPairQuadrature.areaLower, RationalPairQuadrature.areaUpper, RationalPairQuadrature.durationLower, RationalPairQuadrature.durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

end ItoPort.Shape124NominalFourData
