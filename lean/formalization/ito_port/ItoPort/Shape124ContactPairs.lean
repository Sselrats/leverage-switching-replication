import ItoPort.Shape124NumericKernel
import ItoPort.NormalizedPremiumPairCertificate

/-! Exact finite pair certificates across the entire premium-contact bracket
and at its two endpoints. Candidate states are not assumed to be roots. -/

noncomputable section
namespace ItoPort.Shape124ContactPairs
open Switching Set Shape124NumericKernel RationalPairQuadrature
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def left13_uL : Point := ⟨(2003076273208293593 / 5000000000000000000), (40203467425484924831631 / 500000000000000000000000), (80406934850969849663263 / 1000000000000000000000000)⟩
private theorem left13_uL_valid : left13_uL.Valid := by
  norm_num [Point.Valid, left13_uL]

private def left13_uU : Point := ⟨(4006152546419340871 / 10000000000000000000), (80406934851122145999187 / 1000000000000000000000000), (20101733712780536499797 / 250000000000000000000000)⟩
private theorem left13_uU_valid : left13_uU.Valid := by
  norm_num [Point.Valid, left13_uU]

private def left13_wL : Point := ⟨(10049434515335825157 / 10000000000000000000), (506840569001116462665979 / 500000000000000000000000), (1013681138002232925331959 / 1000000000000000000000000)⟩
private theorem left13_wL_valid : left13_wL.Valid := by
  norm_num [Point.Valid, left13_wL]

private def left13_wU : Point := ⟨(10049434515338634801 / 10000000000000000000), (1013681138003013869898753 / 1000000000000000000000000), (506840569001506934949377 / 500000000000000000000000)⟩
private theorem left13_wU_valid : left13_wU.Valid := by
  norm_num [Point.Valid, left13_wU]

private def left13_a0 : Point := ⟨(2003076273209554743 / 5000000000000000000), (1608138697022186978671 / 20000000000000000000000), (80406934851109348933551 / 1000000000000000000000000)⟩
private theorem left13_a0_valid : left13_a0.Valid := by
  norm_num [Point.Valid, left13_a0]

private def left13_b0 : Point := ⟨(2512358628834015311 / 2500000000000000000), (202736227600459709210229 / 200000000000000000000000), (506840569001149273025573 / 500000000000000000000000)⟩
private theorem left13_b0_valid : left13_b0.Valid := by
  norm_num [Point.Valid, left13_b0]

theorem left13 :
    ∀ eta ∈ Icc (34907951 / 25000000) (34907951 / 25000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 1 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 1 3 ∈ Icc (6229370957563 / 100000000000000) (622937095756901 / 10000000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 1 3 eta ∈ Icc (2003076273208293593 / 5000000000000000000) (4006152546419340871 / 10000000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 1 3 eta ∈ Icc (10049434515335825157 / 10000000000000000000) (10049434515338634801 / 10000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (24333480303 / 390625000000)) (a0 := (2003076273209554743 / 5000000000000000000)) (b0 := (2512358628834015311 / 2500000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds left13_uL_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_uL])
        (by norm_num [coefficientLower, left13_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left13_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left13_uU_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_uU])
        (by norm_num [coefficientLower, left13_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [left13_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left13_wL_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_wL])
        (by norm_num [coefficientLower, left13_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left13_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left13_wU_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_wU])
        (by norm_num [coefficientLower, left13_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left13_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left13_a0_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_a0])
        (by norm_num [coefficientLower, left13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left13_a0_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_a0])
        (by norm_num [coefficientLower, left13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left13_b0_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_b0])
        (by norm_num [coefficientLower, left13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left13_b0_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_b0])
        (by norm_num [coefficientLower, left13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds left13_uL_valid left13_wU_valid 40 (34907951 / 25000000) 1 3 (6229370957563 / 100000000000000)
        (by norm_num [left13_uL, left13_wU]) (by norm_num [left13_wU])
      exact le_trans (by norm_num [left13_uL, left13_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds left13_a0_valid left13_b0_valid 40 (34907951 / 25000000) 1 3 (24333480303 / 390625000000)
        (by norm_num [left13_a0, left13_b0]) (by norm_num [left13_b0])
      exact h.2.trans (by norm_num [left13_a0, left13_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def left23_uL : Point := ⟨(129475738143605041 / 625000000000000000), (6531602668577611251051 / 500000000000000000000000), (13063205337155222502103 / 1000000000000000000000000)⟩
private theorem left23_uL_valid : left23_uL.Valid := by
  norm_num [Point.Valid, left23_uL]

private def left23_uU : Point := ⟨(517902952576162287 / 2500000000000000000), (13063205337276307225041 / 1000000000000000000000000), (6531602668638153612521 / 500000000000000000000000)⟩
private theorem left23_uU_valid : left23_uU.Valid := by
  norm_num [Point.Valid, left23_uU]

private def left23_wL : Point := ⟨(1715674441659291139 / 2000000000000000000), (655380421868290552439181 / 1000000000000000000000000), (327690210934145276219591 / 500000000000000000000000)⟩
private theorem left23_wL_valid : left23_wL.Valid := by
  norm_num [Point.Valid, left23_wL]

private def left23_wU : Point := ⟨(8578372208300511797 / 10000000000000000000), (327690210934572225829537 / 500000000000000000000000), (26215216874765778066363 / 40000000000000000000000)⟩
private theorem left23_wU_valid : left23_wU.Valid := by
  norm_num [Point.Valid, left23_wU]

private def left23_a0 : Point := ⟨(2071611810304063607 / 10000000000000000000), (326580133431653321183 / 25000000000000000000000), (13063205337266132847321 / 1000000000000000000000000)⟩
private theorem left23_a0_valid : left23_a0.Valid := by
  norm_num [Point.Valid, left23_a0]

private def left23_b0 : Point := ⟨(8578372208296796517 / 10000000000000000000), (655380421868362303011509 / 1000000000000000000000000), (65538042186836230301151 / 100000000000000000000000)⟩
private theorem left23_b0_valid : left23_b0.Valid := by
  norm_num [Point.Valid, left23_b0]

theorem left23 :
    ∀ eta ∈ Icc (34907951 / 25000000) (34907951 / 25000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 2 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 2 3 ∈ Icc (55648013677 / 6250000000000) (89036821883801 / 10000000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 2 3 eta ∈ Icc (129475738143605041 / 625000000000000000) (517902952576162287 / 2500000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 2 3 eta ∈ Icc (1715674441659291139 / 2000000000000000000) (8578372208300511797 / 10000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (890368218837 / 100000000000000)) (a0 := (2071611810304063607 / 10000000000000000000)) (b0 := (8578372208296796517 / 10000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds left23_uL_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_uL])
        (by norm_num [coefficientLower, left23_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left23_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left23_uU_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_uU])
        (by norm_num [coefficientLower, left23_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [left23_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left23_wL_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_wL])
        (by norm_num [coefficientLower, left23_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left23_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left23_wU_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_wU])
        (by norm_num [coefficientLower, left23_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left23_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left23_a0_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_a0])
        (by norm_num [coefficientLower, left23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left23_a0_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_a0])
        (by norm_num [coefficientLower, left23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left23_b0_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_b0])
        (by norm_num [coefficientLower, left23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left23_b0_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_b0])
        (by norm_num [coefficientLower, left23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds left23_uL_valid left23_wU_valid 40 (34907951 / 25000000) 2 3 (55648013677 / 6250000000000)
        (by norm_num [left23_uL, left23_wU]) (by norm_num [left23_wU])
      exact le_trans (by norm_num [left23_uL, left23_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds left23_a0_valid left23_b0_valid 40 (34907951 / 25000000) 2 3 (890368218837 / 100000000000000)
        (by norm_num [left23_a0, left23_b0]) (by norm_num [left23_b0])
      exact h.2.trans (by norm_num [left23_a0, left23_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def right13_uL : Point := ⟨(2003076321896472631 / 5000000000000000000), (80406940236503364626023 / 1000000000000000000000000), (10050867529562920578253 / 125000000000000000000000)⟩
private theorem right13_uL_valid : right13_uL.Valid := by
  norm_num [Point.Valid, right13_uL]

private def right13_uU : Point := ⟨(4006152643795698947 / 10000000000000000000), (80406940236655660968447 / 1000000000000000000000000), (157044805149718087829 / 1953125000000000000000)⟩
private theorem right13_uU_valid : right13_uU.Valid := by
  norm_num [Point.Valid, right13_uU]

private def right13_wL : Point := ⟨(10049434644653509379 / 10000000000000000000), (1013681173946268548516717 / 1000000000000000000000000), (506840586973134274258359 / 500000000000000000000000)⟩
private theorem right13_wL_valid : right13_wL.Valid := by
  norm_num [Point.Valid, right13_wL]

private def right13_wU : Point := ⟨(5024717322328159511 / 5000000000000000000), (1013681173947049492823203 / 1000000000000000000000000), (253420293486762373205801 / 250000000000000000000000)⟩
private theorem right13_wU_valid : right13_wU.Valid := by
  norm_num [Point.Valid, right13_wU]

private def right13_a0 : Point := ⟨(2003076321897733781 / 5000000000000000000), (10050867529580357987783 / 125000000000000000000000), (16081388047328572780453 / 200000000000000000000000)⟩
private theorem right13_a0_valid : right13_a0.Valid := by
  norm_num [Point.Valid, right13_a0]

private def right13_b0 : Point := ⟨(2009886928930749093 / 2000000000000000000), (253420293486583542239859 / 250000000000000000000000), (1013681173946334168959437 / 1000000000000000000000000)⟩
private theorem right13_b0_valid : right13_b0.Valid := by
  norm_num [Point.Valid, right13_b0]

theorem right13 :
    ∀ eta ∈ Icc (69815903 / 50000000) (69815903 / 50000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 1 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 1 3 ∈ Icc (778671414627 / 12500000000000) (622937131702201 / 10000000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 1 3 eta ∈ Icc (2003076321896472631 / 5000000000000000000) (4006152643795698947 / 10000000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 1 3 eta ∈ Icc (10049434644653509379 / 10000000000000000000) (5024717322328159511 / 5000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (6229371317021 / 100000000000000)) (a0 := (2003076321897733781 / 5000000000000000000)) (b0 := (2009886928930749093 / 2000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds right13_uL_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_uL])
        (by norm_num [coefficientLower, right13_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right13_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right13_uU_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_uU])
        (by norm_num [coefficientLower, right13_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [right13_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right13_wL_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_wL])
        (by norm_num [coefficientLower, right13_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right13_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right13_wU_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_wU])
        (by norm_num [coefficientLower, right13_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right13_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right13_a0_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_a0])
        (by norm_num [coefficientLower, right13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right13_a0_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_a0])
        (by norm_num [coefficientLower, right13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right13_b0_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_b0])
        (by norm_num [coefficientLower, right13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right13_b0_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_b0])
        (by norm_num [coefficientLower, right13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds right13_uL_valid right13_wU_valid 40 (69815903 / 50000000) 1 3 (778671414627 / 12500000000000)
        (by norm_num [right13_uL, right13_wU]) (by norm_num [right13_wU])
      exact le_trans (by norm_num [right13_uL, right13_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds right13_a0_valid right13_b0_valid 40 (69815903 / 50000000) 1 3 (6229371317021 / 100000000000000)
        (by norm_num [right13_a0, right13_b0]) (by norm_num [right13_b0])
      exact h.2.trans (by norm_num [right13_a0, right13_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def right23_uL : Point := ⟨(517902972924750259 / 2500000000000000000), (1632900843948377493187 / 125000000000000000000000), (13063206751587019945497 / 1000000000000000000000000)⟩
private theorem right23_uL_valid : right23_uL.Valid := by
  norm_num [Point.Valid, right23_uL]

private def right23_uU : Point := ⟨(2071611891705969527 / 10000000000000000000), (3265801687927026164853 / 250000000000000000000000), (13063206751708104659413 / 1000000000000000000000000)⟩
private theorem right23_uU_valid : right23_uU.Valid := by
  norm_num [Point.Valid, right23_uU]

private def right23_wL : Point := ⟨(8578372326825568033 / 10000000000000000000), (131076089364258336397461 / 200000000000000000000000), (327690223410645840993653 / 500000000000000000000000)⟩
private theorem right23_wL_valid : right23_wL.Valid := by
  norm_num [Point.Valid, right23_wL]

private def right23_wU : Point := ⟨(1072296540853703017 / 1250000000000000000), (655380446822145581438433 / 1000000000000000000000000), (327690223411072790719217 / 500000000000000000000000)⟩
private theorem right23_wU_valid : right23_wU.Valid := by
  norm_num [Point.Valid, right23_wU]

private def right23_a0 : Point := ⟨(2071611891705383987 / 10000000000000000000), (2612641350339586059673 / 200000000000000000000000), (6531603375848965149183 / 500000000000000000000000)⟩
private theorem right23_a0_valid : right23_a0.Valid := by
  norm_num [Point.Valid, right23_a0]

private def right23_b0 : Point := ⟨(1715674465365181771 / 2000000000000000000), (327690223410681716280687 / 500000000000000000000000), (5243043574570907460491 / 8000000000000000000000)⟩
private theorem right23_b0_valid : right23_b0.Valid := by
  norm_num [Point.Valid, right23_b0]

theorem right23 :
    ∀ eta ∈ Icc (69815903 / 50000000) (69815903 / 50000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 2 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 2 3 ∈ Icc (445184153171 / 50000000000000) (89036830634801 / 10000000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 2 3 eta ∈ Icc (517902972924750259 / 2500000000000000000) (2071611891705969527 / 10000000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 2 3 eta ∈ Icc (8578372326825568033 / 10000000000000000000) (1072296540853703017 / 1250000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (890368306347 / 100000000000000)) (a0 := (2071611891705383987 / 10000000000000000000)) (b0 := (1715674465365181771 / 2000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds right23_uL_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_uL])
        (by norm_num [coefficientLower, right23_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right23_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right23_uU_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_uU])
        (by norm_num [coefficientLower, right23_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [right23_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right23_wL_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_wL])
        (by norm_num [coefficientLower, right23_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right23_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right23_wU_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_wU])
        (by norm_num [coefficientLower, right23_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right23_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right23_a0_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_a0])
        (by norm_num [coefficientLower, right23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right23_a0_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_a0])
        (by norm_num [coefficientLower, right23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right23_b0_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_b0])
        (by norm_num [coefficientLower, right23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right23_b0_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_b0])
        (by norm_num [coefficientLower, right23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds right23_uL_valid right23_wU_valid 40 (69815903 / 50000000) 2 3 (445184153171 / 50000000000000)
        (by norm_num [right23_uL, right23_wU]) (by norm_num [right23_wU])
      exact le_trans (by norm_num [right23_uL, right23_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds right23_a0_valid right23_b0_valid 40 (69815903 / 50000000) 2 3 (890368306347 / 100000000000000)
        (by norm_num [right23_a0, right23_b0]) (by norm_num [right23_b0])
      exact h.2.trans (by norm_num [right23_a0, right23_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def whole13_uL : Point := ⟨(801230495819516187 / 2000000000000000000), (80406931127799683524363 / 1000000000000000000000000), (20101732781949920881091 / 250000000000000000000000)⟩
private theorem whole13_uL_valid : whole13_uL.Valid := by
  norm_num [Point.Valid, whole13_uL]

private def whole13_uU : Point := ⟨(1001538327140394621 / 2500000000000000000), (80406977002453770896513 / 1000000000000000000000000), (40203488501226885448257 / 500000000000000000000000)⟩
private theorem whole13_uU_valid : whole13_uU.Valid := by
  norm_num [Point.Valid, whole13_uU]

private def whole13_wL : Point := ⟨(10049433737705736913 / 10000000000000000000), (202736184371770557622763 / 200000000000000000000000), (126710115232356598514227 / 125000000000000000000000)⟩
private theorem whole13_wL_valid : whole13_wL.Valid := by
  norm_num [Point.Valid, whole13_wL]

private def whole13_wU : Point := ⟨(10049434812698534273 / 10000000000000000000), (1013681220654625215380963 / 1000000000000000000000000), (253420305163656303845241 / 250000000000000000000000)⟩
private theorem whole13_wU_valid : whole13_wU.Valid := by
  norm_num [Point.Valid, whole13_wU]

private def whole13_a0 : Point := ⟨(4006152942518879211 / 10000000000000000000), (16081391351590750073509 / 200000000000000000000000), (40203478378976875183773 / 500000000000000000000000)⟩
private theorem whole13_a0_valid : whole13_a0.Valid := by
  norm_num [Point.Valid, whole13_a0]

private def whole13_b0 : Point := ⟨(1256179292482479097 / 1250000000000000000), (202736217845686141920737 / 200000000000000000000000), (506840544614215354801843 / 500000000000000000000000)⟩
private theorem whole13_b0_valid : whole13_b0.Valid := by
  norm_num [Point.Valid, whole13_b0]

theorem whole13 :
    ∀ eta ∈ Icc (34907951 / 25000000) (69815903 / 50000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 1 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 1 3 ∈ Icc (6229370957563 / 100000000000000) (38933578881057 / 625000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 1 3 eta ∈ Icc (801230495819516187 / 2000000000000000000) (1001538327140394621 / 2500000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 1 3 eta ∈ Icc (10049433737705736913 / 10000000000000000000) (10049434812698534273 / 10000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (6229371317021 / 100000000000000)) (a0 := (4006152942518879211 / 10000000000000000000)) (b0 := (1256179292482479097 / 1250000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds whole13_uL_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_uL])
        (by norm_num [coefficientLower, whole13_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole13_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole13_uU_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_uU])
        (by norm_num [coefficientLower, whole13_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [whole13_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole13_wL_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_wL])
        (by norm_num [coefficientLower, whole13_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole13_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole13_wU_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_wU])
        (by norm_num [coefficientLower, whole13_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole13_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole13_a0_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_a0])
        (by norm_num [coefficientLower, whole13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole13_a0_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_a0])
        (by norm_num [coefficientLower, whole13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole13_b0_valid 40 (34907951 / 25000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_b0])
        (by norm_num [coefficientLower, whole13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole13_b0_valid 40 (69815903 / 50000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_b0])
        (by norm_num [coefficientLower, whole13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds whole13_uL_valid whole13_wU_valid 40 (34907951 / 25000000) 1 3 (6229370957563 / 100000000000000)
        (by norm_num [whole13_uL, whole13_wU]) (by norm_num [whole13_wU])
      exact le_trans (by norm_num [whole13_uL, whole13_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds whole13_a0_valid whole13_b0_valid 40 (69815903 / 50000000) 1 3 (6229371317021 / 100000000000000)
        (by norm_num [whole13_a0, whole13_b0]) (by norm_num [whole13_b0])
      exact h.2.trans (by norm_num [whole13_a0, whole13_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def whole23_uL : Point := ⟨(517902947558176747 / 2500000000000000000), (13063204988505650010751 / 1000000000000000000000000), (102056288972700390709 / 7812500000000000000000)⟩
private theorem whole23_uL_valid : whole23_uL.Valid := by
  norm_num [Point.Valid, whole23_uL]

private def whole23_uU : Point := ⟨(517903134307748649 / 2500000000000000000), (6531608984186929954743 / 500000000000000000000000), (13063217968373859909487 / 1000000000000000000000000)⟩
private theorem whole23_uU_valid : whole23_uU.Valid := by
  norm_num [Point.Valid, whole23_uU]

private def whole23_wL : Point := ⟨(1072296473147425959 / 1250000000000000000), (32769016639639676943911 / 50000000000000000000000), (655380332792793538878221 / 1000000000000000000000000)⟩
private theorem whole23_wL_valid : whole23_wL.Valid := by
  norm_num [Point.Valid, whole23_wL]

private def whole23_wU : Point := ⟨(8578372385889407891 / 10000000000000000000), (655380459255537247513627 / 1000000000000000000000000), (163845114813884311878407 / 250000000000000000000000)⟩
private theorem whole23_wU_valid : whole23_wU.Valid := by
  norm_num [Point.Valid, whole23_wU]

private def whole23_a0 : Point := ⟨(1035806102217708777 / 5000000000000000000), (6531606092852665459533 / 500000000000000000000000), (13063212185705330919067 / 1000000000000000000000000)⟩
private theorem whole23_a0_valid : whole23_a0.Valid := by
  norm_num [Point.Valid, whole23_a0]

private def whole23_b0 : Point := ⟨(2144593036199321329 / 2500000000000000000), (327690204250155117913809 / 500000000000000000000000), (655380408500310235827619 / 1000000000000000000000000)⟩
private theorem whole23_b0_valid : whole23_b0.Valid := by
  norm_num [Point.Valid, whole23_b0]

theorem whole23 :
    ∀ eta ∈ Icc (34907951 / 25000000) (69815903 / 50000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 2 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 2 3 ∈ Icc (55648013677 / 6250000000000) (89036884577851 / 10000000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 2 3 eta ∈ Icc (517902947558176747 / 2500000000000000000) (517903134307748649 / 2500000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 2 3 eta ∈ Icc (1072296473147425959 / 1250000000000000000) (8578372385889407891 / 10000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (890368306347 / 100000000000000)) (a0 := (1035806102217708777 / 5000000000000000000)) (b0 := (2144593036199321329 / 2500000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds whole23_uL_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_uL])
        (by norm_num [coefficientLower, whole23_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole23_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole23_uU_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_uU])
        (by norm_num [coefficientLower, whole23_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [whole23_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole23_wL_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_wL])
        (by norm_num [coefficientLower, whole23_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole23_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole23_wU_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_wU])
        (by norm_num [coefficientLower, whole23_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole23_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole23_a0_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_a0])
        (by norm_num [coefficientLower, whole23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole23_a0_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_a0])
        (by norm_num [coefficientLower, whole23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole23_b0_valid 40 (34907951 / 25000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_b0])
        (by norm_num [coefficientLower, whole23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole23_b0_valid 40 (69815903 / 50000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_b0])
        (by norm_num [coefficientLower, whole23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds whole23_uL_valid whole23_wU_valid 40 (34907951 / 25000000) 2 3 (55648013677 / 6250000000000)
        (by norm_num [whole23_uL, whole23_wU]) (by norm_num [whole23_wU])
      exact le_trans (by norm_num [whole23_uL, whole23_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds whole23_a0_valid whole23_b0_valid 40 (69815903 / 50000000) 2 3 (890368306347 / 100000000000000)
        (by norm_num [whole23_a0, whole23_b0]) (by norm_num [whole23_b0])
      exact h.2.trans (by norm_num [whole23_a0, whole23_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

end ItoPort.Shape124ContactPairs
