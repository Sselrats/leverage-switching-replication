import ItoPort.Shape124NumericKernel
import ItoPort.NormalizedPairCertificate
import ItoPort.NominalLogCost

/-! Exact finite certificates for the nominal adjacent and outer pairs. Every rational
candidate is checked using integer powers and finite real-arithmetic proofs. -/

noncomputable section
namespace ItoPort.Shape124NominalPairs
open Switching Set Shape124NumericKernel RationalPairQuadrature
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

private def p12_uL : Point := ⟨(58959191737091240359 / 100000000000000000000), (233207208019391480333763 / 1000000000000000000000000), (58301802004847870083441 / 250000000000000000000000)⟩
private theorem p12_uL_valid : p12_uL.Valid := by
  norm_num [Point.Valid, p12_uL]

private def p12_uU : Point := ⟨(14739797934278484653 / 25000000000000000000), (233207208019638875979833 / 1000000000000000000000000), (116603604009819437989917 / 500000000000000000000000)⟩
private theorem p12_uU_valid : p12_uU.Valid := by
  norm_num [Point.Valid, p12_uU]

private def p12_wL : Point := ⟨(39180494019305903883 / 25000000000000000000), (862246193508024160305671 / 250000000000000000000000), (689796954806419328244537 / 200000000000000000000000)⟩
private theorem p12_wL_valid : p12_wL.Valid := by
  norm_num [Point.Valid, p12_wL]

private def p12_wU : Point := ⟨(15672197607726727067 / 10000000000000000000), (344898477403474395801823 / 100000000000000000000000), (3448984774034743958018231 / 1000000000000000000000000)⟩
private theorem p12_wU_valid : p12_wU.Valid := by
  norm_num [Point.Valid, p12_wU]

private def p12_a0 : Point := ⟨(58959191737113900781 / 100000000000000000000), (233207208019638463647453 / 1000000000000000000000000), (116603604009819231823727 / 500000000000000000000000)⟩
private theorem p12_a0_valid : p12_a0.Valid := by
  norm_num [Point.Valid, p12_a0]

private def p12_b0 : Point := ⟨(39180494019305922073 / 25000000000000000000), (689796954806420210700893 / 200000000000000000000000), (1724492387016050526752233 / 500000000000000000000000)⟩
private theorem p12_b0_valid : p12_b0.Valid := by
  norm_num [Point.Valid, p12_b0]

theorem pair12_tube :
    ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000), PairPremiumRegularity.Active (124/45) cost 1 2 (3/2) ∧
      NormalizedPairCertificate.value (124/45) cost (3/2) 1 2 ∈ Icc (6890571961531 / 100000000000000) (3445285980767 / 50000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 1 2 (3/2) ∈ Icc (58959191737091240359 / 100000000000000000000) (14739797934278484653 / 25000000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 1 2 (3/2) ∈ Icc (39180494019305903883 / 25000000000000000000) (15672197607726727067 / 10000000000000000000) := by
  apply NormalizedPairCertificate.certify (z0 := (689057196153399 / 10000000000000000)) (a0 := (58959191737113900781 / 100000000000000000000)) (b0 := (39180494019305922073 / 25000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds p12_uL_valid 40 (3/2) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_uL])
        (by norm_num [coefficientLower, p12_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p12_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p12_uU_valid 40 (3/2) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_uU])
        (by norm_num [coefficientLower, p12_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [p12_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p12_wL_valid 40 (3/2) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_wL])
        (by norm_num [coefficientLower, p12_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p12_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p12_wU_valid 40 (3/2) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_wU])
        (by norm_num [coefficientLower, p12_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p12_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p12_a0_valid 40 (3/2) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_a0])
        (by norm_num [coefficientLower, p12_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p12_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p12_a0_valid 40 (3/2) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_a0])
        (by norm_num [coefficientLower, p12_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p12_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p12_b0_valid 40 (3/2) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_b0])
        (by norm_num [coefficientLower, p12_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p12_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p12_b0_valid 40 (3/2) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_b0])
        (by norm_num [coefficientLower, p12_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p12_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds p12_uL_valid p12_wU_valid 40 (3/2) 1 2 (6890571961531 / 100000000000000)
        (by norm_num [p12_uL, p12_wU]) (by norm_num [p12_wU])
      exact le_trans (by norm_num [p12_uL, p12_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds p12_a0_valid p12_b0_valid 40 (3/2) 1 2 (689057196153399 / 10000000000000000)
        (by norm_num [p12_a0, p12_b0]) (by norm_num [p12_b0])
      exact h.2.trans (by norm_num [p12_a0, p12_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def p23_uL : Point := ⟨(12459838982118682823 / 50000000000000000000), (21733973263976591599837 / 1000000000000000000000000), (10866986631988295799919 / 500000000000000000000000)⟩
private theorem p23_uL_valid : p23_uL.Valid := by
  norm_num [Point.Valid, p23_uL]

private def p23_uU : Point := ⟨(1245983898213282451 / 5000000000000000000), (869358930561782588079 / 40000000000000000000000), (2716746658005570587747 / 125000000000000000000000)⟩
private theorem p23_uU_valid : p23_uU.Valid := by
  norm_num [Point.Valid, p23_uU]

private def p23_wL : Point := ⟨(91859259625116264703 / 100000000000000000000), (395688309002609614717277 / 500000000000000000000000), (158275323601043845886911 / 200000000000000000000000)⟩
private theorem p23_wL_valid : p23_wL.Valid := by
  norm_num [Point.Valid, p23_wL]

private def p23_wU : Point := ⟨(91859259625136207067 / 100000000000000000000), (395688309002846324435501 / 500000000000000000000000), (791376618005692648871003 / 1000000000000000000000000)⟩
private theorem p23_wU_valid : p23_wU.Valid := by
  norm_num [Point.Valid, p23_wU]

private def p23_a0 : Point := ⟨(622991949106640047 / 2500000000000000000), (5433493316011112852741 / 250000000000000000000000), (4346794652808890282193 / 200000000000000000000000)⟩
private theorem p23_a0_valid : p23_a0.Valid := by
  norm_num [Point.Valid, p23_a0]

private def p23_b0 : Point := ⟨(45929629812558148971 / 50000000000000000000), (395688309002610009253969 / 500000000000000000000000), (791376618005220018507939 / 1000000000000000000000000)⟩
private theorem p23_b0_valid : p23_b0.Valid := by
  norm_num [Point.Valid, p23_b0]

theorem pair23_tube :
    ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000), PairPremiumRegularity.Active (124/45) cost 2 3 (3/2) ∧
      NormalizedPairCertificate.value (124/45) cost (3/2) 2 3 ∈ Icc (351985173549 / 25000000000000) (1407940694199 / 100000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 2 3 (3/2) ∈ Icc (12459838982118682823 / 50000000000000000000) (1245983898213282451 / 5000000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 2 3 (3/2) ∈ Icc (91859259625116264703 / 100000000000000000000) (91859259625136207067 / 100000000000000000000) := by
  apply NormalizedPairCertificate.certify (z0 := (140794069419899 / 10000000000000000)) (a0 := (622991949106640047 / 2500000000000000000)) (b0 := (45929629812558148971 / 50000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds p23_uL_valid 40 (3/2) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p23_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p23_uL])
        (by norm_num [coefficientLower, p23_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p23_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p23_uU_valid 40 (3/2) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p23_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p23_uU])
        (by norm_num [coefficientLower, p23_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [p23_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p23_wL_valid 40 (3/2) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p23_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p23_wL])
        (by norm_num [coefficientLower, p23_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p23_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p23_wU_valid 40 (3/2) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p23_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p23_wU])
        (by norm_num [coefficientLower, p23_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p23_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p23_a0_valid 40 (3/2) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p23_a0])
        (by norm_num [coefficientLower, p23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p23_a0_valid 40 (3/2) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p23_a0])
        (by norm_num [coefficientLower, p23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p23_b0_valid 40 (3/2) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p23_b0])
        (by norm_num [coefficientLower, p23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p23_b0_valid 40 (3/2) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p23_b0])
        (by norm_num [coefficientLower, p23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds p23_uL_valid p23_wU_valid 40 (3/2) 2 3 (351985173549 / 25000000000000)
        (by norm_num [p23_uL, p23_wU]) (by norm_num [p23_wU])
      exact le_trans (by norm_num [p23_uL, p23_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds p23_a0_valid p23_b0_valid 40 (3/2) 2 3 (140794069419899 / 10000000000000000)
        (by norm_num [p23_a0, p23_b0]) (by norm_num [p23_b0])
      exact h.2.trans (by norm_num [p23_a0, p23_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def p13_uL : Point := ⟨(22554925092774177509 / 50000000000000000000), (27878256028069382054711 / 250000000000000000000000), (22302604822455505643769 / 200000000000000000000000)⟩
private theorem p13_uL_valid : p13_uL.Valid := by
  norm_num [Point.Valid, p13_uL]

private def p13_uU : Point := ⟨(45109850185561122627 / 100000000000000000000), (22302604822472899783321 / 200000000000000000000000), (55756512056182249458303 / 500000000000000000000000)⟩
private theorem p13_uU_valid : p13_uU.Valid := by
  norm_num [Point.Valid, p13_uU]

private def p13_wL : Point := ⟨(53577850301455699623 / 50000000000000000000), (1209786605891955117901009 / 1000000000000000000000000), (120978660589195511790101 / 100000000000000000000000)⟩
private theorem p13_wL_valid : p13_wL.Valid := by
  norm_num [Point.Valid, p13_wL]

private def p13_wU : Point := ⟨(107155700602925762641 / 100000000000000000000), (604893302946200982924089 / 500000000000000000000000), (1209786605892401965848179 / 1000000000000000000000000)⟩
private theorem p13_wU_valid : p13_wU.Valid := by
  norm_num [Point.Valid, p13_wU]

private def p13_a0 : Point := ⟨(45109850185561101347 / 100000000000000000000), (111513024112364353961003 / 1000000000000000000000000), (27878256028091088490251 / 250000000000000000000000)⟩
private theorem p13_a0_valid : p13_a0.Valid := by
  norm_num [Point.Valid, p13_a0]

private def p13_b0 : Point := ⟨(53577850301455711593 / 50000000000000000000), (1209786605891955862678957 / 1000000000000000000000000), (604893302945977931339479 / 500000000000000000000000)⟩
private theorem p13_b0_valid : p13_b0.Valid := by
  norm_num [Point.Valid, p13_b0]

theorem pair13_tube :
    ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000), PairPremiumRegularity.Active (124/45) cost 1 3 (3/2) ∧
      NormalizedPairCertificate.value (124/45) cost (3/2) 1 3 ∈ Icc (8235342283143 / 100000000000000) (4117671141573 / 50000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 1 3 (3/2) ∈ Icc (22554925092774177509 / 50000000000000000000) (45109850185561122627 / 100000000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 1 3 (3/2) ∈ Icc (53577850301455699623 / 50000000000000000000) (107155700602925762641 / 100000000000000000000) := by
  apply NormalizedPairCertificate.certify (z0 := (823534228314599 / 10000000000000000)) (a0 := (45109850185561101347 / 100000000000000000000)) (b0 := (53577850301455711593 / 50000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds p13_uL_valid 40 (3/2) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_uL])
        (by norm_num [coefficientLower, p13_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p13_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p13_uU_valid 40 (3/2) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_uU])
        (by norm_num [coefficientLower, p13_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [p13_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p13_wL_valid 40 (3/2) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_wL])
        (by norm_num [coefficientLower, p13_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p13_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p13_wU_valid 40 (3/2) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_wU])
        (by norm_num [coefficientLower, p13_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p13_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p13_a0_valid 40 (3/2) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_a0])
        (by norm_num [coefficientLower, p13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p13_a0_valid 40 (3/2) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_a0])
        (by norm_num [coefficientLower, p13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p13_b0_valid 40 (3/2) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_b0])
        (by norm_num [coefficientLower, p13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p13_b0_valid 40 (3/2) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_b0])
        (by norm_num [coefficientLower, p13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds p13_uL_valid p13_wU_valid 40 (3/2) 1 3 (8235342283143 / 100000000000000)
        (by norm_num [p13_uL, p13_wU]) (by norm_num [p13_wU])
      exact le_trans (by norm_num [p13_uL, p13_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds p13_a0_valid p13_b0_valid 40 (3/2) 1 3 (823534228314599 / 10000000000000000)
        (by norm_num [p13_a0, p13_b0]) (by norm_num [p13_b0])
      exact h.2.trans (by norm_num [p13_a0, p13_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

end ItoPort.Shape124NominalPairs
