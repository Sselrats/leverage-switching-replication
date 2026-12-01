import ItoPort.Shape124NumericKernel
import ItoPort.NormalizedPairCertificate
import ItoPort.NominalLogCost

/-! Exact finite certificates for the nominal adjacent and outer pairs. Every rational
candidate is checked using integer powers and finite real-arithmetic proofs. -/

noncomputable section
namespace ItoPort.Shape124LowPremiumPair
open Switching Set Shape124NumericKernel RationalPairQuadrature
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

private def p13_uL : Point := ⟨(4570276173440335433 / 25000000000000000000), (1156955686557499989903 / 125000000000000000000000), (370225819698399996769 / 40000000000000000000000)⟩
private theorem p13_uL_valid : p13_uL.Valid := by
  norm_num [Point.Valid, p13_uL]

private def p13_uU : Point := ⟨(2285138086723973711 / 12500000000000000000), (9255645492502478655769 / 1000000000000000000000000), (925564549250247865577 / 100000000000000000000000)⟩
private theorem p13_uU_valid : p13_uU.Valid := by
  norm_num [Point.Valid, p13_uU]

private def p13_wL : Point := ⟨(8816751631808460831 / 12500000000000000000), (382167633538029753922143 / 1000000000000000000000000), (11942738548063429810067 / 31250000000000000000000)⟩
private theorem p13_wL_valid : p13_wL.Valid := by
  norm_num [Point.Valid, p13_wL]

private def p13_wU : Point := ⟨(70534013054482917481 / 100000000000000000000), (382167633538257152705571 / 1000000000000000000000000), (95541908384564288176393 / 250000000000000000000000)⟩
private theorem p13_wU_valid : p13_wU.Valid := by
  norm_num [Point.Valid, p13_wU]

private def p13_a0 : Point := ⟨(914055234689586947 / 5000000000000000000), (9255645492502407855913 / 1000000000000000000000000), (4627822746251203927957 / 500000000000000000000000)⟩
private theorem p13_a0_valid : p13_a0.Valid := by
  norm_num [Point.Valid, p13_a0]

private def p13_b0 : Point := ⟨(35267006527233856017 / 50000000000000000000), (382167633538030132939201 / 1000000000000000000000000), (191083816769015066469601 / 500000000000000000000000)⟩
private theorem p13_b0_valid : p13_b0.Valid := by
  norm_num [Point.Valid, p13_b0]

theorem pair13_tube :
    ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000), PairPremiumRegularity.Active (124/45) cost 1 3 (19/20) ∧
      NormalizedPairCertificate.value (124/45) cost (19/20) 1 3 ∈ Icc (88683585529 / 10000000000000) (886835855293 / 100000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 1 3 (19/20) ∈ Icc (4570276173440335433 / 25000000000000000000) (2285138086723973711 / 12500000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 1 3 (19/20) ∈ Icc (8816751631808460831 / 12500000000000000000) (70534013054482917481 / 100000000000000000000) := by
  apply NormalizedPairCertificate.certify (z0 := (88683585529299 / 10000000000000000)) (a0 := (914055234689586947 / 5000000000000000000)) (b0 := (35267006527233856017 / 50000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds p13_uL_valid 40 (19/20) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_uL])
        (by norm_num [coefficientLower, p13_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p13_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p13_uU_valid 40 (19/20) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_uU])
        (by norm_num [coefficientLower, p13_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [p13_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p13_wL_valid 40 (19/20) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_wL])
        (by norm_num [coefficientLower, p13_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p13_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p13_wU_valid 40 (19/20) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_wU])
        (by norm_num [coefficientLower, p13_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p13_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p13_a0_valid 40 (19/20) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_a0])
        (by norm_num [coefficientLower, p13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p13_a0_valid 40 (19/20) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_a0])
        (by norm_num [coefficientLower, p13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p13_b0_valid 40 (19/20) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_b0])
        (by norm_num [coefficientLower, p13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p13_b0_valid 40 (19/20) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p13_b0])
        (by norm_num [coefficientLower, p13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds p13_uL_valid p13_wU_valid 40 (19/20) 1 3 (88683585529 / 10000000000000)
        (by norm_num [p13_uL, p13_wU]) (by norm_num [p13_wU])
      exact le_trans (by norm_num [p13_uL, p13_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds p13_a0_valid p13_b0_valid 40 (19/20) 1 3 (88683585529299 / 10000000000000000)
        (by norm_num [p13_a0, p13_b0]) (by norm_num [p13_b0])
      exact h.2.trans (by norm_num [p13_a0, p13_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

end ItoPort.Shape124LowPremiumPair
