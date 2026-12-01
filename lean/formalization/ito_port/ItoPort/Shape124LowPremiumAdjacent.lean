import ItoPort.Shape124NumericKernel
import ItoPort.NormalizedPairCertificate
import ItoPort.NominalLogCost

/-! Exact finite certificates for the nominal adjacent and outer pairs. Every rational
candidate is checked using integer powers and finite real-arithmetic proofs. -/

noncomputable section
namespace ItoPort.Shape124LowPremiumAdjacent
open Switching Set Shape124NumericKernel RationalPairQuadrature
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

private def p12_uL : Point := ⟨(4145694608584016613 / 20000000000000000000), (6542342278747051051259 / 500000000000000000000000), (13084684557494102102519 / 1000000000000000000000000)⟩
private theorem p12_uL_valid : p12_uL.Valid := by
  norm_num [Point.Valid, p12_uL]

private def p12_uU : Point := ⟨(829138921718714443 / 4000000000000000000), (104677476460617666037 / 8000000000000000000000), (6542342278788604127313 / 500000000000000000000000)⟩
private theorem p12_uU_valid : p12_uU.Valid := by
  norm_num [Point.Valid, p12_uU]

private def p12_wL : Point := ⟨(102095804365844751507 / 100000000000000000000), (1058819071819881097114569 / 1000000000000000000000000), (105881907181988109711457 / 100000000000000000000000)⟩
private theorem p12_wL_valid : p12_wL.Valid := by
  norm_num [Point.Valid, p12_wL]

private def p12_wU : Point := ⟨(20419160873174967981 / 20000000000000000000), (1058819071820740945929069 / 1000000000000000000000000), (105881907182074094592907 / 100000000000000000000000)⟩
private theorem p12_wU_valid : p12_wU.Valid := by
  norm_num [Point.Valid, p12_wU]

private def p12_a0 : Point := ⟨(5182118260741945361 / 25000000000000000000), (13084684557577069742661 / 1000000000000000000000000), (6542342278788534871331 / 500000000000000000000000)⟩
private theorem p12_a0_valid : p12_a0.Valid := by
  norm_num [Point.Valid, p12_a0]

private def p12_b0 : Point := ⟨(12761975545730600207 / 12500000000000000000), (1058819071819882530243651 / 1000000000000000000000000), (264704767954970632560913 / 250000000000000000000000)⟩
private theorem p12_b0_valid : p12_b0.Valid := by
  norm_num [Point.Valid, p12_b0]

theorem pair12_tube :
    ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000), PairPremiumRegularity.Active (124/45) cost 1 2 (19/20) ∧
      NormalizedPairCertificate.value (124/45) cost (19/20) 1 2 ∈ Icc (316043086373 / 50000000000000) (632086172749 / 100000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 1 2 (19/20) ∈ Icc (4145694608584016613 / 20000000000000000000) (829138921718714443 / 4000000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 1 2 (19/20) ∈ Icc (102095804365844751507 / 100000000000000000000) (20419160873174967981 / 20000000000000000000) := by
  apply NormalizedPairCertificate.certify (z0 := (63208617274899 / 10000000000000000)) (a0 := (5182118260741945361 / 25000000000000000000)) (b0 := (12761975545730600207 / 12500000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds p12_uL_valid 40 (19/20) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_uL])
        (by norm_num [coefficientLower, p12_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p12_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p12_uU_valid 40 (19/20) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_uU])
        (by norm_num [coefficientLower, p12_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [p12_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p12_wL_valid 40 (19/20) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_wL])
        (by norm_num [coefficientLower, p12_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p12_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p12_wU_valid 40 (19/20) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_wU])
        (by norm_num [coefficientLower, p12_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p12_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p12_a0_valid 40 (19/20) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_a0])
        (by norm_num [coefficientLower, p12_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p12_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p12_a0_valid 40 (19/20) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_a0])
        (by norm_num [coefficientLower, p12_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p12_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds p12_b0_valid 40 (19/20) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_b0])
        (by norm_num [coefficientLower, p12_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [p12_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds p12_b0_valid 40 (19/20) 1 2 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, p12_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [p12_b0])
        (by norm_num [coefficientLower, p12_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [p12_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds p12_uL_valid p12_wU_valid 40 (19/20) 1 2 (316043086373 / 50000000000000)
        (by norm_num [p12_uL, p12_wU]) (by norm_num [p12_wU])
      exact le_trans (by norm_num [p12_uL, p12_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds p12_a0_valid p12_b0_valid 40 (19/20) 1 2 (63208617274899 / 10000000000000000)
        (by norm_num [p12_a0, p12_b0]) (by norm_num [p12_b0])
      exact h.2.trans (by norm_num [p12_a0, p12_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

end ItoPort.Shape124LowPremiumAdjacent
