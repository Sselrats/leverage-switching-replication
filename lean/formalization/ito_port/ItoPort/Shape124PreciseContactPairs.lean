import ItoPort.Shape124NumericKernel
import ItoPort.NormalizedPremiumPairCertificate

/-! Exact finite pair certificates across the entire premium-contact bracket
and at its two endpoints. Candidate states are not assumed to be roots. -/

noncomputable section
namespace ItoPort.Shape124PreciseContactPairs
open Switching Set Shape124NumericKernel RationalPairQuadrature
open scoped Nat
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def left13_uL : Point := ⟨(125192268101650783 / 312500000000000000), (80406936667023156107643 / 1000000000000000000000000), (20101734166755789026911 / 250000000000000000000000)⟩
private theorem left13_uL_valid : left13_uL.Valid := by
  norm_num [Point.Valid, left13_uL]

private def left13_uU : Point := ⟨(1001538144813214283 / 2500000000000000000), (80406936667024930114961 / 1000000000000000000000000), (40203468333512465057481 / 500000000000000000000000)⟩
private theorem left13_uU_valid : left13_uU.Valid := by
  norm_num [Point.Valid, left13_uU]

private def left13_wL : Point := ⟨(5024717279471788203 / 5000000000000000000), (1013681150123069777898143 / 1000000000000000000000000), (31677535941345930559317 / 31250000000000000000000)⟩
private theorem left13_wL_valid : left13_wL.Valid := by
  norm_num [Point.Valid, left13_wL]

private def left13_wU : Point := ⟨(10049434558943609133 / 10000000000000000000), (1013681150123078874414653 / 1000000000000000000000000), (506840575061539437207327 / 500000000000000000000000)⟩
private theorem left13_wU_valid : left13_wU.Valid := by
  norm_num [Point.Valid, left13_wU]

private def left13_a0 : Point := ⟨(1001538144813213137 / 2500000000000000000), (80406936667024676590533 / 1000000000000000000000000), (40203468333512338295267 / 500000000000000000000000)⟩
private theorem left13_a0_valid : left13_a0.Valid := by
  norm_num [Point.Valid, left13_a0]

private def left13_b0 : Point := ⟨(10049434558943581083 / 10000000000000000000), (101368115012307107787699 / 100000000000000000000000), (1013681150123071077876991 / 1000000000000000000000000)⟩
private theorem left13_b0_valid : left13_b0.Valid := by
  norm_num [Point.Valid, left13_b0]

theorem left13 :
    ∀ eta ∈ Icc (174539755843 / 125000000000) (174539755843 / 125000000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 1 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 1 3 ∈ Icc (311468553938629 / 5000000000000000) (124587421575453 / 2000000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 1 3 eta ∈ Icc (125192268101650783 / 312500000000000000) (1001538144813214283 / 2500000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 1 3 eta ∈ Icc (5024717279471788203 / 5000000000000000000) (10049434558943609133 / 10000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (622937107877263 / 10000000000000000)) (a0 := (1001538144813213137 / 2500000000000000000)) (b0 := (10049434558943581083 / 10000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds left13_uL_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_uL])
        (by norm_num [coefficientLower, left13_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left13_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left13_uU_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_uU])
        (by norm_num [coefficientLower, left13_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [left13_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left13_wL_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_wL])
        (by norm_num [coefficientLower, left13_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left13_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left13_wU_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_wU])
        (by norm_num [coefficientLower, left13_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left13_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left13_a0_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_a0])
        (by norm_num [coefficientLower, left13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left13_a0_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_a0])
        (by norm_num [coefficientLower, left13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left13_b0_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_b0])
        (by norm_num [coefficientLower, left13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left13_b0_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left13_b0])
        (by norm_num [coefficientLower, left13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds left13_uL_valid left13_wU_valid 40 (174539755843 / 125000000000) 1 3 (311468553938629 / 5000000000000000)
        (by norm_num [left13_uL, left13_wU]) (by norm_num [left13_wU])
      exact le_trans (by norm_num [left13_uL, left13_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds left13_a0_valid left13_b0_valid 40 (174539755843 / 125000000000) 1 3 (622937107877263 / 10000000000000000)
        (by norm_num [left13_a0, left13_b0]) (by norm_num [left13_b0])
      exact h.2.trans (by norm_num [left13_a0, left13_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def left23_uL : Point := ⟨(2071611837749427557 / 10000000000000000000), (6531602907078796755683 / 500000000000000000000000), (13063205814157593511367 / 1000000000000000000000000)⟩
private theorem left23_uL_valid : left23_uL.Valid := by
  norm_num [Point.Valid, left23_uL]

private def left23_uU : Point := ⟨(517902959437377181 / 2500000000000000000), (1306320581415900387159 / 100000000000000000000000), (13063205814159003871591 / 1000000000000000000000000)⟩
private theorem left23_uU_valid : left23_uU.Valid := by
  norm_num [Point.Valid, left23_uU]

private def left23_wL : Point := ⟨(1072296531033325761 / 1250000000000000000), (655380430282891659407687 / 1000000000000000000000000), (81922553785361457425961 / 125000000000000000000000)⟩
private theorem left23_wL_valid : left23_wL.Valid := by
  norm_num [Point.Valid, left23_wL]

private def left23_wU : Point := ⟨(8578372248266653333 / 10000000000000000000), (655380430282901605525653 / 1000000000000000000000000), (327690215141450802762827 / 500000000000000000000000)⟩
private theorem left23_wU_valid : left23_wU.Valid := by
  norm_num [Point.Valid, left23_wU]

private def left23_a0 : Point := ⟨(2071611837749497127 / 10000000000000000000), (13063205814158802361771 / 1000000000000000000000000), (3265801453539700590443 / 250000000000000000000000)⟩
private theorem left23_a0_valid : left23_a0.Valid := by
  norm_num [Point.Valid, left23_a0]

private def left23_b0 : Point := ⟨(8578372248266612839 / 10000000000000000000), (655380430282893080642577 / 1000000000000000000000000), (327690215141446540321289 / 500000000000000000000000)⟩
private theorem left23_b0_valid : left23_b0.Valid := by
  norm_num [Point.Valid, left23_b0]

theorem left23 :
    ∀ eta ∈ Icc (174539755843 / 125000000000) (174539755843 / 125000000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 2 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 2 3 ∈ Icc (17807364966863 / 2000000000000000) (44518412417161 / 5000000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 2 3 eta ∈ Icc (2071611837749427557 / 10000000000000000000) (517902959437377181 / 2500000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 2 3 eta ∈ Icc (1072296531033325761 / 1250000000000000000) (8578372248266653333 / 10000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (1112960310429 / 125000000000000)) (a0 := (2071611837749497127 / 10000000000000000000)) (b0 := (8578372248266612839 / 10000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds left23_uL_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_uL])
        (by norm_num [coefficientLower, left23_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left23_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left23_uU_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_uU])
        (by norm_num [coefficientLower, left23_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [left23_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left23_wL_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_wL])
        (by norm_num [coefficientLower, left23_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left23_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left23_wU_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_wU])
        (by norm_num [coefficientLower, left23_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left23_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left23_a0_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_a0])
        (by norm_num [coefficientLower, left23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left23_a0_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_a0])
        (by norm_num [coefficientLower, left23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds left23_b0_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_b0])
        (by norm_num [coefficientLower, left23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [left23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds left23_b0_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, left23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [left23_b0])
        (by norm_num [coefficientLower, left23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [left23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds left23_uL_valid left23_wU_valid 40 (174539755843 / 125000000000) 2 3 (17807364966863 / 2000000000000000)
        (by norm_num [left23_uL, left23_wU]) (by norm_num [left23_wU])
      exact le_trans (by norm_num [left23_uL, left23_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds left23_a0_valid left23_b0_valid 40 (174539755843 / 125000000000) 2 3 (1112960310429 / 125000000000000)
        (by norm_num [left23_a0, left23_b0]) (by norm_num [left23_b0])
      exact h.2.trans (by norm_num [left23_a0, left23_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def right13_uL : Point := ⟨(4006152579350200041 / 10000000000000000000), (20101734168102153411363 / 250000000000000000000000), (80406936672408613645453 / 1000000000000000000000000)⟩
private theorem right13_uL_valid : right13_uL.Valid := by
  norm_num [Point.Valid, right13_uL]

private def right13_uU : Point := ⟨(1001538144837558029 / 2500000000000000000), (10050867084051298449683 / 125000000000000000000000), (16081387334482077519493 / 200000000000000000000000)⟩
private theorem right13_uU_valid : right13_uU.Valid := by
  norm_num [Point.Valid, right13_uU]

private def right13_wL : Point := ⟨(2512358639768223873 / 2500000000000000000), (506840575079507101507877 / 500000000000000000000000), (202736230031802840603151 / 200000000000000000000000)⟩
private theorem right13_wL_valid : right13_wL.Valid := by
  norm_num [Point.Valid, right13_wL]

private def right13_wU : Point := ⟨(10049434559072928219 / 10000000000000000000), (126710143769877912441533 / 125000000000000000000000), (202736230031804659906453 / 200000000000000000000000)⟩
private theorem right13_wU_valid : right13_wU.Valid := by
  norm_num [Point.Valid, right13_wU]

private def right13_a0 : Point := ⟨(4006152579350227533 / 10000000000000000000), (80406936672410134128343 / 1000000000000000000000000), (10050867084051266766043 / 125000000000000000000000)⟩
private theorem right13_a0_valid : right13_a0.Valid := by
  norm_num [Point.Valid, right13_a0]

private def right13_b0 : Point := ⟨(10049434559072900169 / 10000000000000000000), (1013681150159015502994601 / 1000000000000000000000000), (506840575079507751497301 / 500000000000000000000000)⟩
private theorem right13_b0_valid : right13_b0.Valid := by
  norm_num [Point.Valid, right13_b0]

theorem right13 :
    ∀ eta ∈ Icc (349079511691 / 250000000000) (349079511691 / 250000000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 1 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 1 3 ∈ Icc (622937107913203 / 10000000000000000) (62293710791321 / 1000000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 1 3 eta ∈ Icc (4006152579350200041 / 10000000000000000000) (1001538144837558029 / 2500000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 1 3 eta ∈ Icc (2512358639768223873 / 2500000000000000000) (10049434559072928219 / 10000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (77867138489151 / 1250000000000000)) (a0 := (4006152579350227533 / 10000000000000000000)) (b0 := (10049434559072900169 / 10000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds right13_uL_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_uL])
        (by norm_num [coefficientLower, right13_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right13_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right13_uU_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_uU])
        (by norm_num [coefficientLower, right13_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [right13_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right13_wL_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_wL])
        (by norm_num [coefficientLower, right13_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right13_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right13_wU_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_wU])
        (by norm_num [coefficientLower, right13_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right13_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right13_a0_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_a0])
        (by norm_num [coefficientLower, right13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right13_a0_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_a0])
        (by norm_num [coefficientLower, right13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right13_b0_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_b0])
        (by norm_num [coefficientLower, right13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right13_b0_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right13_b0])
        (by norm_num [coefficientLower, right13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds right13_uL_valid right13_wU_valid 40 (349079511691 / 250000000000) 1 3 (622937107913203 / 10000000000000000)
        (by norm_num [right13_uL, right13_wU]) (by norm_num [right13_wU])
      exact le_trans (by norm_num [right13_uL, right13_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds right13_a0_valid right13_b0_valid 40 (349079511691 / 250000000000) 1 3 (77867138489151 / 1250000000000000)
        (by norm_num [right13_a0, right13_b0]) (by norm_num [right13_b0])
      exact h.2.trans (by norm_num [right13_a0, right13_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def right23_uL : Point := ⟨(1035805918915414439 / 5000000000000000000), (13063205815572025303751 / 1000000000000000000000000), (1632900726946503162969 / 125000000000000000000000)⟩
private theorem right23_uL_valid : right23_uL.Valid := by
  norm_num [Point.Valid, right23_uL]

private def right23_uU : Point := ⟨(414322367566182009 / 2000000000000000000), (522528232622937426559 / 40000000000000000000000), (1632900726946679457997 / 125000000000000000000000)⟩
private theorem right23_uU_valid : right23_uU.Valid := by
  norm_num [Point.Valid, right23_uU]

private def right23_wL : Point := ⟨(10722965310481419 / 12500000000000000), (163845107576961165091963 / 250000000000000000000000), (655380430307844660367853 / 1000000000000000000000000)⟩
private theorem right23_wL_valid : right23_wL.Valid := by
  norm_num [Point.Valid, right23_wL]

private def right23_wU : Point := ⟨(1715674449677036489 / 2000000000000000000), (327690215153927303242909 / 500000000000000000000000), (655380430307854606485819 / 1000000000000000000000000)⟩
private theorem right23_wU_valid : right23_wU.Valid := by
  norm_num [Point.Valid, right23_wU]

private def right23_a0 : Point := ⟨(129475739864431153 / 625000000000000000), (2612641163114646830831 / 200000000000000000000000), (3265801453893308538539 / 250000000000000000000000)⟩
private theorem right23_a0_valid : right23_a0.Valid := by
  norm_num [Point.Valid, right23_a0]

private def right23_b0 : Point := ⟨(8578372248385141951 / 10000000000000000000), (327690215153923040801371 / 500000000000000000000000), (655380430307846081602743 / 1000000000000000000000000)⟩
private theorem right23_b0_valid : right23_b0.Valid := by
  norm_num [Point.Valid, right23_b0]

theorem right23 :
    ∀ eta ∈ Icc (349079511691 / 250000000000) (349079511691 / 250000000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 2 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 2 3 ∈ Icc (44518412421533 / 5000000000000000) (89036824843073 / 10000000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 2 3 eta ∈ Icc (1035805918915414439 / 5000000000000000000) (414322367566182009 / 2000000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 2 3 eta ∈ Icc (10722965310481419 / 12500000000000000) (1715674449677036489 / 2000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (89036824843071 / 10000000000000000)) (a0 := (129475739864431153 / 625000000000000000)) (b0 := (8578372248385141951 / 10000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds right23_uL_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_uL])
        (by norm_num [coefficientLower, right23_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right23_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right23_uU_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_uU])
        (by norm_num [coefficientLower, right23_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [right23_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right23_wL_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_wL])
        (by norm_num [coefficientLower, right23_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right23_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right23_wU_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_wU])
        (by norm_num [coefficientLower, right23_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right23_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right23_a0_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_a0])
        (by norm_num [coefficientLower, right23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right23_a0_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_a0])
        (by norm_num [coefficientLower, right23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds right23_b0_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_b0])
        (by norm_num [coefficientLower, right23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [right23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds right23_b0_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, right23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [right23_b0])
        (by norm_num [coefficientLower, right23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [right23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds right23_uL_valid right23_wU_valid 40 (349079511691 / 250000000000) 2 3 (44518412421533 / 5000000000000000)
        (by norm_num [right23_uL, right23_wU]) (by norm_num [right23_wU])
      exact le_trans (by norm_num [right23_uL, right23_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds right23_a0_valid right23_b0_valid 40 (349079511691 / 250000000000) 2 3 (89036824843071 / 10000000000000000)
        (by norm_num [right23_a0, right23_b0]) (by norm_num [right23_b0])
      exact h.2.trans (by norm_num [right23_a0, right23_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def whole13_uL : Point := ⟨(4006152579185506047 / 10000000000000000000), (80406936663299985681031 / 1000000000000000000000000), (10050867082912498210129 / 125000000000000000000000)⟩
private theorem whole13_uL_valid : whole13_uL.Valid := by
  norm_num [Point.Valid, whole13_uL]

private def whole13_uU : Point := ⟨(4006152580014994683 / 10000000000000000000), (40203468354587998057451 / 500000000000000000000000), (80406936709175996114903 / 1000000000000000000000000)⟩
private theorem whole13_uU_valid : whole13_uU.Valid := by
  norm_num [Point.Valid, whole13_uU]

private def whole13_wL : Point := ⟨(10049434558165951111 / 10000000000000000000), (253420287476731928434249 / 250000000000000000000000), (1013681149906927713736997 / 1000000000000000000000000)⟩
private theorem whole13_wL_valid : whole13_wL.Valid := by
  norm_num [Point.Valid, whole13_wL]

private def whole13_wU : Point := ⟨(2009886911848193807 / 2000000000000000000), (1013681150205730484947811 / 1000000000000000000000000), (253420287551432621236953 / 250000000000000000000000)⟩
private theorem whole13_wU_valid : whole13_wU.Valid := by
  norm_num [Point.Valid, whole13_wU]

private def whole13_a0 : Point := ⟨(4006152579648949311 / 10000000000000000000), (40203468344465676558373 / 500000000000000000000000), (80406936688931353116747 / 1000000000000000000000000)⟩
private theorem whole13_a0_valid : whole13_a0.Valid := by
  norm_num [Point.Valid, whole13_a0]

private def whole13_b0 : Point := ⟨(10049434558768107929 / 10000000000000000000), (202736230014859612694991 / 200000000000000000000000), (253420287518574515868739 / 250000000000000000000000)⟩
private theorem whole13_b0_valid : whole13_b0.Valid := by
  norm_num [Point.Valid, whole13_b0]

theorem whole13 :
    ∀ eta ∈ Icc (174539755843 / 125000000000) (349079511691 / 250000000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 1 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 1 3 ∈ Icc (311468553938629 / 5000000000000000) (155734277010901 / 2500000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 1 3 eta ∈ Icc (4006152579185506047 / 10000000000000000000) (4006152580014994683 / 10000000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 1 3 eta ∈ Icc (10049434558165951111 / 10000000000000000000) (2009886911848193807 / 2000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (77867138489151 / 1250000000000000)) (a0 := (4006152579648949311 / 10000000000000000000)) (b0 := (10049434558768107929 / 10000000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds whole13_uL_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_uL])
        (by norm_num [coefficientLower, whole13_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole13_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole13_uU_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_uU])
        (by norm_num [coefficientLower, whole13_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [whole13_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole13_wL_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_wL])
        (by norm_num [coefficientLower, whole13_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole13_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole13_wU_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_wU])
        (by norm_num [coefficientLower, whole13_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole13_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole13_a0_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_a0])
        (by norm_num [coefficientLower, whole13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole13_a0_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_a0])
        (by norm_num [coefficientLower, whole13_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole13_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole13_b0_valid 40 (174539755843 / 125000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_b0])
        (by norm_num [coefficientLower, whole13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole13_b0_valid 40 (349079511691 / 250000000000) 1 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole13_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole13_b0])
        (by norm_num [coefficientLower, whole13_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole13_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds whole13_uL_valid whole13_wU_valid 40 (174539755843 / 125000000000) 1 3 (311468553938629 / 5000000000000000)
        (by norm_num [whole13_uL, whole13_wU]) (by norm_num [whole13_wU])
      exact le_trans (by norm_num [whole13_uL, whole13_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds whole13_a0_valid whole13_b0_valid 40 (349079511691 / 250000000000) 1 3 (77867138489151 / 1250000000000000)
        (by norm_num [whole13_a0, whole13_b0]) (by norm_num [whole13_b0])
      exact h.2.trans (by norm_num [whole13_a0, whole13_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

private def whole23_uL : Point := ⟨(1035805918864681291 / 5000000000000000000), (6531602906904471952329 / 500000000000000000000000), (13063205813808943904659 / 1000000000000000000000000)⟩
private theorem whole23_uL_valid : whole23_uL.Valid := by
  norm_num [Point.Valid, whole23_uL]

private def whole23_uU : Point := ⟨(1035805919238217277 / 5000000000000000000), (408225182087190277343 / 31250000000000000000000), (13063205826790088874977 / 1000000000000000000000000)⟩
private theorem whole23_uU_valid : whole23_uU.Valid := by
  norm_num [Point.Valid, whole23_uU]

private def whole23_wL : Point := ⟨(4289186123921744701 / 5000000000000000000), (131076086038763246805333 / 200000000000000000000000), (327690215096908117013333 / 500000000000000000000000)⟩
private theorem whole23_wL_valid : whole23_wL.Valid := by
  norm_num [Point.Valid, whole23_wL]

private def whole23_wU : Point := ⟨(857837224844424223 / 1000000000000000000), (65538043032028799813933 / 100000000000000000000000), (655380430320287998139331 / 1000000000000000000000000)⟩
private theorem whole23_wU_valid : whole23_wU.Valid := by
  norm_num [Point.Valid, whole23_wU]

private def whole23_a0 : Point := ⟨(414322367628725643 / 2000000000000000000), (6531602910503617977737 / 500000000000000000000000), (522528232840289438219 / 40000000000000000000000)⟩
private theorem whole23_a0_valid : whole23_a0.Valid := by
  norm_num [Point.Valid, whole23_a0]

private def whole23_b0 : Point := ⟨(17156744496406227 / 20000000000000000), (655380430269525064631393 / 1000000000000000000000000), (327690215134762532315697 / 500000000000000000000000)⟩
private theorem whole23_b0_valid : whole23_b0.Valid := by
  norm_num [Point.Valid, whole23_b0]

theorem whole23 :
    ∀ eta ∈ Icc (174539755843 / 125000000000) (349079511691 / 250000000000), ∀ cost ∈ Icc (34906425215921 / 250000000000000) (27925140172737 / 200000000000000),
      PairPremiumRegularity.Active (124/45) cost 2 3 eta ∧
      NormalizedPairCertificate.value (124/45) cost eta 2 3 ∈ Icc (17807364966863 / 2000000000000000) (11129603112127 / 1250000000000000) ∧
      PairPremiumRegularity.lower (124/45) cost 2 3 eta ∈ Icc (1035805918864681291 / 5000000000000000000) (1035805919238217277 / 5000000000000000000) ∧
      PairPremiumRegularity.upper (124/45) cost 2 3 eta ∈ Icc (4289186123921744701 / 5000000000000000000) (857837224844424223 / 1000000000000000000) := by
  apply NormalizedPremiumPairCertificate.certify (z0 := (89036824843071 / 10000000000000000)) (a0 := (414322367628725643 / 2000000000000000000)) (b0 := (17156744496406227 / 20000000000000000)) (by norm_num)
  · norm_num
  · norm_num [PairArea.peak]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Point.curve_bounds whole23_uL_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_uL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_uL])
        (by norm_num [coefficientLower, whole23_uL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole23_uL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole23_uU_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_uU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_uU])
        (by norm_num [coefficientLower, whole23_uU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact lt_of_lt_of_le (by norm_num [whole23_uU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole23_wL_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_wL, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_wL])
        (by norm_num [coefficientLower, whole23_wL, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole23_wL, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole23_wU_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_wU, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_wU])
        (by norm_num [coefficientLower, whole23_wU, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole23_wU, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole23_a0_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_a0])
        (by norm_num [coefficientLower, whole23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole23_a0_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_a0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_a0])
        (by norm_num [coefficientLower, whole23_a0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole23_a0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
    · have h := Point.curve_bounds whole23_b0_valid 40 (174539755843 / 125000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_b0])
        (by norm_num [coefficientLower, whole23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact le_trans (by norm_num [whole23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.curve_bounds whole23_b0_valid 40 (349079511691 / 250000000000) 2 3 (by norm_num)
        (by norm_num [RationalPowerBounds.expLower, whole23_b0, Finset.sum_range_succ, Nat.factorial_succ])
        (by norm_num [whole23_b0])
        (by norm_num [coefficientLower, whole23_b0, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
      exact h.2.trans (by norm_num [whole23_b0, curveLower, curveUpper, fluxLower, fluxUpper, coefficientLower, coefficientUpper, RationalPowerBounds.expLower, RationalPowerBounds.expUpper, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])
  · constructor
    · have h := Point.bandArea_bounds whole23_uL_valid whole23_wU_valid 40 (174539755843 / 125000000000) 2 3 (17807364966863 / 2000000000000000)
        (by norm_num [whole23_uL, whole23_wU]) (by norm_num [whole23_wU])
      exact le_trans (by norm_num [whole23_uL, whole23_wU, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ]) h.1
    · have h := Point.bandArea_bounds whole23_a0_valid whole23_b0_valid 40 (349079511691 / 250000000000) 2 3 (89036824843071 / 10000000000000000)
        (by norm_num [whole23_a0, whole23_b0]) (by norm_num [whole23_b0])
      exact h.2.trans (by norm_num [whole23_a0, whole23_b0, areaLower, areaUpper, durationLower, durationUpper, primitiveLower, primitiveUpper, tailPrimitiveLower, tailPrimitiveUpper, thetaIntegralLower, thetaIntegralUpper, RationalScaleBounds.rationalPrimitive, RationalThetaBounds.poly, RationalThetaBounds.term, RationalThetaBounds.primitive, RationalThetaBounds.primitiveTerm, ascPochhammer_succ_eval, Finset.sum_range_succ, Nat.factorial_succ])

end ItoPort.Shape124PreciseContactPairs
