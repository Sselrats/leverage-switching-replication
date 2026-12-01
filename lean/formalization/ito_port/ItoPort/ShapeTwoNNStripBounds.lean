import ItoPort.ShapeTwoResidualBounds

/-!
# Rigorous strip bounds throughout the shape-two NN cost tube

The input boxes are rational intervals for the actual adjacent values and
states. Finite Taylor/logarithm arithmetic proves the strip inequalities;
no strip inequality, root equation, or numerical area conclusion is assumed.
The outer area is evaluated at `g12 + g23 - 1`, not at the optimal 1--3 gain.
-/

noncomputable section
namespace ItoPort.ShapeTwoNNStripBounds
open Switching Set
open ShapeTwoIntervalKernel ShapeTwoResidualBounds

/-- Cancellation of the two adjacent pieces leaves only intervals from
`gamma` to `b` and from `b` to `beta`. The state `a` disappears exactly. -/
theorem reverse_area_identity {gamma a b beta : ℝ}
    (hg : 0 < gamma) (ha : 0 < a) (hb : 0 < b) (hbeta : 0 < beta) (g12 g23 : ℝ) :
    PairArea.bandArea 2 (3 / 2) 1 3 a b (g12 + g23 - 1) -
        CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta =
      (g12 - 1) * CycleNumerator.duration 2 b beta -
        (g23 - 1) * CycleNumerator.duration 2 gamma b -
        (ThreeLevelDuration.thetaIntegral b - ThreeLevelDuration.thetaIntegral gamma) +
        4 * b - 3 / 2 * beta - 5 / 2 * gamma := by
  rw [ShapeTwoIntervalKernel.bandArea_eq _ _ _ _ ha hb,
    ShapeTwoResidualBounds.coupling_eq hg ha hbeta,
    ← ContactArea.E_sub_eq_duration (by norm_num : (1 : ℝ) < 2) ha hb,
    ← ContactArea.E_sub_eq_duration (by norm_num : (1 : ℝ) < 2) ha hbeta,
    ← ContactArea.E_sub_eq_duration (by norm_num : (1 : ℝ) < 2) hg ha,
    ← ContactArea.E_sub_eq_duration (by norm_num : (1 : ℝ) < 2) hb hbeta,
    ← ContactArea.E_sub_eq_duration (by norm_num : (1 : ℝ) < 2) hg hb]
  norm_num [PairCost.meanReward]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem coupling_numeric :
    (57 / 1000 : ℝ) < couplingBoxLower 24 24
      (134562 / 100000, 13457 / 10000) (56873 / 50000, 22751 / 20000)
      (1629 / 5000, 3261 / 10000) (2581 / 5000, 1033 / 2000)
      (7281 / 5000, 14567 / 10000) ∧
    couplingBoxUpper 24 24
      (134562 / 100000, 13457 / 10000) (56873 / 50000, 22751 / 20000)
      (1629 / 5000, 3261 / 10000) (2581 / 5000, 1033 / 2000)
      (7281 / 5000, 14567 / 10000) < (64 / 1000 : ℝ) := by
  constructor <;>
    norm_num [couplingBoxLower, couplingBoxUpper, durationLower, durationUpper,
      logLower, logUpper, thetaIntegralLower, thetaIntegralUpper,
      ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
      Finset.sum_range_succ, Nat.factorial_succ]

/-- Actual coupling bounds on the entire supplied rational tube. -/
theorem coupling_bounds {g12 g23 gamma a beta : ℝ}
    (h12 : g12 ∈ Icc (134562 / 100000 : ℝ) (13457 / 10000))
    (h23 : g23 ∈ Icc (56873 / 50000 : ℝ) (22751 / 20000))
    (hg : gamma ∈ Icc (1629 / 5000 : ℝ) (3261 / 10000))
    (ha : a ∈ Icc (2581 / 5000 : ℝ) (1033 / 2000))
    (hbeta : beta ∈ Icc (7281 / 5000 : ℝ) (14567 / 10000)) :
    (57 / 1000 : ℝ) <
        CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta ∧
      CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta <
        64 / 1000 := by
  have h := coupling_box_bounds 24 24
    (G12 := (134562 / 100000, 13457 / 10000))
    (G23 := (56873 / 50000, 22751 / 20000))
    (gammaBox := (1629 / 5000, 3261 / 10000))
    (aBox := (2581 / 5000, 1033 / 2000))
    (betaBox := (7281 / 5000, 14567 / 10000))
    h12 h23 hg ha hbeta (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨coupling_numeric.1.trans_le h.1, h.2.trans_lt coupling_numeric.2⟩

private theorem nonneg_mul_bounds {cL c cU xL x xU : ℝ}
    (hcL : 0 ≤ cL) (hc : c ∈ Icc cL cU) (hx0 : 0 ≤ x) (hx : x ∈ Icc xL xU) :
    cL * xL ≤ c * x ∧ c * x ≤ cU * xU := by
  exact ⟨(mul_le_mul_of_nonneg_left hx.1 hcL).trans
      (mul_le_mul_of_nonneg_right hc.1 hx0),
    (mul_le_mul_of_nonneg_right hc.2 hx0).trans
      (mul_le_mul_of_nonneg_left hx.2 (hcL.trans (hc.1.trans hc.2)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem reverse_numeric :
    (4 / 100 : ℝ) <
      (134562 / 100000 - 1) * durationLower 24 24 (10103 / 10000) (7281 / 5000) -
      (22751 / 20000 - 1) * durationUpper 24 24 (1629 / 5000) (10103 / 10000) -
      thetaIntegralUpper 24 (1629 / 5000) (10103 / 10000) +
      4 * (5049 / 5000) - 3 / 2 * (14567 / 10000) - 5 / 2 * (3261 / 10000) ∧
      (13457 / 10000 - 1) * durationUpper 24 24 (5049 / 5000) (14567 / 10000) -
      (56873 / 50000 - 1) * durationLower 24 24 (3261 / 10000) (5049 / 5000) -
      thetaIntegralLower 24 (3261 / 10000) (5049 / 5000) +
      4 * (10103 / 10000) - 3 / 2 * (7281 / 5000) - 5 / 2 * (1629 / 5000) <
        (48 / 1000 : ℝ) := by
  constructor <;>
    norm_num [durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

/-- The reverse area difference has a strict positive lower bound and a
strict upper bound below every cost in the numerical tube. -/
theorem reverse_area_bounds {g12 g23 gamma a b beta : ℝ}
    (h12 : g12 ∈ Icc (134562 / 100000 : ℝ) (13457 / 10000))
    (h23 : g23 ∈ Icc (56873 / 50000 : ℝ) (22751 / 20000))
    (hg : gamma ∈ Icc (1629 / 5000 : ℝ) (3261 / 10000))
    (ha : 0 < a)
    (hb : b ∈ Icc (5049 / 5000 : ℝ) (10103 / 10000))
    (hbeta : beta ∈ Icc (7281 / 5000 : ℝ) (14567 / 10000)) :
    (4 / 100 : ℝ) < PairArea.bandArea 2 (3 / 2) 1 3 a b (g12 + g23 - 1) -
        CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta ∧
      PairArea.bandArea 2 (3 / 2) 1 3 a b (g12 + g23 - 1) -
        CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta <
        48 / 1000 := by
  have hg0 : 0 < gamma := lt_of_lt_of_le (by norm_num) hg.1
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  have hbeta0 : 0 < beta := lt_of_lt_of_le (by norm_num) hbeta.1
  have hgb : gamma ≤ b := by linarith [hg.2, hb.1]
  have hbbeta : b ≤ beta := by linarith [hb.2, hbeta.1]
  have hJ1 := duration_box_bounds 24 24
    (aL := 5049 / 5000) (aU := 10103 / 10000)
    (bL := 7281 / 5000) (bU := 14567 / 10000)
    (by norm_num) hb hbeta (by norm_num) (by norm_num)
  have hJ2 := duration_box_bounds 24 24
    (aL := 1629 / 5000) (aU := 3261 / 10000)
    (bL := 5049 / 5000) (bU := 10103 / 10000)
    (by norm_num) hg hb (by norm_num) (by norm_num)
  have hA := thetaIntegral_box_bounds 24
    (aL := 1629 / 5000) (aU := 3261 / 10000)
    (bL := 5049 / 5000) (bU := 10103 / 10000)
    (by norm_num) hg hb (by norm_num) (by norm_num)
  have hp1 := nonneg_mul_bounds
    (by norm_num : (0 : ℝ) ≤ 134562 / 100000 - 1)
    (show g12 - 1 ∈ Icc (134562 / 100000 - 1) (13457 / 10000 - 1) from
      ⟨sub_le_sub_right h12.1 1, sub_le_sub_right h12.2 1⟩)
    (duration_nonneg (by norm_num) hb0 hbbeta) hJ1
  have hp2 := nonneg_mul_bounds
    (by norm_num : (0 : ℝ) ≤ 56873 / 50000 - 1)
    (show g23 - 1 ∈ Icc (56873 / 50000 - 1) (22751 / 20000 - 1) from
      ⟨sub_le_sub_right h23.1 1, sub_le_sub_right h23.2 1⟩)
    (duration_nonneg (by norm_num) hg0 hgb) hJ2
  rw [reverse_area_identity hg0 ha hb0 hbeta0]
  constructor
  · linarith [reverse_numeric.1, hp1.1, hp2.2, hA.2, hb.1, hbeta.2, hg.2]
  · linarith [reverse_numeric.2, hp1.2, hp2.1, hA.1, hb.2, hbeta.1, hg.1]

/-- Literal strip inequalities for every real tuple in the stated boxes. -/
theorem strip_bounds {g12 g23 gamma a b beta cost : ℝ}
    (h12 : g12 ∈ Icc (134562 / 100000 : ℝ) (13457 / 10000))
    (h23 : g23 ∈ Icc (56873 / 50000 : ℝ) (22751 / 20000))
    (hg : gamma ∈ Icc (1629 / 5000 : ℝ) (3261 / 10000))
    (ha : a ∈ Icc (2581 / 5000 : ℝ) (1033 / 2000))
    (hb : b ∈ Icc (5049 / 5000 : ℝ) (10103 / 10000))
    (hbeta : beta ∈ Icc (7281 / 5000 : ℝ) (14567 / 10000))
    (hc : cost ∈ Icc (607 / 10000 : ℝ) (38 / 625)) :
    0 ≤ CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta ∧
      0 ≤ PairArea.bandArea 2 (3 / 2) 1 3 a b (g12 + g23 - 1) -
        CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta ∧
      PairArea.bandArea 2 (3 / 2) 1 3 a b (g12 + g23 - 1) -
        CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta < cost := by
  have hQ := coupling_bounds h12 h23 hg ha hbeta
  have hR := reverse_area_bounds h12 h23 hg
    (lt_of_lt_of_le (by norm_num) ha.1) hb hbeta
  exact ⟨le_of_lt (lt_trans (by norm_num) hQ.1),
    le_of_lt (lt_trans (by norm_num) hR.1), hR.2.trans_le (by linarith [hc.1])⟩

end ItoPort.ShapeTwoNNStripBounds
