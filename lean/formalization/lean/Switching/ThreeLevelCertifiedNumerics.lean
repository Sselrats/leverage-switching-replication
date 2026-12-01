import Switching.ThreeLevelIntegralBounds

/-!
# Certified decimal enclosures for the actual three-level example

All displayed decimal endpoints are exact rational numbers. Finite Taylor
polynomials and their proved remainder bounds certify both the crossing
brackets and the actual Gamma pair-cost integrals. The arithmetic below is
checked by `norm_num`; no external floating-point enclosure is a premise.

The menu is `{1, 3/2, 3}`, with `F=2` and `eta=61/50`. The threshold here is
the verified finite-path threshold; stochastic-control identification is
not asserted by this module.
-/

noncomputable section

namespace Switching.ThreeLevelCertifiedNumerics

open ThreeLevelIntegralBounds

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- Thirty-six Taylor terms certify the near-degenerate lowest pair. -/
theorem c01_bounds_precise :
    (843239196340976 / 1000000000000000 : ℝ) ≤ c01 ∧
      c01 ≤ 843239196340977 / 1000000000000000 := by
  have h := gammaCost_bounds_from_polynomial (N := 36) (eta := 61 / 50)
    (i := 1) (j := 3 / 2)
    (a := 34552906637639 / 10000000000000) (b := 34552906637640 / 10000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ] at h
  unfold c01
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- Twenty-two Taylor terms certify the outer pair. -/
theorem c02_bounds_precise :
    (863167420678216 / 1000000000000000 : ℝ) ≤ c02 ∧
      c02 ≤ 863167420678217 / 1000000000000000 := by
  have h := gammaCost_bounds_from_polynomial (N := 22) (eta := 61 / 50)
    (i := 1) (j := 3)
    (a := 11668365742739 / 10000000000000) (b := 11668365742740 / 10000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ] at h
  unfold c02
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- Twenty Taylor terms certify the upper adjacent pair. -/
theorem c12_bounds_precise :
    (537001768432928 / 1000000000000000 : ℝ) ≤ c12 ∧
      c12 ≤ 537001768432929 / 1000000000000000 := by
  have h := gammaCost_bounds_from_polynomial (N := 20) (eta := 61 / 50)
    (i := 3 / 2) (j := 3)
    (a := 9949538106660 / 10000000000000) (b := 9949538106661 / 10000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ] at h
  unfold c12
  constructor <;> linarith [h.1, h.2]

/-- The manuscript's three decimal boxes now hold for the actual integrals. -/
theorem actual_cost_enclosures : ThreeLevelExample.CostEnclosures c01 c02 c12 := by
  constructor
  · linarith [c01_bounds_precise.1]
  · linarith [c01_bounds_precise.2]
  · linarith [c02_bounds_precise.1]
  · linarith [c02_bounds_precise.2]
  · linarith [c12_bounds_precise.1]
  · linarith [c12_bounds_precise.2]

/-- The actual finite-menu path threshold is enclosed to fifteen decimal places. -/
theorem gammaThreshold_bounds_precise :
    (920160643182602 / 1000000000000000 : ℝ) ≤
        FiniteMenuThreshold.gammaThreshold 2 (61 / 50) level 2 ∧
      FiniteMenuThreshold.gammaThreshold 2 (61 / 50) level 2 ≤
        920160643182605 / 1000000000000000 := by
  rw [gammaThreshold_eq_full_path]
  constructor
  · linarith [c01_bounds_precise.1, c12_bounds_precise.1]
  · linarith [c01_bounds_precise.2, c12_bounds_precise.2]

/-- This proves the sharper ten-decimal threshold box printed in the manuscript. -/
theorem gammaThreshold_enclosure :
    (9201606431 / 10000000000 : ℝ) ≤
        FiniteMenuThreshold.gammaThreshold 2 (61 / 50) level 2 ∧
      FiniteMenuThreshold.gammaThreshold 2 (61 / 50) level 2 ≤
        9201606432 / 10000000000 := by
  constructor
  · linarith [gammaThreshold_bounds_precise.1]
  · linarith [gammaThreshold_bounds_precise.2]

end Switching.ThreeLevelCertifiedNumerics

end
