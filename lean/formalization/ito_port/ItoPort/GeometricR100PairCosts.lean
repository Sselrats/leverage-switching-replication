import Switching.ThreeLevelIntegralBounds

/-! Exact finite Taylor certificates for the six actual pair integrals. The rational
crossing candidates are independently checked by Lean; no external enclosure is a premise. -/

noncomputable section
namespace ItoPort.GeometricR100PairCosts
open Switching ThreeLevelIntegralBounds

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem c01_bounds :
    ((74259972257589091 / 100000000000000000) : ℝ) ≤ PairCost.gammaCost 2 1 1 101 ∧
      PairCost.gammaCost 2 1 1 101 ≤ (18564993064397273 / 25000000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 12) (eta := 1)
    (i := 1) (j := 101)
    (a := (272623948750308749 / 9223372036854775808)) (b := (545247897500617499 / 18446744073709551616))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ] at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem c02_bounds :
    ((2999700040493791 / 4000000000000000) : ℝ) ≤ PairCost.gammaCost 2 1 1 10001 ∧
      PairCost.gammaCost 2 1 1 10001 ≤ (9374062626543097 / 12500000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 12) (eta := 1)
    (i := 1) (j := 10001)
    (a := (2766596634009771 / 9223372036854775808)) (b := (5533193268019543 / 18446744073709551616))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ] at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem c03_bounds :
    ((74999925000101249 / 100000000000000000) : ℝ) ≤ PairCost.gammaCost 2 1 1 1000001 ∧
      PairCost.gammaCost 2 1 1 1000001 ≤ (59999940000081 / 80000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 12) (eta := 1)
    (i := 1) (j := 1000001)
    (a := (55340149210929 / 18446744073709551616)) (b := (27670074605465 / 9223372036854775808))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ] at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem c12_bounds :
    ((73507573759729291 / 100000000000000000) : ℝ) ≤ PairCost.gammaCost 2 1 101 10001 ∧
      PairCost.gammaCost 2 1 101 10001 ≤ (18376893439932323 / 25000000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 12) (eta := 1)
    (i := 101) (j := 10001)
    (a := (684802163851809 / 2305843009213693952)) (b := (5478417310814473 / 18446744073709551616))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ] at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem c13_bounds :
    ((37492463261223737 / 50000000000000000) : ℝ) ≤ PairCost.gammaCost 2 1 101 1000001 ∧
      PairCost.gammaCost 2 1 101 1000001 ≤ (2999397060897899 / 4000000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 12) (eta := 1)
    (i := 101) (j := 1000001)
    (a := (27667307878827 / 9223372036854775808)) (b := (55334615757655 / 18446744073709551616))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ] at h
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem c23_bounds :
    ((14702955739652827 / 20000000000000000) : ℝ) ≤ PairCost.gammaCost 2 1 10001 1000001 ∧
      PairCost.gammaCost 2 1 10001 1000001 ≤ (9189347337283017 / 12500000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 12) (eta := 1)
    (i := 10001) (j := 1000001)
    (a := (27396113877629 / 9223372036854775808)) (b := (54792227755259 / 18446744073709551616))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ] at h
  constructor <;> linarith [h.1, h.2]

end ItoPort.GeometricR100PairCosts
