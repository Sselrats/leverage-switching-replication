import Switching.ThreeLevelIntegralBounds

/-! Exact finite Taylor certificates for the six actual pair integrals. The rational
crossing candidates are independently checked by Lean; no external enclosure is a premise. -/

noncomputable section
namespace ItoPort.FourLevelPairCosts
open Switching ThreeLevelIntegralBounds

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem c01_bounds :
    ((3652151929949631 / 5000000000000000) : ℝ) ≤ PairCost.gammaCost 2 (44973 / 40000) 1 (5 / 4) ∧
      PairCost.gammaCost 2 (44973 / 40000) 1 (5 / 4) ≤ (73043038598992621 / 100000000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 64) (eta := (44973 / 40000))
    (i := 1) (j := (5 / 4))
    (a := (13412266543599564527 / 2305843009213693952)) (b := (838266658974972783 / 144115188075855872))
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
    ((43750354640086801 / 50000000000000000) : ℝ) ≤ PairCost.gammaCost 2 (44973 / 40000) 1 11 ∧
      PairCost.gammaCost 2 (44973 / 40000) 1 11 ≤ (87500709280173603 / 100000000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 24) (eta := (44973 / 40000))
    (i := 1) (j := 11)
    (a := (5464926764817437223 / 18446744073709551616)) (b := (683115845602179653 / 2305843009213693952))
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
    ((5878913173116179 / 6250000000000000) : ℝ) ≤ PairCost.gammaCost 2 (44973 / 40000) 1 111 ∧
      PairCost.gammaCost 2 (44973 / 40000) 1 111 ≤ (18812522153971773 / 20000000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 12) (eta := (44973 / 40000))
    (i := 1) (j := 111)
    (a := (136320200581215 / 4503599627370496)) (b := (558367541580656641 / 18446744073709551616))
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
    ((20845571674118883 / 25000000000000000) : ℝ) ≤ PairCost.gammaCost 2 (44973 / 40000) (5 / 4) 11 ∧
      PairCost.gammaCost 2 (44973 / 40000) (5 / 4) 11 ≤ (83382286696475533 / 100000000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 24) (eta := (44973 / 40000))
    (i := (5 / 4)) (j := 11)
    (a := (5346962550811954401 / 18446744073709551616)) (b := (2673481275405977201 / 9223372036854775808))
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
    ((93637684776704019 / 100000000000000000) : ℝ) ≤ PairCost.gammaCost 2 (44973 / 40000) (5 / 4) 111 ∧
      PairCost.gammaCost 2 (44973 / 40000) (5 / 4) 111 ≤ (4681884238835201 / 5000000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 12) (eta := (44973 / 40000))
    (i := (5 / 4)) (j := 111)
    (a := (139279396738564665 / 4611686018427387904)) (b := (557117586954258661 / 18446744073709551616))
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
    ((78436685014009273 / 100000000000000000) : ℝ) ≤ PairCost.gammaCost 2 (44973 / 40000) 11 111 ∧
      PairCost.gammaCost 2 (44973 / 40000) 11 111 ≤ (39218342507004637 / 50000000000000000) := by
  have h := gammaCost_bounds_from_polynomial (N := 12) (eta := (44973 / 40000))
    (i := 11) (j := 111)
    (a := (512384107202122557 / 18446744073709551616)) (b := (256192053601061279 / 9223372036854775808))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ,
      Nat.factorial_succ])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ] at h
  constructor <;> linarith [h.1, h.2]

end ItoPort.FourLevelPairCosts
