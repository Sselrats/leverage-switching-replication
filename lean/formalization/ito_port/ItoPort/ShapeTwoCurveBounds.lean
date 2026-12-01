import Switching.ThetaTaylor
import Switching.ThreeLevelDuration
import Switching.PairArea

/-!
# Exact rational curve certificates for the shape-two model

The rational levels below are proposed curve heights. They are not identified
with any cost-dependent optimal pair value. Their root brackets are certified
from the actual gamma curve using finite Taylor bounds and kernel-checked
rational arithmetic; no numerical enclosure is assumed.
-/

noncomputable section
namespace ItoPort.ShapeTwoCurveBounds
open Switching Set

/-- The rational part left after isolating the actual theta kernel. -/
def rationalPart (eta i j g x : ℝ) : ℝ :=
  (PairCost.meanReward eta i - g) * ((2 * x ^ 2)⁻¹ + x⁻¹) +
    (j - i) * (i + j) / 2

theorem curve_ratio_eq {x : ℝ} (hx : 0 < x) (eta i j g : ℝ) :
    (PairArea.curve 2 eta i j x - g) * (GreenPoisson.flux 2 x)⁻¹ =
      rationalPart eta i j g x +
        (PairCost.meanReward eta j - g) * ThetaKernel.theta 2 x := by
  have he := PairArea.curve_sub_anchor_div_flux (by norm_num : (1 : ℝ) < 2) hx eta i j
  rw [div_eq_mul_inv] at he
  have hq : (GreenPoisson.flux 2 x)⁻¹ =
      (2 * x ^ 2)⁻¹ + x⁻¹ + ThetaKernel.theta 2 x :=
    ThreeLevelDuration.reciprocal_flux_two hx
  calc
    _ = (PairArea.curve 2 eta i j x - PairCost.meanReward eta i) *
        (GreenPoisson.flux 2 x)⁻¹ +
        (PairCost.meanReward eta i - g) * (GreenPoisson.flux 2 x)⁻¹ := by ring
    _ = CycleNumerator.pairResidual 2 eta i j x +
        (PairCost.meanReward eta i - g) *
          ((2 * x ^ 2)⁻¹ + x⁻¹ + ThetaKernel.theta 2 x) := by rw [he, hq]
    _ = _ := by
      unfold rationalPart CycleNumerator.pairResidual EdgeCeiling.residual PairCost.meanReward
      ring

/-- Evaluate the finite theta polynomial in the normalized curve. -/
def polynomialValue (N : ℕ) (eta i j g x : ℝ) : ℝ :=
  rationalPart eta i j g x +
    (PairCost.meanReward eta j - g) * ThetaPolynomial.poly N x

/-- Evaluate the rigorous upper theta polynomial, including its remainder. -/
def polynomialTailValue (N : ℕ) (eta i j g x : ℝ) : ℝ :=
  rationalPart eta i j g x + (PairCost.meanReward eta j - g) *
    (ThetaPolynomial.poly N x + 2 * ThetaPolynomial.term N x)

/-- Negative theta coefficients reverse the Taylor enclosure. -/
theorem curve_ratio_bounds_of_nonpos (N : ℕ) {eta i j g x : ℝ}
    (hx : 0 < x) (hc : PairCost.meanReward eta j ≤ g)
    (hratio : 2 * x / ((N : ℝ) + 1) ≤ 1 / 2) :
    polynomialTailValue N eta i j g x ≤
        (PairArea.curve 2 eta i j x - g) * (GreenPoisson.flux 2 x)⁻¹ ∧
      (PairArea.curve 2 eta i j x - g) * (GreenPoisson.flux 2 x)⁻¹ ≤
        polynomialValue N eta i j g x := by
  rw [curve_ratio_eq hx]
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonpos_left
      (ThetaTaylor.theta_le_poly_add N hx.le hratio) (sub_nonpos.mpr hc))
  · exact add_le_add le_rfl (mul_le_mul_of_nonpos_left
      (ThetaTaylor.theta_poly_le N hx.le) (sub_nonpos.mpr hc))

theorem curve_ratio_bounds_of_nonneg (N : ℕ) {eta i j g x : ℝ}
    (hx : 0 < x) (hc : g ≤ PairCost.meanReward eta j)
    (hratio : 2 * x / ((N : ℝ) + 1) ≤ 1 / 2) :
    polynomialValue N eta i j g x ≤
        (PairArea.curve 2 eta i j x - g) * (GreenPoisson.flux 2 x)⁻¹ ∧
      (PairArea.curve 2 eta i j x - g) * (GreenPoisson.flux 2 x)⁻¹ ≤
        polynomialTailValue N eta i j g x := by
  rw [curve_ratio_eq hx]
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ThetaTaylor.theta_poly_le N hx.le) (sub_nonneg.mpr hc))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ThetaTaylor.theta_le_poly_add N hx.le hratio) (sub_nonneg.mpr hc))

/-- Strict upper sign checker for a nonpositive theta coefficient. -/
theorem curve_lt_of_polynomial_neg (N : ℕ) {eta i j g x : ℝ}
    (hx : 0 < x) (hc : PairCost.meanReward eta j ≤ g)
    (hpoly : polynomialValue N eta i j g x < 0) :
    PairArea.curve 2 eta i j x < g := by
  have he := curve_ratio_eq hx eta i j g
  have hb : rationalPart eta i j g x +
      (PairCost.meanReward eta j - g) * ThetaKernel.theta 2 x ≤
        polynomialValue N eta i j g x := add_le_add le_rfl
    (mul_le_mul_of_nonpos_left (ThetaTaylor.theta_poly_le N hx.le) (sub_nonpos.mpr hc))
  rw [← he] at hb
  have hq := inv_pos.mpr (GreenPoisson.flux_pos (by norm_num : (1 : ℝ) < 2) hx)
  by_contra h
  exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) hq.le))
    (hb.trans_lt hpoly)

/-- Strict lower sign checker for a nonpositive theta coefficient. -/
theorem curve_gt_of_polynomialTail_pos (N : ℕ) {eta i j g x : ℝ}
    (hx : 0 < x) (hc : PairCost.meanReward eta j ≤ g)
    (hratio : 2 * x / ((N : ℝ) + 1) ≤ 1 / 2)
    (hpoly : 0 < polynomialTailValue N eta i j g x) :
    g < PairArea.curve 2 eta i j x := by
  have hb := (curve_ratio_bounds_of_nonpos N (i := i) hx hc hratio).1
  have hq := inv_pos.mpr (GreenPoisson.flux_pos (by norm_num : (1 : ℝ) < 2) hx)
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hq).mp (hpoly.trans_le hb))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- Endpoint signs for the proposed height 1.34564 on the actual 1--2 curve. -/
theorem pair12_signs :
    PairArea.curve 2 (3 / 2) 1 2 (6505 / 10000) < 134564 / 100000 ∧
    134564 / 100000 < PairArea.curve 2 (3 / 2) 1 2 (6506 / 10000) ∧
    134564 / 100000 < PairArea.curve 2 (3 / 2) 1 2 (14565 / 10000) ∧
    PairArea.curve 2 (3 / 2) 1 2 (14566 / 10000) < 134564 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply curve_lt_of_polynomial_neg 20 (by norm_num) (by norm_num [PairCost.meanReward])
    norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply curve_gt_of_polynomialTail_pos 20 (by norm_num)
      (by norm_num [PairCost.meanReward]) (by norm_num)
    norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply curve_gt_of_polynomialTail_pos 20 (by norm_num)
      (by norm_num [PairCost.meanReward]) (by norm_num)
    norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply curve_lt_of_polynomial_neg 20 (by norm_num) (by norm_num [PairCost.meanReward])
    norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- Endpoint signs for the proposed height 1.13749 on the actual 2--3 curve. -/
theorem pair23_signs :
    PairArea.curve 2 (3 / 2) 2 3 (3258 / 10000) < 113749 / 100000 ∧
    113749 / 100000 < PairArea.curve 2 (3 / 2) 2 3 (3260 / 10000) ∧
    113749 / 100000 < PairArea.curve 2 (3 / 2) 2 3 (8881 / 10000) ∧
    PairArea.curve 2 (3 / 2) 2 3 (8883 / 10000) < 113749 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply curve_lt_of_polynomial_neg 20 (by norm_num) (by norm_num [PairCost.meanReward])
    norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply curve_gt_of_polynomialTail_pos 20 (by norm_num)
      (by norm_num [PairCost.meanReward]) (by norm_num)
    norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply curve_gt_of_polynomialTail_pos 20 (by norm_num)
      (by norm_num [PairCost.meanReward]) (by norm_num)
    norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply curve_lt_of_polynomial_neg 20 (by norm_num) (by norm_num [PairCost.meanReward])
    norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- Endpoint signs for the proposed height 1.48313 on the actual 1--3 curve. -/
theorem pair13_signs :
    PairArea.curve 2 (3 / 2) 1 3 (5163 / 10000) < 148313 / 100000 ∧
    148313 / 100000 < PairArea.curve 2 (3 / 2) 1 3 (5164 / 10000) ∧
    148313 / 100000 < PairArea.curve 2 (3 / 2) 1 3 (10101 / 10000) ∧
    PairArea.curve 2 (3 / 2) 1 3 (10102 / 10000) < 148313 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply curve_lt_of_polynomial_neg 20 (by norm_num) (by norm_num [PairCost.meanReward])
    norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply curve_gt_of_polynomialTail_pos 20 (by norm_num)
      (by norm_num [PairCost.meanReward]) (by norm_num)
    norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply curve_gt_of_polynomialTail_pos 20 (by norm_num)
      (by norm_num [PairCost.meanReward]) (by norm_num)
    norm_num [polynomialTailValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]
  · apply curve_lt_of_polynomial_neg 20 (by norm_num) (by norm_num [PairCost.meanReward])
    norm_num [polynomialValue, rationalPart, PairCost.meanReward, ThetaPolynomial.poly,
      ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial_succ]

/-- A strict sign change brackets a root in the open interval. -/
theorem exists_root_of_upcrossing {eta i j g a b : ℝ} (hab : a < b)
    (ha : PairArea.curve 2 eta i j a < g)
    (hb : g < PairArea.curve 2 eta i j b) :
    ∃ x ∈ Ioo a b, PairArea.curve 2 eta i j x = g := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab.le
    (PairArea.curve_continuous (by norm_num : (1 : ℝ) < 2) eta i j).continuousOn
    (show g ∈ Icc (PairArea.curve 2 eta i j a) (PairArea.curve 2 eta i j b) from
      ⟨ha.le, hb.le⟩)
  refine ⟨x, ⟨?_, ?_⟩, he⟩
  · exact lt_of_le_of_ne hx.1 (by intro h; subst x; exact ha.ne he)
  · exact lt_of_le_of_ne hx.2 (by intro h; subst x; exact hb.ne he.symm)

theorem exists_root_of_downcrossing {eta i j g a b : ℝ} (hab : a < b)
    (ha : g < PairArea.curve 2 eta i j a)
    (hb : PairArea.curve 2 eta i j b < g) :
    ∃ x ∈ Ioo a b, PairArea.curve 2 eta i j x = g := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hab.le
    (PairArea.curve_continuous (by norm_num : (1 : ℝ) < 2) eta i j).continuousOn
    (show g ∈ Icc (PairArea.curve 2 eta i j b) (PairArea.curve 2 eta i j a) from
      ⟨hb.le, ha.le⟩)
  refine ⟨x, ⟨?_, ?_⟩, he⟩
  · exact lt_of_le_of_ne hx.1 (by intro h; subst x; exact ha.ne he.symm)
  · exact lt_of_le_of_ne hx.2 (by intro h; subst x; exact hb.ne he)

/-- Two actual roots at the proposed 1--2 curve height; no cost is an input. -/
theorem pair12_root_brackets :
    (∃ u ∈ Ioo (6505 / 10000 : ℝ) (6506 / 10000),
      PairArea.curve 2 (3 / 2) 1 2 u = 134564 / 100000) ∧
    (∃ w ∈ Ioo (14565 / 10000 : ℝ) (14566 / 10000),
      PairArea.curve 2 (3 / 2) 1 2 w = 134564 / 100000) :=
  ⟨exists_root_of_upcrossing (by norm_num) pair12_signs.1 pair12_signs.2.1,
    exists_root_of_downcrossing (by norm_num) pair12_signs.2.2.1 pair12_signs.2.2.2⟩

theorem pair23_root_brackets :
    (∃ u ∈ Ioo (3258 / 10000 : ℝ) (3260 / 10000),
      PairArea.curve 2 (3 / 2) 2 3 u = 113749 / 100000) ∧
    (∃ w ∈ Ioo (8881 / 10000 : ℝ) (8883 / 10000),
      PairArea.curve 2 (3 / 2) 2 3 w = 113749 / 100000) :=
  ⟨exists_root_of_upcrossing (by norm_num) pair23_signs.1 pair23_signs.2.1,
    exists_root_of_downcrossing (by norm_num) pair23_signs.2.2.1 pair23_signs.2.2.2⟩

theorem pair13_root_brackets :
    (∃ u ∈ Ioo (5163 / 10000 : ℝ) (5164 / 10000),
      PairArea.curve 2 (3 / 2) 1 3 u = 148313 / 100000) ∧
    (∃ w ∈ Ioo (10101 / 10000 : ℝ) (10102 / 10000),
      PairArea.curve 2 (3 / 2) 1 3 w = 148313 / 100000) :=
  ⟨exists_root_of_upcrossing (by norm_num) pair13_signs.1 pair13_signs.2.1,
    exists_root_of_downcrossing (by norm_num) pair13_signs.2.2.1 pair13_signs.2.2.2⟩

end ItoPort.ShapeTwoCurveBounds
