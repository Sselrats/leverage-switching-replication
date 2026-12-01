import Switching.ThreeLevelCycle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bounds for the fixed three-level cycle's analytic duration and ratio

The reciprocal flux is integrated on the strictly positive interval with
the manuscript's fixed rational entry and top. The results concern explicit
real integrals and their ratio, not stochastic expected durations or gains.
-/

noncomputable section

namespace Switching.ThreeLevelDuration

open MeasureTheory Set
open ThreeLevelCycle
open scoped BigOperators

/-- An elementary FTC evaluation of the actual shape-two beta kernel. -/
theorem theta_two_closed {x : ℝ} (hx : x ≠ 0) :
    ThetaKernel.theta 2 x = (Real.exp (2 * x) - 1 - 2 * x) / (2 * x ^ 2) := by
  let A : ℝ → ℝ := fun t => -(2 * x * t + 1) * Real.exp (2 * x * (1 - t)) / (4 * x ^ 2)
  have hA : ∀ t, HasDerivAt A (t * Real.exp (2 * x * (1 - t))) t := by
    intro t
    have hd := ((((hasDerivAt_id t).const_mul (2 * x)).add_const 1).neg.mul
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (2 * x)).exp)).div_const
        (4 * x ^ 2)
    convert hd using 1
    · rfl
    · dsimp only [Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, id_eq]
      field_simp
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hA t)
    ((show Continuous (fun t : ℝ => t * Real.exp (2 * x * (1 - t))) by fun_prop).intervalIntegrable 0 1)
  have ht : ThetaKernel.theta 2 x = 2 * ∫ t in (0 : ℝ)..1,
      t * Real.exp (2 * x * (1 - t)) := by
    norm_num [ThetaKernel.theta, ThetaKernel.kernel]
  rw [ht, hi]
  dsimp [A]
  simp only [mul_one, sub_self, mul_zero, Real.exp_zero, mul_zero, zero_add, sub_zero]
  field_simp
  ring

theorem reciprocal_flux_two {x : ℝ} (hx : 0 < x) :
    (CIRRatio.flux (CIRRatio.gammaNormalization 2) 2 x)⁻¹ =
      (2 * x ^ 2)⁻¹ + x⁻¹ + ThetaKernel.theta 2 x := by
  have hgamma : Real.Gamma 2 = 1 := by
    norm_num
  have hflux : CIRRatio.flux (CIRRatio.gammaNormalization 2) 2 x =
      2 * x ^ 2 * Real.exp (-(2 * x)) := by
    norm_num [CIRRatio.flux, CIRRatio.gammaNormalization, CIRRatio.density, hgamma]
    ring
  rw [hflux, mul_inv_rev, Real.exp_neg, inv_inv, theta_two_closed hx.ne']
  field_simp
  ring

/-- Removing the inverse-square singular part leaves a logarithm and a smooth
Theta integral. All endpoints here remain strictly positive. -/
theorem duration_two_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    CycleNumerator.duration 2 a b =
      (2 * a)⁻¹ - (2 * b)⁻¹ + Real.log (b / a) +
        ∫ x in a..b, ThetaKernel.theta 2 x := by
  have hb : 0 < b := ha.trans_le hab
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b :=
    (continuousOn_id.inv₀ (fun x hx => (ha.trans_le hx.1).ne')).intervalIntegrable_of_Icc hab
  have hisq : IntervalIntegrable (fun x : ℝ => (2 * x ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply (continuous_const.mul (continuous_id.pow 2)).continuousOn.inv₀
    intro x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (ha.trans_le hx.1).ne')
  have hisq_eq : (∫ x in a..b, (2 * x ^ 2)⁻¹) = (2 * a)⁻¹ - (2 * b)⁻¹ := by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ => -(2 * y)⁻¹) ((2 * x ^ 2)⁻¹) x := by
      intro x hx
      have hxpos : 0 < x := ha.trans_le ((uIcc_of_le hab ▸ hx).1)
      have hd := (((hasDerivAt_id x).const_mul 2).inv (by positivity)).neg
      simp only [id_eq] at hd
      convert hd using 1
      field_simp
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hisq
    linarith
  unfold CycleNumerator.duration
  rw [intervalIntegral.integral_congr (fun x hx => reciprocal_flux_two
    (ha.trans_le ((uIcc_of_le hab ▸ hx).1)))]
  rw [intervalIntegral.integral_add (hisq.add hi)
    ((ThetaKernel.theta_continuous (by norm_num : (1 : ℝ) < 2)).intervalIntegrable a b),
    intervalIntegral.integral_add hisq hi, hisq_eq, integral_inv_of_pos ha hb]

/-- The actual kernel primitive, independent of any polynomial approximation. -/
def thetaIntegral (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, ThetaKernel.theta 2 t

theorem theta_integral_sub (a b : ℝ) :
    (∫ x in a..b, ThetaKernel.theta 2 x) = thetaIntegral b - thetaIntegral a := by
  have hc := ThetaKernel.theta_continuous (by norm_num : (1 : ℝ) < 2)
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) a) (hc.intervalIntegrable a b)
  unfold thetaIntegral
  linarith

theorem cycleDuration_eq : cycleDuration =
    (2 * entry)⁻¹ - (2 * firstTop)⁻¹ + Real.log (firstTop / entry) +
      thetaIntegral firstTop - thetaIntegral entry := by
  unfold cycleDuration
  rw [duration_two_eq state_order.1 (state_order.2.1.trans state_order.2.2).le,
    theta_integral_sub]
  ring

/-- The finite entry term is retained exactly, rather than bounded by its length. -/
theorem pair_area_eq_theta (eta i j a b : ℝ) :
    (∫ x in a..b, CycleNumerator.pairResidual 2 eta i j x) =
      (j - i) * (((i + j) / 2) * (b - a) -
        ((i + j) / 2 - eta) * (thetaIntegral b - thetaIntegral a)) := by
  have hc := ThetaKernel.theta_continuous (by norm_num : (1 : ℝ) < 2)
  unfold CycleNumerator.pairResidual EdgeCeiling.residual
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable a b) ((hc.const_mul _).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, theta_integral_sub]
  simp only [smul_eq_mul]
  ring

theorem cycleNumerator_eq : cycleNumerator =
    (5 / 8 : ℝ) * firstTop + (27 / 8 : ℝ) * secondTop - 4 * entry - 267 / 100 -
      (3 / 200 : ℝ) * thetaIntegral firstTop -
      (309 / 200 : ℝ) * thetaIntegral secondTop + (39 / 25 : ℝ) * thetaIntegral entry := by
  unfold cycleNumerator CycleNumerator.numerator
  simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat, left, right, top,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pair_area_eq_theta]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem first_thetaIntegral_bounds :
    (3153856548787323377504799933 / 10 ^ 26 : ℝ) ≤ thetaIntegral firstTop ∧
      thetaIntegral firstTop ≤ 3153856548787323377504799935 / 10 ^ 26 := by
  constructor
  · apply le_trans ?_ (ThetaTaylor.primitive_le_integral_theta 50
      (a := firstTop) (by norm_num [firstTop]))
    norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
      Finset.sum_range_succ, Nat.factorial_succ, firstTop]
  · apply (ThetaTaylor.integral_theta_le_primitive_add 50
      (a := firstTop) (by norm_num [firstTop]) (by norm_num [firstTop])).trans
    norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
      Finset.sum_range_succ, Nat.factorial_succ, firstTop]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem second_thetaIntegral_bounds :
    (147829528358200539575495517 / 10 ^ 26 : ℝ) ≤ thetaIntegral secondTop ∧
      thetaIntegral secondTop ≤ 147829528358200539575495518 / 10 ^ 26 := by
  constructor
  · apply le_trans ?_ (ThetaTaylor.primitive_le_integral_theta 30
      (a := secondTop) (by norm_num [secondTop]))
    norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
      Finset.sum_range_succ, Nat.factorial_succ, secondTop]
  · apply (ThetaTaylor.integral_theta_le_primitive_add 30
      (a := secondTop) (by norm_num [secondTop]) (by norm_num [secondTop])).trans
    norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
      Finset.sum_range_succ, Nat.factorial_succ, secondTop]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem entry_thetaIntegral_bounds :
    (10000333344444777786666 / 10 ^ 26 : ℝ) ≤ thetaIntegral entry ∧
      thetaIntegral entry ≤ 10000333344444777786667 / 10 ^ 26 := by
  constructor
  · apply le_trans ?_ (ThetaTaylor.primitive_le_integral_theta 6
      (a := entry) (by norm_num [entry]))
    norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
      Finset.sum_range_succ, Nat.factorial_succ, entry]
  · apply (ThetaTaylor.integral_theta_le_primitive_add 6
      (a := entry) (by norm_num [entry]) (by norm_num [entry])).trans
    norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
      Finset.sum_range_succ, Nat.factorial_succ, entry]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- Finite logarithm sums, with their proved remainder, certify `log 2`. -/
theorem log_two_bounds :
    (69314718055994530941723212 / 10 ^ 26 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ 69314718055994530941723213 / 10 ^ 26 := by
  have hl := Real.sum_range_le_log_div (x := 1 / 3) (by norm_num) (by norm_num) 30
  have hu := Real.log_div_le_sum_range_add (x := 1 / 3) (by norm_num) (by norm_num) 30
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem log_reduced_bounds :
    (5303934300961461386685459 / 10 ^ 26 : ℝ) ≤ Real.log (3455291 / 3276800) ∧
      Real.log (3455291 / 3276800) ≤ 5303934300961461386685460 / 10 ^ 26 := by
  have hl := Real.sum_range_le_log_div (x := 178491 / 6732091) (by norm_num) (by norm_num) 10
  have hu := Real.log_div_le_sum_range_add (x := 178491 / 6732091) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

theorem log_duration_ratio_eq :
    Real.log (firstTop / entry) = 15 * Real.log 2 + Real.log (3455291 / 3276800) := by
  have hr : firstTop / entry = (2 : ℝ) ^ 15 * (3455291 / 3276800) := by
    norm_num [firstTop, entry]
  rw [hr, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num

/-- The actual integral numerator is enclosed without dropping the entry correction. -/
theorem numerator_bounds :
    (90237934747876495466346 / 10 ^ 24 : ℝ) ≤ cycleNumerator ∧
      cycleNumerator ≤ 90237934747876495466347 / 10 ^ 24 := by
  have hw := first_thetaIntegral_bounds
  have hz := second_thetaIntegral_bounds
  have he := entry_thetaIntegral_bounds
  rw [cycleNumerator_eq]
  norm_num only [firstTop, secondTop, entry] at hw hz he ⊢
  constructor
  · linarith [hw.2, hz.2, he.1]
  · linarith [hw.1, hz.1, he.2]

/-- The actual reciprocal-flux integral is bounded, despite the nearby singular endpoint. -/
theorem duration_bounds :
    (5041844006923599290860 / 10 ^ 18 : ℝ) ≤ cycleDuration ∧
      cycleDuration ≤ 5041844006923599290861 / 10 ^ 18 := by
  have hw := first_thetaIntegral_bounds
  have he := entry_thetaIntegral_bounds
  rw [cycleDuration_eq, log_duration_ratio_eq]
  norm_num only [firstTop, entry] at hw he ⊢
  constructor
  · linarith [log_two_bounds.1, log_reduced_bounds.1,
      hw.1, he.2]
  · linarith [log_two_bounds.2, log_reduced_bounds.2,
      hw.2, he.1]

/-- The narrow interval printed for the fixed cycle expression is a theorem
about actual analytic integrals, rather than an assumed numerical record. -/
theorem ratio_enclosure :
    (1789780378448029607 / 10 ^ 23 : ℝ) ≤ cycleNumerator / cycleDuration ∧
      cycleNumerator / cycleDuration ≤ 1789780378448029608 / 10 ^ 23 := by
  constructor
  · apply (le_div_iff₀ duration_pos).2
    linarith [numerator_bounds.1, duration_bounds.2]
  · apply (div_le_iff₀ duration_pos).2
    linarith [numerator_bounds.2, duration_bounds.1]

/-- A short explicit positive lower bound for the same ratio. -/
theorem ratio_gt_rational : (1789 / 100000000 : ℝ) < cycleNumerator / cycleDuration := by
  linarith [ratio_enclosure.1]

/-- The strict lower endpoint stated in the manuscript, using the existing
numerator and duration enclosures without any additional approximation. -/
theorem ratio_gt_printed_lower :
    (1789780378448029607 / 10 ^ 23 : ℝ) < cycleNumerator / cycleDuration := by
  apply (lt_div_iff₀ duration_pos).2
  linarith [numerator_bounds.1, duration_bounds.2]

end Switching.ThreeLevelDuration

end
