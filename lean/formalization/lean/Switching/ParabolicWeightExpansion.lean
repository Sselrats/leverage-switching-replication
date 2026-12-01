import Switching.QuadraticArea

/-!
# Symmetric parabolic integration and cancellation of the odd term

This exact integral estimate is a tool for a higher-order area expansion.
The quadratic remainder bound on the weight is explicit; changing the
actual pair area into these coordinates is not asserted by this module.
-/

noncomputable section
namespace Switching.ParabolicWeightExpansion
open Set MeasureTheory Filter

private def primitive (w c₀ c₁ c₂ x : ℝ) : ℝ :=
  c₀ * (w ^ 2 * x - x ^ 3 / 3) + c₁ * (w ^ 2 * x ^ 2 / 2 - x ^ 4 / 4) +
    c₂ * (w ^ 2 * x ^ 3 / 3 - x ^ 5 / 5)

private theorem primitive_hasDerivAt (w c₀ c₁ c₂ x : ℝ) :
    HasDerivAt (primitive w c₀ c₁ c₂) ((w ^ 2 - x ^ 2) * (c₀ + c₁ * x + c₂ * x ^ 2)) x := by
  have h₀ := ((hasDerivAt_id x).const_mul (w ^ 2)).sub (((hasDerivAt_id x).fun_pow 3).div_const 3)
  have h₁ := ((((hasDerivAt_id x).fun_pow 2).const_mul (w ^ 2)).div_const 2).sub
    (((hasDerivAt_id x).fun_pow 4).div_const 4)
  have h₂ := ((((hasDerivAt_id x).fun_pow 3).const_mul (w ^ 2)).div_const 3).sub
    (((hasDerivAt_id x).fun_pow 5).div_const 5)
  convert ((h₀.const_mul c₀).add (h₁.const_mul c₁)).add (h₂.const_mul c₂) using 1
  · rfl
  · dsimp only [id_eq]
    ring

theorem integral_quadratic_weight (w c₀ c₁ c₂ : ℝ) :
    (∫ x in (-w)..w, (w ^ 2 - x ^ 2) * (c₀ + c₁ * x + c₂ * x ^ 2)) =
      (4 / 3 : ℝ) * c₀ * w ^ 3 + (4 / 15 : ℝ) * c₂ * w ^ 5 := by
  have hc : Continuous (fun x : ℝ => (w ^ 2 - x ^ 2) * (c₀ + c₁ * x + c₂ * x ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primitive_hasDerivAt w c₀ c₁ c₂ x) (hc.intervalIntegrable _ _)]
  unfold primitive
  ring

theorem integral_affine_weight (w c₀ c₁ : ℝ) :
    (∫ x in (-w)..w, (w ^ 2 - x ^ 2) * (c₀ + c₁ * x)) = (4 / 3 : ℝ) * c₀ * w ^ 3 := by
  simpa only [zero_mul, mul_zero, add_zero] using integral_quadratic_weight w c₀ c₁ 0

theorem integral_error_weight (w : ℝ) :
    (∫ x in (-w)..w, (w ^ 2 - x ^ 2) * x ^ 2) = (4 / 15 : ℝ) * w ^ 5 := by
  simpa only [zero_mul, mul_zero, zero_add, one_mul, mul_one] using integral_quadratic_weight w 0 0 1

theorem weight_nonneg {w x : ℝ} (hw : 0 ≤ w) (hx : x ∈ Icc (-w) w) : 0 ≤ w ^ 2 - x ^ 2 := by
  have hs := (sq_le_sq₀ (abs_nonneg x) hw).mpr (abs_le.mpr hx)
  rw [sq_abs] at hs
  linarith

/-- The odd term cancels exactly. A quadratic remainder in the local
weight produces an explicit fifth-order integral remainder. -/
theorem integral_remainder_bound {k : ℝ → ℝ} {w c₀ c₁ C : ℝ}
    (hw : 0 ≤ w) (hk : ContinuousOn k (Icc (-w) w))
    (hremainder : ∀ x ∈ Icc (-w) w, |k x - c₀ - c₁ * x| ≤ C * x ^ 2) :
    |(∫ x in (-w)..w, (w ^ 2 - x ^ 2) * k x) - (4 / 3 : ℝ) * c₀ * w ^ 3| ≤
      (4 / 15 : ℝ) * C * w ^ 5 := by
  have hab : -w ≤ w := by linarith
  have hweight : Continuous (fun x : ℝ => w ^ 2 - x ^ 2) := by fun_prop
  have hmain : IntervalIntegrable (fun x => (w ^ 2 - x ^ 2) * k x) volume (-w) w :=
    (hweight.continuousOn.mul hk).intervalIntegrable_of_Icc hab
  have haff : Continuous (fun x : ℝ => (w ^ 2 - x ^ 2) * (c₀ + c₁ * x)) := by fun_prop
  have hbound : Continuous (fun x : ℝ => C * ((w ^ 2 - x ^ 2) * x ^ 2)) := by fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (g := fun x : ℝ => C * ((w ^ 2 - x ^ 2) * x ^ 2)) (f := fun x =>
      (w ^ 2 - x ^ 2) * (k x - c₀ - c₁ * x)) hab
    (Eventually.of_forall fun x hx => by
      have hx' : x ∈ Icc (-w) w := ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg hw hx')]
      have ht := mul_le_mul_of_nonneg_left (hremainder x hx') (weight_nonneg hw hx')
      nlinarith) (hbound.intervalIntegrable _ _)
  have heq : (fun x => (w ^ 2 - x ^ 2) * (k x - c₀ - c₁ * x)) =
      fun x => (w ^ 2 - x ^ 2) * k x - (w ^ 2 - x ^ 2) * (c₀ + c₁ * x) := by
    funext x
    ring
  rw [heq, intervalIntegral.integral_sub hmain (haff.intervalIntegrable _ _),
    integral_affine_weight, Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_error_weight] at h
  nlinarith

end Switching.ParabolicWeightExpansion
end
