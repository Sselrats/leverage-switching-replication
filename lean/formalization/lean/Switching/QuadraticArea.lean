import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact area of an actual positive-part quadratic kernel

The kernel is a real function with compact support, and every integral
below is its actual Lebesgue or interval integral. The square-root support
radius and the cubic primitive are calculated explicitly. The statements
supply scalar comparison kernels; identification with a model's curve is
a separate step.
-/

noncomputable section
namespace Switching.QuadraticArea
open Set MeasureTheory
open scoped Topology

def radius (D a : ℝ) : ℝ := Real.sqrt (D / a)

def kernel (D a p q x : ℝ) : ℝ := max (D - a * (x - p) ^ 2) 0 / q

variable {D a p q : ℝ}

theorem radius_nonneg (D a : ℝ) : 0 ≤ radius D a := Real.sqrt_nonneg _

theorem radius_pos (hD : 0 < D) (ha : 0 < a) : 0 < radius D a :=
  Real.sqrt_pos.mpr (div_pos hD ha)

theorem radius_sq (hD : 0 ≤ D) (ha : 0 < a) : radius D a ^ 2 = D / a :=
  Real.sq_sqrt (div_nonneg hD ha.le)

theorem mul_radius_sq (hD : 0 ≤ D) (ha : 0 < a) : a * radius D a ^ 2 = D := by
  rw [radius_sq hD ha]
  field_simp

theorem radius_le_of_le_mul_sq (hD : 0 ≤ D) (ha : 0 < a) {r : ℝ}
    (hr : 0 ≤ r) (hbound : D ≤ a * r ^ 2) : radius D a ≤ r := by
  apply (sq_le_sq₀ (radius_nonneg D a) hr).mp
  rw [radius_sq hD ha]
  apply (div_le_iff₀ ha).mpr
  nlinarith

theorem kernel_nonneg (hq : 0 ≤ q) (D a p x : ℝ) : 0 ≤ kernel D a p q x :=
  div_nonneg (le_max_right _ _) hq

theorem kernel_continuous (D a p q : ℝ) : Continuous (kernel D a p q) :=
  ((continuous_const.sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).max
    continuous_const).div_const q

theorem kernel_eq_zero_of_radius_le_abs (hD : 0 ≤ D) (ha : 0 < a) {x : ℝ}
    (hx : radius D a ≤ |x - p|) : kernel D a p q x = 0 := by
  have hs := (sq_le_sq₀ (radius_nonneg D a) (abs_nonneg (x - p))).mpr hx
  rw [sq_abs] at hs
  have hmul := mul_le_mul_of_nonneg_left hs ha.le
  rw [mul_radius_sq hD ha] at hmul
  simp only [kernel, max_eq_right (by linarith : D - a * (x - p) ^ 2 ≤ 0), zero_div]

theorem kernel_eq_zero_of_le (hD : 0 ≤ D) (ha : 0 < a) {x : ℝ}
    (hx : x ≤ p - radius D a) : kernel D a p q x = 0 := by
  apply kernel_eq_zero_of_radius_le_abs hD ha
  have h := neg_le_abs (x - p)
  linarith

theorem kernel_eq_zero_of_ge (hD : 0 ≤ D) (ha : 0 < a) {x : ℝ}
    (hx : p + radius D a ≤ x) : kernel D a p q x = 0 := by
  apply kernel_eq_zero_of_radius_le_abs hD ha
  have h := le_abs_self (x - p)
  linarith

theorem quadratic_nonneg_on_interval (hD : 0 ≤ D) (ha : 0 < a) {x : ℝ}
    (hx : x ∈ Icc (p - radius D a) (p + radius D a)) : 0 ≤ D - a * (x - p) ^ 2 := by
  have hab : |x - p| ≤ radius D a := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hs := (sq_le_sq₀ (abs_nonneg (x - p)) (radius_nonneg D a)).mpr hab
  rw [sq_abs] at hs
  have hmul := mul_le_mul_of_nonneg_left hs ha.le
  rw [mul_radius_sq hD ha] at hmul
  linarith

theorem kernel_eq_on_interval (hD : 0 ≤ D) (ha : 0 < a) {x : ℝ}
    (hx : x ∈ Icc (p - radius D a) (p + radius D a)) :
    kernel D a p q x = (D - a * (x - p) ^ 2) / q := by
  rw [kernel, max_eq_left (quadratic_nonneg_on_interval hD ha hx)]

theorem support_subset (hD : 0 ≤ D) (ha : 0 < a) :
    Function.support (kernel D a p q) ⊆ Ioo (p - radius D a) (p + radius D a) := by
  intro x hx
  have hx' : kernel D a p q x ≠ 0 := hx
  have hab : |x - p| < radius D a := lt_of_not_ge fun h =>
    hx' (kernel_eq_zero_of_radius_le_abs hD ha h)
  have h := abs_lt.mp hab
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem kernel_hasCompactSupport (hD : 0 ≤ D) (ha : 0 < a) : HasCompactSupport (kernel D a p q) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((support_subset hD ha).trans Ioo_subset_Icc_self)

theorem kernel_integrable (hD : 0 ≤ D) (ha : 0 < a) : Integrable (kernel D a p q) :=
  (kernel_continuous D a p q).integrable_of_hasCompactSupport (kernel_hasCompactSupport hD ha)

private def primitive (D a p q x : ℝ) : ℝ := (D * (x - p) - (a / 3) * (x - p) ^ 3) / q

private theorem primitive_hasDerivAt (D a p q x : ℝ) :
    HasDerivAt (primitive D a p q) ((D - a * (x - p) ^ 2) / q) x := by
  have hx : HasDerivAt (fun y : ℝ => y - p) 1 x := (hasDerivAt_id x).sub_const p
  have hd : HasDerivAt (fun y : ℝ => (D * (y - p) - (a / 3) * (y - p) ^ 3) / q)
      ((D * 1 - (a / 3) * (3 * (x - p) ^ 2 * 1)) / q) x :=
    ((hx.const_mul D).sub ((hx.fun_pow 3).const_mul (a / 3))).div_const q
  unfold primitive
  convert hd using 1
  ring

/-- Exact interval area, including the degenerate zero-height interval. -/
theorem integral_kernel_interval (hD : 0 ≤ D) (ha : 0 < a) :
    (∫ x in (p - radius D a)..(p + radius D a), kernel D a p q x) =
      (4 / 3 : ℝ) * D * radius D a / q := by
  have heq : (∫ x in (p - radius D a)..(p + radius D a), kernel D a p q x) =
      ∫ x in (p - radius D a)..(p + radius D a), (D - a * (x - p) ^ 2) / q := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith [radius_nonneg D a])] at hx
    exact kernel_eq_on_interval hD ha hx
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primitive_hasDerivAt D a p q x)
    (((continuous_const.sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).div_const q).intervalIntegrable _ _)]
  have hcube : a * radius D a ^ 3 = D * radius D a := by
    calc
      _ = (a * radius D a ^ 2) * radius D a := by ring
      _ = _ := by rw [mul_radius_sq hD ha]
  calc
    _ = (2 * (D * radius D a) - (2 / 3 : ℝ) * (a * radius D a ^ 3)) / q := by
      unfold primitive
      ring
    _ = _ := by rw [hcube]; ring

/-- The whole real-line integral is the actual compact quadratic area. -/
theorem integral_kernel (hD : 0 ≤ D) (ha : 0 < a) :
    (∫ x, kernel D a p q x) = (4 / 3 : ℝ) * D * radius D a / q := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset
    ((support_subset (p := p) (q := q) hD ha).trans Ioo_subset_Ioc_self)]
  exact integral_kernel_interval hD ha

/-- If the support starts at or above zero, restricting to positive states
loses no area, including when the left contact is exactly zero. -/
theorem integral_kernel_Ioi (hD : 0 ≤ D) (ha : 0 < a) (hp : 0 ≤ p - radius D a) :
    (∫ x in Ioi (0 : ℝ), kernel D a p q x) = (4 / 3 : ℝ) * D * radius D a / q := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_kernel hD ha
  · intro x hx
    exact kernel_eq_zero_of_le hD ha ((le_of_not_gt hx).trans hp)

theorem kernel_at_center (hD : 0 ≤ D) : kernel D a p q p = D / q := by
  simp only [kernel, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
    sub_zero, max_eq_left hD]

theorem integral_kernel_pos (hD : 0 < D) (ha : 0 < a) (hq : 0 < q) :
    0 < ∫ x, kernel D a p q x := by
  rw [integral_kernel hD.le ha]
  exact div_pos (mul_pos (mul_pos (by norm_num) hD) (radius_pos hD ha)) hq

/-- An equivalent coefficient form useful when the height tends to zero. -/
theorem integral_kernel_eq_sqrt (hD : 0 ≤ D) (ha : 0 < a) :
    (∫ x, kernel D a p q x) = (4 / (3 * q * Real.sqrt a)) * (D * Real.sqrt D) := by
  rw [integral_kernel hD ha, radius, Real.sqrt_div hD a]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem kernel_mono_height {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) (hq : 0 ≤ q) (a p x : ℝ) :
    kernel D₁ a p q x ≤ kernel D₂ a p q x :=
  div_le_div_of_nonneg_right (max_le_max (sub_le_sub_right hD _) le_rfl) hq

theorem kernel_antitone_curvature {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) (hq : 0 ≤ q) (D p x : ℝ) :
    kernel D a₂ p q x ≤ kernel D a₁ p q x :=
  div_le_div_of_nonneg_right (max_le_max (sub_le_sub_left
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) D) le_rfl) hq

theorem kernel_antitone_denominator {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (D a p x : ℝ) :
    kernel D a p q₂ x ≤ kernel D a p q₁ x :=
  div_le_div_of_nonneg_left (le_max_right _ _) hq₁ hq

end Switching.QuadraticArea
end
