import Switching.ThetaPolynomial
import Switching.ThetaKernel
import Mathlib.Analysis.Complex.Exponential

/-!
# Certified finite Taylor bounds for the actual F=2 kernel

The exponential remainder is a mathematical bound, and the resulting
polynomial bounds are integrated against the actual beta kernel.
No sampled values or external numerical enclosures are assumed.
-/

noncomputable section
namespace Switching.ThetaTaylor
open MeasureTheory Set Finset

/-- A real version of the complex exponential's geometric-tail estimate. -/
theorem exp_le_sum_add {u : ℝ} (N : ℕ) (hu : 0 ≤ u)
    (hratio : u / ((N : ℝ) + 1) ≤ 1 / 2) :
    Real.exp u ≤ (∑ k ∈ range N, u ^ k / (k.factorial : ℝ)) +
      2 * u ^ N / (N.factorial : ℝ) := by
  have hc : ‖(u : ℂ)‖ / (N.succ : ℝ) ≤ 1 / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu, Nat.cast_succ] using hratio
  have he := Complex.exp_bound' (x := (u : ℂ)) (n := N) hc
  have hreal : |Real.exp u - ∑ k ∈ range N, u ^ k / (k.factorial : ℝ)| ≤
      |u| ^ N / (N.factorial : ℝ) * 2 := by
    convert he using 1 <;> norm_cast
  rw [abs_of_nonneg hu] at hreal
  have hle := (le_abs_self _).trans hreal
  have hmul : u ^ N / (N.factorial : ℝ) * 2 = 2 * u ^ N / (N.factorial : ℝ) := by ring
  rw [hmul] at hle
  linarith

private theorem kernel_taylor_continuous (N : ℕ) (x : ℝ) :
    Continuous (fun t : ℝ => t * ∑ k ∈ range N, (2 * x * (1 - t)) ^ k / (k.factorial : ℝ)) :=
  continuous_id.mul (continuous_finsetSum _ (fun k _ =>
    ((continuous_const.mul (continuous_const.sub continuous_id)).pow k).div_const _))

private theorem kernel_term_continuous (N : ℕ) (x : ℝ) :
    Continuous (fun t : ℝ => t * ((2 * x * (1 - t)) ^ N / (N.factorial : ℝ))) :=
  continuous_id.mul (((continuous_const.mul (continuous_const.sub continuous_id)).pow N).div_const _)

private theorem theta_two_eq (x : ℝ) :
    ThetaKernel.theta 2 x = 2 * ∫ t in (0 : ℝ)..1, t * Real.exp (2 * x * (1 - t)) := by
  norm_num [ThetaKernel.theta, ThetaKernel.kernel]

private theorem theta_lower_integral (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    2 * (∫ t in (0 : ℝ)..1, t * ∑ k ∈ range N,
      (2 * x * (1 - t)) ^ k / (k.factorial : ℝ)) ≤ ThetaKernel.theta 2 x := by
  rw [theta_two_eq]
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((kernel_taylor_continuous N x).intervalIntegrable 0 1)
    ((continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 1)
  intro t ht
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hx) (sub_nonneg.mpr ht.2)) N) ht.1

private theorem theta_upper_integral (N : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hratio : 2 * x / ((N : ℝ) + 1) ≤ 1 / 2) :
    ThetaKernel.theta 2 x ≤
      2 * (∫ t in (0 : ℝ)..1, t * ∑ k ∈ range N,
        (2 * x * (1 - t)) ^ k / (k.factorial : ℝ)) +
      2 * (2 * (∫ t in (0 : ℝ)..1, t * ((2 * x * (1 - t)) ^ N / (N.factorial : ℝ)))) := by
  have hupper := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 1)
    (((kernel_taylor_continuous N x).add ((kernel_term_continuous N x).const_mul 2)).intervalIntegrable 0 1)
    (f := fun t => t * Real.exp (2 * x * (1 - t)))
    (g := fun t => t * (∑ k ∈ range N, (2 * x * (1 - t)) ^ k / (k.factorial : ℝ)) +
      2 * (t * ((2 * x * (1 - t)) ^ N / (N.factorial : ℝ)))) ?_
  · rw [theta_two_eq]
    rw [intervalIntegral.integral_add
      ((kernel_taylor_continuous N x).intervalIntegrable 0 1)
      (((kernel_term_continuous N x).const_mul 2).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul] at hupper
    linarith
  · intro t ht
    have hu : 0 ≤ 2 * x * (1 - t) :=
      mul_nonneg (mul_nonneg (by norm_num) hx) (sub_nonneg.mpr ht.2)
    have hux : 2 * x * (1 - t) ≤ 2 * x := by
      nlinarith [mul_nonneg hx ht.1]
    have huRatio := (div_le_div_of_nonneg_right hux (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)).trans hratio
    have he := mul_le_mul_of_nonneg_left (exp_le_sum_add N hu huRatio) ht.1
    convert he using 1
    ring

/-- Every finite kernel Taylor polynomial is a lower bound for the actual Theta. -/
theorem theta_poly_le (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ThetaPolynomial.poly N x ≤ ThetaKernel.theta 2 x := by
  rw [← ThetaPolynomial.kernel_exp_poly_integral N x]
  exact theta_lower_integral N hx

/-- Twice the first omitted kernel term bounds the entire tail under the
explicit exponential ratio condition. -/
theorem theta_le_poly_add (N : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hratio : 2 * x / ((N : ℝ) + 1) ≤ 1 / 2) :
    ThetaKernel.theta 2 x ≤ ThetaPolynomial.poly N x + 2 * ThetaPolynomial.term N x := by
  rw [← ThetaPolynomial.kernel_exp_poly_integral N x,
    ← ThetaPolynomial.kernel_exp_term_integral N x]
  exact theta_upper_integral N hx hratio

/-- Integrating the finite polynomial gives an exact rational-coefficient
lower bound on the actual Theta integral. -/
theorem primitive_le_integral_theta (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ThetaPolynomial.primitive N a ≤ ∫ x in (0 : ℝ)..a, ThetaKernel.theta 2 x := by
  rw [← ThetaPolynomial.integral_poly N a]
  exact intervalIntegral.integral_mono_on ha
    ((ThetaPolynomial.poly_continuous N).intervalIntegrable 0 a)
    ((ThetaKernel.theta_continuous (by norm_num : (1 : ℝ) < 2)).intervalIntegrable 0 a)
    (fun _ hx => theta_poly_le N hx.1)

/-- The same tail estimate integrates to twice the primitive of the first
omitted term. The endpoint ratio condition controls the entire interval. -/
theorem integral_theta_le_primitive_add (N : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hratio : 2 * a / ((N : ℝ) + 1) ≤ 1 / 2) :
    (∫ x in (0 : ℝ)..a, ThetaKernel.theta 2 x) ≤
      ThetaPolynomial.primitive N a + 2 * ThetaPolynomial.primitiveTerm N a := by
  have hpoly := (ThetaPolynomial.poly_continuous N).intervalIntegrable (μ := volume) 0 a
  have hterm := (ThetaPolynomial.term_continuous N).intervalIntegrable (μ := volume) 0 a
  have h := intervalIntegral.integral_mono_on (μ := volume) ha
    ((ThetaKernel.theta_continuous (by norm_num : (1 : ℝ) < 2)).intervalIntegrable 0 a)
    (hpoly.add (hterm.const_mul 2))
    (f := ThetaKernel.theta 2)
    (g := fun x => ThetaPolynomial.poly N x + 2 * ThetaPolynomial.term N x) ?_
  · rw [intervalIntegral.integral_add hpoly (hterm.const_mul 2),
      intervalIntegral.integral_const_mul, ThetaPolynomial.integral_poly,
      ThetaPolynomial.integral_term] at h
    exact h
  · intro x hx
    apply theta_le_poly_add N hx.1
    exact (div_le_div_of_nonneg_right (by linarith [hx.2] : 2 * x ≤ 2 * a)
      (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)).trans hratio

end Switching.ThetaTaylor
