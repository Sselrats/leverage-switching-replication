import ItoPort.ThetaHypergeometric
import Switching.ThetaTaylor

/-!
# Finite rational bounds for the actual arbitrary-shape Theta kernel

For rational F and x every displayed finite expression is rational. The
bounds are derived from the actual beta-weighted exponential integral and
its evaluated beta moments, so no Gamma normalization or external series
certificate is an input. The tail estimate is the proved exponential
geometric-tail bound, integrated against the positive beta weight.
-/

noncomputable section
namespace ItoPort.RationalThetaBounds
open Switching Set MeasureTheory
open scoped BigOperators Nat

def term (F : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (F * x) ^ n / (ascPochhammer ℝ n).eval (F + 1)

def poly (F : ℝ) (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, term F n x

def primitiveTerm (F : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  F ^ n * x ^ (n + 1) / (((n : ℝ) + 1) * (ascPochhammer ℝ n).eval (F + 1))

def primitive (F : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, primitiveTerm F n x

theorem term_continuous (F : ℝ) (n : ℕ) : Continuous (term F n) := by
  unfold term
  fun_prop

theorem poly_continuous (F : ℝ) (N : ℕ) : Continuous (poly F N) :=
  continuous_finsetSum _ fun n _ => term_continuous F n

theorem integral_term (F : ℝ) (n : ℕ) (a : ℝ) :
    (∫ x in (0 : ℝ)..a, term F n x) = primitiveTerm F n a := by
  have he : term F n = fun x =>
      (F ^ n / (ascPochhammer ℝ n).eval (F + 1)) * x ^ n := by
    funext x
    simp only [term, mul_pow]
    ring
  rw [he, intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
  unfold primitiveTerm
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem integral_poly (F : ℝ) (N : ℕ) (a : ℝ) :
    (∫ x in (0 : ℝ)..a, poly F N x) = primitive F N a := by
  unfold poly primitive
  rw [intervalIntegral.integral_finsetSum
    (fun n _ => (term_continuous F n).intervalIntegrable 0 a)]
  apply Finset.sum_congr rfl
  intro n _
  exact integral_term F n a

private def weightedTerm (F x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  t ^ (F - 1) * ((F * x * (1 - t)) ^ n / (n ! : ℝ))

private theorem weightedTerm_continuous {F : ℝ} (hF : 1 < F) (x : ℝ) (n : ℕ) :
    Continuous (weightedTerm F x n) := by
  unfold weightedTerm
  exact (ThetaKernel.weight_continuous hF).mul (by fun_prop)

/-- Each integrated exponential coefficient is the literal rational
Pochhammer coefficient; the factorial cancels exactly. -/
theorem integral_weightedTerm {F : ℝ} (hF : 1 < F) (x : ℝ) (n : ℕ) :
    F * (∫ t in (0 : ℝ)..1,
      t ^ (F - 1) * ((F * x * (1 - t)) ^ n / (n ! : ℝ))) = term F n x := by
  have he : (fun t : ℝ => t ^ (F - 1) * ((F * x * (1 - t)) ^ n / (n ! : ℝ))) =
      fun t => ((F * x) ^ n / (n ! : ℝ)) * (t ^ (F - 1) * (1 - t) ^ n) := by
    funext t
    rw [mul_pow]
    ring
  rw [he, intervalIntegral.integral_const_mul]
  have hm := ThetaHypergeometric.normalized_beta_moment
    (ThetaKernel.parameter_pos hF) n
  have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  calc
    F * ((F * x) ^ n / (n ! : ℝ) *
        ∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t) ^ n) =
      ((F * x) ^ n / (n ! : ℝ)) *
        (F * ∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t) ^ n) := by ring
    _ = term F n x := by rw [hm]; unfold term; field_simp

private theorem integral_weightedPoly {F : ℝ} (hF : 1 < F) (x : ℝ) (N : ℕ) :
    F * (∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.range N, weightedTerm F x n t) = poly F N x := by
  rw [intervalIntegral.integral_finsetSum
    (fun n _ => (weightedTerm_continuous hF x n).intervalIntegrable 0 1), Finset.mul_sum]
  unfold poly
  apply Finset.sum_congr rfl
  intro n _
  exact integral_weightedTerm hF x n

theorem poly_le_theta {F x : ℝ} (hF : 1 < F) (N : ℕ) (hx : 0 ≤ x) :
    poly F N x ≤ ThetaKernel.theta F x := by
  rw [← integral_weightedPoly hF x N, ThetaKernel.theta]
  apply mul_le_mul_of_nonneg_left ?_ (ThetaKernel.parameter_pos hF).le
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((continuous_finsetSum _ (fun n _ => weightedTerm_continuous hF x n)).intervalIntegrable 0 1)
    (ThetaKernel.kernel_intervalIntegrable hF x)
  intro t ht
  have hu : 0 ≤ F * x * (1 - t) :=
    mul_nonneg (mul_nonneg (ThetaKernel.parameter_pos hF).le hx) (sub_nonneg.mpr ht.2)
  have he := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hu N)
    (Real.rpow_nonneg ht.1 (F - 1))
  simpa only [weightedTerm, ThetaKernel.kernel, Finset.mul_sum] using he

theorem theta_le_poly_add {F x : ℝ} (hF : 1 < F) (N : ℕ) (hx : 0 ≤ x)
    (hratio : F * x / ((N : ℝ) + 1) ≤ 1 / 2) :
    ThetaKernel.theta F x ≤ poly F N x + 2 * term F N x := by
  have hp : Continuous (fun t => ∑ n ∈ Finset.range N, weightedTerm F x n t) :=
    continuous_finsetSum _ (fun n _ => weightedTerm_continuous hF x n)
  have ht := weightedTerm_continuous hF x N
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (ThetaKernel.kernel_intervalIntegrable hF x) ((hp.add (ht.const_mul 2)).intervalIntegrable 0 1)
    (f := ThetaKernel.kernel F x)
    (g := fun t => (∑ n ∈ Finset.range N, weightedTerm F x n t) + 2 * weightedTerm F x N t) ?_
  · have hmul := mul_le_mul_of_nonneg_left hi (ThetaKernel.parameter_pos hF).le
    rw [intervalIntegral.integral_add (hp.intervalIntegrable 0 1)
      ((ht.const_mul 2).intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
      mul_add] at hmul
    rw [integral_weightedPoly hF x N] at hmul
    have hm := integral_weightedTerm hF x N
    change F * (∫ t in (0 : ℝ)..1, weightedTerm F x N t) = term F N x at hm
    change ThetaKernel.theta F x ≤ _ at hmul
    nlinarith
  · intro t ht'
    have hu : 0 ≤ F * x * (1 - t) :=
      mul_nonneg (mul_nonneg (ThetaKernel.parameter_pos hF).le hx) (sub_nonneg.mpr ht'.2)
    have hux : F * x * (1 - t) ≤ F * x :=
      mul_le_of_le_one_right (mul_nonneg (ThetaKernel.parameter_pos hF).le hx)
        (by linarith [ht'.1])
    have he := mul_le_mul_of_nonneg_left
      (ThetaTaylor.exp_le_sum_add N hu
        ((div_le_div_of_nonneg_right hux (by positivity)).trans hratio))
      (Real.rpow_nonneg ht'.1 (F - 1))
    convert he using 1 <;>
      simp only [weightedTerm, ThetaKernel.kernel, mul_add, Finset.mul_sum]
    ring

theorem primitive_le_integral_theta {F a : ℝ} (hF : 1 < F) (N : ℕ) (ha : 0 ≤ a) :
    primitive F N a ≤ ∫ x in (0 : ℝ)..a, ThetaKernel.theta F x := by
  rw [← integral_poly F N a]
  exact intervalIntegral.integral_mono_on ha ((poly_continuous F N).intervalIntegrable 0 a)
    ((ThetaKernel.theta_continuous hF).intervalIntegrable 0 a)
    (fun _ hx => poly_le_theta hF N hx.1)

theorem integral_theta_le_primitive_add {F a : ℝ} (hF : 1 < F) (N : ℕ) (ha : 0 ≤ a)
    (hratio : F * a / ((N : ℝ) + 1) ≤ 1 / 2) :
    (∫ x in (0 : ℝ)..a, ThetaKernel.theta F x) ≤
      primitive F N a + 2 * primitiveTerm F N a := by
  have hp := (poly_continuous F N).intervalIntegrable (μ := volume) 0 a
  have ht := (term_continuous F N).intervalIntegrable (μ := volume) 0 a
  have h := intervalIntegral.integral_mono_on ha
    ((ThetaKernel.theta_continuous hF).intervalIntegrable 0 a) (hp.add (ht.const_mul 2))
    (f := ThetaKernel.theta F) (g := fun x => poly F N x + 2 * term F N x) ?_
  · rw [intervalIntegral.integral_add hp (ht.const_mul 2),
      intervalIntegral.integral_const_mul, integral_poly, integral_term] at h
    exact h
  · intro x hx
    exact theta_le_poly_add hF N hx.1
      ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx.2 (ThetaKernel.parameter_pos hF).le)
        (by positivity)).trans hratio)

end ItoPort.RationalThetaBounds
