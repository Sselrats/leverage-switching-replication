import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial pieces of the shape-two kernel

These finite polynomials are the integrals of the exponential Taylor
polynomials against the shape-two beta weight. All identities below are
finite algebra and actual interval integration. In particular, no infinite
series interchange or numerical quadrature is assumed.
-/

noncomputable section

namespace Switching.ThetaPolynomial

open MeasureTheory
open scoped BigOperators

/-- The `n`th coefficient term of the shape-two kernel. -/
def term (n : ℕ) (x : ℝ) : ℝ := 2 * (2 * x) ^ n / (n + 2).factorial

/-- The first `N` kernel terms, including the empty sum when `N=0`. -/
def poly (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, term n x

/-- The primitive of one kernel term, normalized to vanish at zero. -/
def primitiveTerm (n : ℕ) (x : ℝ) : ℝ :=
  2 * 2 ^ n * x ^ (n + 1) / (((n : ℝ) + 1) * (n + 2).factorial)

/-- The primitive of the finite kernel polynomial. -/
def primitive (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, primitiveTerm n x

theorem term_continuous (n : ℕ) : Continuous (term n) := by
  unfold term
  fun_prop

theorem poly_continuous (N : ℕ) : Continuous (poly N) := by
  unfold poly
  exact continuous_finsetSum _ fun n _ => term_continuous n

theorem primitiveTerm_zero (n : ℕ) : primitiveTerm n 0 = 0 := by
  simp [primitiveTerm]

theorem primitive_zero (N : ℕ) : primitive N 0 = 0 := by
  simp [primitive, primitiveTerm_zero]

theorem integral_term (n : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, term n t) = primitiveTerm n x := by
  have heq : term n = fun t : ℝ => (2 * 2 ^ n / (n + 2).factorial) * t ^ n := by
    funext t
    unfold term
    rw [mul_pow]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
  unfold primitiveTerm
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem integral_poly (N : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, poly N t) = primitive N x := by
  unfold poly primitive
  rw [intervalIntegral.integral_finsetSum
    (fun n _ => (term_continuous n).intervalIntegrable 0 x)]
  exact Finset.sum_congr rfl fun n _ => integral_term n x

/-- Reflection reduces the beta moment to two elementary monomial integrals. -/
theorem beta_moment (n : ℕ) :
    (∫ t in (0 : ℝ)..1, t * (1 - t) ^ n) = 1 / (((n : ℝ) + 1) * (n + 2)) := by
  have hswap : (∫ t in (0 : ℝ)..1, t * (1 - t) ^ n) =
      ∫ t in (0 : ℝ)..1, (1 - t) * t ^ n := by
    simpa only [sub_sub_cancel, sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (fun t : ℝ => (1 - t) * t ^ n)
        (a := 0) (b := 1) 1)
  rw [hswap]
  have heq : (fun t : ℝ => (1 - t) * t ^ n) = (fun t : ℝ => t ^ n - t ^ (n + 1)) := by
    funext t
    rw [pow_succ]
    ring
  rw [heq, intervalIntegral.integral_sub
    ((show Continuous (fun t : ℝ => t ^ n) by fun_prop).intervalIntegrable 0 1)
    ((show Continuous (fun t : ℝ => t ^ (n + 1)) by fun_prop).intervalIntegrable 0 1),
    integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn' : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hn'' : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- A single exponential-polynomial term integrates to its kernel term. -/
theorem kernel_exp_term_integral (n : ℕ) (x : ℝ) :
    2 * (∫ t in (0 : ℝ)..1, t * ((2 * x * (1 - t)) ^ n / n.factorial)) =
      term n x := by
  have heq : (fun t : ℝ => t * ((2 * x * (1 - t)) ^ n / n.factorial)) =
      (fun t : ℝ => ((2 * x) ^ n / n.factorial) * (t * (1 - t) ^ n)) := by
    funext t
    rw [mul_pow]
    ring
  rw [heq, intervalIntegral.integral_const_mul, beta_moment]
  unfold term
  rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Finite integration is exact for every real `x` and every `N`, including zero. -/
theorem kernel_exp_poly_integral (N : ℕ) (x : ℝ) :
    2 * (∫ t in (0 : ℝ)..1,
      t * (∑ n ∈ Finset.range N, (2 * x * (1 - t)) ^ n / n.factorial)) = poly N x := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => kernel_exp_term_integral n x
  · intro n _
    apply Continuous.intervalIntegrable
    fun_prop

end Switching.ThetaPolynomial

end
