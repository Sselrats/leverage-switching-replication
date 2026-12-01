import ItoPort.RationalPowerBounds
import ItoPort.NormalizedPairArea

/-!
# Finite series for the unnormalized reciprocal-flux integral

For positive endpoints, expand exp(F*x) against x^(-F). Every term is
integrated exactly. Nonintegral F avoids logarithmic resonances; the concrete
shape 124/45 satisfies this hypothesis. Endpoint real powers are left explicit
and can be enclosed by `RationalPowerBounds` using integer arithmetic.
-/

noncomputable section
namespace ItoPort.RationalScaleBounds
open Switching Set MeasureTheory
open scoped BigOperators Nat

def integrand (F x : ℝ) : ℝ := x ^ (-F) * Real.exp (F * x)
def term (F : ℝ) (n : ℕ) (x : ℝ) : ℝ := x ^ (-F) * ((F * x) ^ n / (n ! : ℝ))
def poly (F : ℝ) (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, term F n x

def primitiveTerm (F : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  F ^ n / (n ! : ℝ) * (x ^ ((n : ℝ) + 1 - F) / ((n : ℝ) + 1 - F))
def primitive (F : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, primitiveTerm F n x

def lower (F : ℝ) (N : ℕ) (a b : ℝ) : ℝ := primitive F N b - primitive F N a
def upper (F : ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  lower F N a b + 2 * (primitiveTerm F N b - primitiveTerm F N a)

theorem integrand_eq_reciprocal {F x : ℝ} (hx : 0 < x) :
    integrand F x = (NormalizedPairArea.flux F x)⁻¹ := by
  unfold integrand NormalizedPairArea.flux
  rw [Real.rpow_neg hx.le, mul_inv_rev, ← Real.exp_neg]
  have he : -(-F * x) = F * x := by ring
  rw [he]
  ring

theorem integrand_continuousOn (F : ℝ) : ContinuousOn (integrand F) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  exact (Real.continuousAt_rpow_const x (-F) (Or.inl hx.ne')).mul (by fun_prop)

theorem term_continuousOn (F : ℝ) (n : ℕ) : ContinuousOn (term F n) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  exact (Real.continuousAt_rpow_const x (-F) (Or.inl hx.ne')).mul (by fun_prop)

theorem poly_continuousOn (F : ℝ) (N : ℕ) : ContinuousOn (poly F N) (Ioi 0) :=
  continuousOn_finsetSum _ fun n _ => term_continuousOn F n

theorem integral_term {F a b : ℝ} (n : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hden : (n : ℝ) + 1 - F ≠ 0) :
    (∫ x in a..b, term F n x) = primitiveTerm F n b - primitiveTerm F n a := by
  have he : (∫ x in a..b, term F n x) =
      ∫ x in a..b, (F ^ n / (n ! : ℝ)) * x ^ ((n : ℝ) - F) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 < x := ha.trans_le ((uIcc_of_le hab ▸ hx).1)
    unfold term
    rw [mul_pow, ← Real.rpow_natCast x n]
    have hp : x ^ (-F) * x ^ (n : ℝ) = x ^ ((n : ℝ) - F) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    calc
      x ^ (-F) * (F ^ n * x ^ (n : ℝ) / (n ! : ℝ)) =
          (F ^ n / (n ! : ℝ)) * (x ^ (-F) * x ^ (n : ℝ)) := by ring
      _ = _ := by rw [hp]
  rw [he, intervalIntegral.integral_const_mul]
  rw [integral_rpow (Or.inr ⟨by intro h; apply hden; linarith, ?_⟩)]
  · have hh : (n : ℝ) - F + 1 = (n : ℝ) + 1 - F := by ring
    rw [hh]
    unfold primitiveTerm
    ring
  · rw [uIcc_of_le hab]
    intro hz
    exact (not_le_of_gt ha) hz.1

theorem integral_poly {F a b : ℝ} (N : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hden : ∀ n : ℕ, (n : ℝ) + 1 - F ≠ 0) :
    (∫ x in a..b, poly F N x) = lower F N a b := by
  have hi (n : ℕ) : IntervalIntegrable (term F n) volume a b :=
    ((term_continuousOn F n).mono (fun x hx => ha.trans_le hx.1)).intervalIntegrable_of_Icc hab
  unfold poly lower primitive
  rw [intervalIntegral.integral_finsetSum (fun n _ => hi n), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  exact integral_term n ha hab (hden n)

/-- The actual reciprocal-flux integral has finite rational-power bounds. -/
theorem integral_bounds {F a b : ℝ} (hF : 0 ≤ F) (N : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hden : ∀ n : ℕ, (n : ℝ) + 1 - F ≠ 0)
    (hratio : F * b / ((N : ℝ) + 1) ≤ 1 / 2) :
    lower F N a b ≤ ∫ x in a..b, integrand F x ∧
      (∫ x in a..b, integrand F x) ≤ upper F N a b := by
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_le hx.1
  have hf : IntervalIntegrable (integrand F) volume a b :=
    ((integrand_continuousOn F).mono hsub).intervalIntegrable_of_Icc hab
  have hp : IntervalIntegrable (poly F N) volume a b :=
    ((poly_continuousOn F N).mono hsub).intervalIntegrable_of_Icc hab
  have ht : IntervalIntegrable (term F N) volume a b :=
    ((term_continuousOn F N).mono hsub).intervalIntegrable_of_Icc hab
  constructor
  · rw [← integral_poly N ha hab hden]
    apply intervalIntegral.integral_mono_on hab hp hf
    intro x hx
    have hx0 := ha.trans_le hx.1
    have h := mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (mul_nonneg hF hx0.le) N) (Real.rpow_nonneg hx0.le (-F))
    simpa only [poly, term, integrand, Finset.mul_sum] using h
  · have h := intervalIntegral.integral_mono_on hab hf (hp.add (ht.const_mul 2))
      (f := integrand F) (g := fun x => poly F N x + 2 * term F N x) ?_
    · rw [intervalIntegral.integral_add hp (ht.const_mul 2),
        intervalIntegral.integral_const_mul, integral_poly N ha hab hden,
        integral_term N ha hab (hden N)] at h
      exact h
    · intro x hx
      have hx0 := ha.trans_le hx.1
      have he := mul_le_mul_of_nonneg_left
        (ThetaTaylor.exp_le_sum_add N (mul_nonneg hF hx0.le)
          ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 hF)
            (by positivity)).trans hratio)) (Real.rpow_nonneg hx0.le (-F))
      convert he using 1 <;> simp only [integrand, poly, term, mul_add, Finset.mul_sum]
      ring

/-- Factoring the common endpoint power leaves an entirely rational polynomial. -/
def rationalPrimitive (F : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, (F * x) ^ n / ((n ! : ℝ) * ((n : ℝ) + 1 - F))

theorem primitive_eq {F x : ℝ} (hx : 0 < x) (N : ℕ) :
    primitive F N x = x ^ (1 - F) * rationalPrimitive F N x := by
  unfold primitive rationalPrimitive
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  unfold primitiveTerm
  rw [show (n : ℝ) + 1 - F = (n : ℝ) + (1 - F) by ring,
    Real.rpow_add hx, Real.rpow_natCast, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem shape124_nonresonant (n : ℕ) : (n : ℝ) + 1 - 124 / 45 ≠ 0 := by
  intro h
  have he : (45 * n : ℕ) = 79 := by
    have hr : (45 : ℝ) * (n : ℝ) = 79 := by linarith
    exact_mod_cast hr
  omega

end ItoPort.RationalScaleBounds
