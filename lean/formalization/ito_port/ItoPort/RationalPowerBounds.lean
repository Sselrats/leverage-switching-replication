import Switching.ThetaTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Kernel-checked rational powers and exponential endpoints

Rational powers of positive real numbers are enclosed by ordinary integer
power inequalities. The latter can be verified by exact `norm_num`. Positive
exponentials use a finite Taylor sum and its proved geometric remainder.
-/

noncomputable section
namespace ItoPort.RationalPowerBounds
open scoped BigOperators Nat

theorem rpow_rat_pow {x : ℝ} (hx : 0 ≤ x) (p q : ℕ) (hq : q ≠ 0) :
    (x ^ ((p : ℝ) / q)) ^ q = x ^ p := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  rw [div_mul_cancel₀ _ hqr, Real.rpow_natCast]

/-- No unverified root-finding primitive is used: both tests are integer powers. -/
theorem rpow_rat_bounds {x l u : ℝ} (hx : 0 ≤ x) (p q : ℕ) (hq : q ≠ 0)
    (hu : 0 ≤ u) (hlower : l ^ q ≤ x ^ p) (hupper : x ^ p ≤ u ^ q) :
    l ≤ x ^ ((p : ℝ) / q) ∧ x ^ ((p : ℝ) / q) ≤ u := by
  have he := rpow_rat_pow hx p q hq
  constructor
  · exact le_of_pow_le_pow_left₀ hq (Real.rpow_nonneg hx _) (by rwa [he])
  · exact le_of_pow_le_pow_left₀ hq hu (by rwa [he])

def expLower (N : ℕ) (u : ℝ) : ℝ := ∑ n ∈ Finset.range N, u ^ n / (n ! : ℝ)
def expUpper (N : ℕ) (u : ℝ) : ℝ := expLower N u + 2 * u ^ N / (N ! : ℝ)

theorem exp_bounds (N : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hratio : u / ((N : ℝ) + 1) ≤ 1 / 2) :
    expLower N u ≤ Real.exp u ∧ Real.exp u ≤ expUpper N u :=
  ⟨Real.sum_le_exp_of_nonneg hu N, Switching.ThetaTaylor.exp_le_sum_add N hu hratio⟩

/-- Integer powering supports exp(48) from a short certificate for exp(1). -/
theorem exp_nat_mul_bounds {u l h : ℝ} (n : ℕ) (hl : 0 ≤ l)
    (hlower : l ≤ Real.exp u) (hupper : Real.exp u ≤ h) :
    l ^ n ≤ Real.exp ((n : ℝ) * u) ∧ Real.exp ((n : ℝ) * u) ≤ h ^ n := by
  rw [Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ hl hlower n,
    pow_le_pow_left₀ (Real.exp_pos u).le hupper n⟩

end ItoPort.RationalPowerBounds
