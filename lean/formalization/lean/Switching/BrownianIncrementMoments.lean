import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Brownian increments and deterministic step sums

Starting from mathlib's finite-dimensional-law definition of a real Brownian
motion, this file proves integrability, centered increment moments, and the
L2 isometry for finite deterministic step sums on a monotone time grid.
Repeated grid times and an empty sum are allowed.

The input `IsBrownianReal B P` is an explicit Brownian-motion hypothesis.
This file constructs neither Brownian motion nor a CIR solution. The finite
sum is not a definition of an Ito integral for random adapted integrands;
no stochastic integral, Ito formula, stopping theorem, or stochastic
occupation identity is assumed or claimed.
-/

noncomputable section

namespace Switching.BrownianIncrementMoments

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The forward increment, with no ordering restriction on its two times. -/
def increment (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ := B t ω - B s ω

theorem increment_memLp_two (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    MemLp (increment B s t) 2 P :=
  (hB.hasLaw_sub t s).hasGaussianLaw.memLp_two

theorem increment_integrable (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    Integrable (increment B s t) P :=
  (hB.integrable_eval t).sub (hB.integrable_eval s)

theorem increment_integral (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    (∫ ω, increment B s t ω ∂P) = 0 := by
  unfold increment
  rw [integral_sub (hB.integrable_eval t) (hB.integrable_eval s),
    hB.integral_eval, hB.integral_eval, sub_self]

theorem increment_sq_integrable (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    Integrable (fun ω => increment B s t ω ^ 2) P :=
  (increment_memLp_two hB s t).integrable_sq

theorem increment_variance (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    variance (increment B s t) P = |(t : ℝ) - s| := by
  change variance (B t - B s) P = _
  rw [(hB.hasLaw_sub t s).variance_eq, variance_id_gaussianReal]
  simp [Real.dist_eq]

/-- The second moment is an ordinary real integral, with integrability
proved separately above, rather than a totalized nonintegrable integral. -/
theorem increment_second_moment (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    (∫ ω, increment B s t ω ^ 2 ∂P) = |(t : ℝ) - s| := by
  rw [← variance_of_integral_eq_zero (increment_memLp_two hB s t).aemeasurable
    (increment_integral hB s t)]
  exact increment_variance hB s t

theorem increment_second_moment_of_le (hB : IsBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, increment B s t ω ^ 2 ∂P) = (t : ℝ) - s := by
  rw [increment_second_moment hB, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))]

/-- Products of separated increments have expectation zero, including
degenerate intervals. All required product integrability follows from L2. -/
theorem disjoint_increment_product_integral (hB : IsBrownianReal B P)
    {r s t u : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) :
    (∫ ω, increment B r s ω * increment B t u ω ∂P) = 0 := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hmem (v : ℝ≥0) : MemLp (B v) 2 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval v).memLp_two
  have hcov : covariance (increment B r s) (increment B t u) P = 0 := by
    unfold increment
    rw [covariance_fun_sub_fun_sub (hmem s) (hmem r) (hmem u) (hmem t)]
    simp only [hB.covariance_eval, min_eq_left (hst.trans htu), min_eq_left hst,
      min_eq_left (hrs.trans (hst.trans htu)), min_eq_left (hrs.trans hst)]
    ring
  rw [covariance_eq_sub (increment_memLp_two hB r s) (increment_memLp_two hB t u),
    increment_integral hB, increment_integral hB, mul_zero, sub_zero] at hcov
  exact hcov

theorem increment_product_integrable (hB : IsBrownianReal B P) (r s t u : ℝ≥0) :
    Integrable (fun ω => increment B r s ω * increment B t u ω) P :=
  (increment_memLp_two hB r s).integrable_mul (increment_memLp_two hB t u)

/-- Finite deterministic step sums are the algebraic starting point for
an eventual L2 stochastic-integral construction. -/
def stepSum {n : ℕ} (B : ℝ≥0 → Ω → ℝ) (time : Fin (n + 1) → ℝ≥0)
    (coefficient : Fin n → ℝ) (ω : Ω) : ℝ :=
  ∑ i, coefficient i * increment B (time i.castSucc) (time i.succ) ω

theorem stepSum_memLp_two (hB : IsBrownianReal B P) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (coefficient : Fin n → ℝ) :
    MemLp (stepSum B time coefficient) 2 P := by
  exact memLp_finsetSum _ fun i _ =>
    (increment_memLp_two hB (time i.castSucc) (time i.succ)).const_mul (coefficient i)

theorem stepSum_integrable (hB : IsBrownianReal B P) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (coefficient : Fin n → ℝ) :
    Integrable (stepSum B time coefficient) P := by
  exact integrable_finsetSum _ fun i _ =>
    (increment_integrable hB (time i.castSucc) (time i.succ)).const_mul (coefficient i)

theorem stepSum_integral (hB : IsBrownianReal B P) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (coefficient : Fin n → ℝ) :
    (∫ ω, stepSum B time coefficient ω ∂P) = 0 := by
  unfold stepSum
  rw [integral_finsetSum _ fun i _ =>
    (increment_integrable hB (time i.castSucc) (time i.succ)).const_mul (coefficient i)]
  simp only [integral_const_mul, increment_integral hB, mul_zero, Finset.sum_const_zero]

theorem stepSum_sq_integrable (hB : IsBrownianReal B P) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (coefficient : Fin n → ℝ) :
    Integrable (fun ω => stepSum B time coefficient ω ^ 2) P :=
  (stepSum_memLp_two hB time coefficient).integrable_sq

/-- The finite-step L2 isometry follows from the actual Brownian joint law:
independence is derived from the monotone grid, not supplied separately. -/
theorem stepSum_second_moment (hB : IsBrownianReal B P) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (htime : Monotone time) (coefficient : Fin n → ℝ) :
    (∫ ω, stepSum B time coefficient ω ^ 2 ∂P) =
      ∑ i, coefficient i ^ 2 * ((time i.succ : ℝ) - time i.castSucc) := by
  rw [← variance_of_integral_eq_zero (stepSum_memLp_two hB time coefficient).aemeasurable
    (stepSum_integral hB time coefficient)]
  let X : Fin n → Ω → ℝ := fun i ω =>
    coefficient i * increment B (time i.castSucc) (time i.succ) ω
  have hX : ∀ i, MemLp (X i) 2 P := fun i =>
    (increment_memLp_two hB (time i.castSucc) (time i.succ)).const_mul (coefficient i)
  have hind : iIndepFun X P :=
    (hB.hasIndepIncrements n time htime).comp (fun i x => coefficient i * x)
      (fun _ => measurable_const.mul measurable_id)
  have hv := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hX i)
    (fun i _ j _ hij => hind.indepFun hij)
  have heq : stepSum B time coefficient = ∑ i, X i := by
    ext ω
    simp [stepSum, X]
  rw [heq, hv]
  apply Finset.sum_congr rfl
  intro i _
  rw [show X i = fun ω => coefficient i * increment B (time i.castSucc) (time i.succ) ω
    from rfl, variance_const_mul, increment_variance hB]
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htime (Fin.castSucc_le_succ i)))]

/-- Stability in L2 on a common deterministic time grid, the finite-sum
identity needed before passing to a completion of step integrands. -/
theorem stepSum_difference_second_moment (hB : IsBrownianReal B P) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (htime : Monotone time) (c d : Fin n → ℝ) :
    (∫ ω, (stepSum B time c ω - stepSum B time d ω) ^ 2 ∂P) =
      ∑ i, (c i - d i) ^ 2 * ((time i.succ : ℝ) - time i.castSucc) := by
  have heq : (fun ω => stepSum B time c ω - stepSum B time d ω) =
      stepSum B time (c - d) := by
    ext ω
    simp only [stepSum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp_rw [show ∀ ω, stepSum B time c ω - stepSum B time d ω =
    stepSum B time (c - d) ω from fun ω => congrFun heq ω]
  simpa only [Pi.sub_apply] using stepSum_second_moment hB time htime (c - d)

end Switching.BrownianIncrementMoments

end
