import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Second-order Taylor errors along finite partitions

The local Taylor identity is derived from mathlib's Lagrange remainder
theorem. Only `C²` regularity on an open neighborhood of the state interval
is required. The second derivative is uniformly continuous on the compact
state interval, which gives a uniform quadratic remainder estimate.

The partition parameter is a sequence of state values, not a time mesh.
Thus the same result applies to arbitrary, uniform, and stopped time grids.
All remainder and increment bounds in this file are deterministic.
-/

noncomputable section

namespace ItoPort.TaylorPartition

open Set Filter
open scoped BigOperators Topology NNReal

/-- The actual second-order Taylor error, using ordinary derivatives. -/
def quadraticRemainder (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f y - f x - deriv f x * (y - x) -
    (1 / 2 : ℝ) * iteratedDeriv 2 f x * (y - x) ^ 2

@[simp]
theorem quadraticRemainder_self (f : ℝ → ℝ) (x : ℝ) :
    quadraticRemainder f x x = 0 := by
  simp [quadraticRemainder]

/-- The second-order remainder equals the oscillation of the second
derivative at a genuine intermediate point times half the squared increment. -/
theorem quadraticRemainder_eq_second_deriv_sub
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x y : ℝ}
    (hxy : x ≠ y) (hsegment : uIcc x y ⊆ U) :
    ∃ z ∈ uIoo x y,
      quadraticRemainder f x y =
        (1 / 2 : ℝ) * (iteratedDeriv 2 f z - iteratedDeriv 2 f x) *
          (y - x) ^ 2 := by
  have hxU := hsegment (left_mem_uIcc : x ∈ uIcc x y)
  have hd1 : iteratedDerivWithin 1 f (uIcc x y) x = deriv f x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
      ((hf.contDiffAt (hU.mem_nhds hxU)).of_le (by norm_num)) left_mem_uIcc,
      iteratedDeriv_one]
  have hp : taylorWithinEval f 1 (uIcc x y) x y =
      f x + deriv f x * (y - x) := by
    simp [taylorWithinEval_succ, hd1, smul_eq_mul, mul_comm]
  obtain ⟨z, hz, heq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy (hf.mono hsegment)
  refine ⟨z, hz, ?_⟩
  rw [hp] at heq
  norm_num at heq
  dsimp [quadraticRemainder]
  nlinarith [heq]

/-- A local modulus estimate, requiring only an oscillation bound on the
second derivative. The Taylor identity itself is proved above. -/
theorem abs_quadraticRemainder_le
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b x y ρ ε : ℝ}
    (hsub : Icc a b ⊆ U) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hstep : |y - x| ≤ ρ)
    (hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |v - u| ≤ ρ → |iteratedDeriv 2 f v - iteratedDeriv 2 f u| ≤ ε) :
    |quadraticRemainder f x y| ≤ (ε / 2) * (y - x) ^ 2 := by
  by_cases hxy : x = y
  · subst y
    simp
  have hseg : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  obtain ⟨z, hz, heq⟩ :=
    quadraticRemainder_eq_second_deriv_sub hU hf hxy (hseg.trans hsub)
  have hzseg : z ∈ uIcc x y := Ioo_subset_Icc_self hz
  have hzx : |z - x| ≤ ρ :=
    (abs_sub_left_of_mem_uIcc hzseg).trans hstep
  have hzbound := hosc x hx z (hseg hzseg) hzx
  rw [heq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (sq_nonneg (y - x))]
  nlinarith [mul_le_mul_of_nonneg_right hzbound (sq_nonneg (y - x))]

/-- Ordinary second derivatives are continuous on the compact state interval
when `f` is `C²` on an open neighborhood. -/
theorem continuousOn_second_deriv
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hsub : Icc a b ⊆ U) :
    ContinuousOn (iteratedDeriv 2 f) (Icc a b) := by
  have hcont := hf.continuousOn_iteratedDerivWithin (m := 2) (by norm_num)
    hU.uniqueDiffOn
  apply (hcont.mono hsub).congr
  intro x hx
  exact (iteratedDerivWithin_eq_iteratedDeriv hU.uniqueDiffOn
    (hf.contDiffAt (hU.mem_nhds (hsub hx))) (hsub hx)).symm

/-- Compactness supplies the oscillation hypothesis; it is not an assumed
Taylor error estimate. This includes the endpoints of the compact interval. -/
theorem exists_second_deriv_oscillation
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hsub : Icc a b ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |y - x| ≤ δ → |iteratedDeriv 2 f y - iteratedDeriv 2 f x| ≤ ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (continuousOn_second_deriv hU hf hsub)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1 hu ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  simpa only [Real.dist_eq] using h y hy x hx (by simpa only [Real.dist_eq] using hxy)

/-- Uniform quadratic-smallness of the actual Taylor remainder on a compact
state interval, derived from `C²` regularity. -/
theorem exists_uniform_quadraticRemainder_bound
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hsub : Icc a b ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |y - x| ≤ δ → |quadraticRemainder f x y| ≤ (ε / 2) * (y - x) ^ 2 := by
  obtain ⟨δ, hδ, hosc⟩ := exists_second_deriv_oscillation hU hf hsub hε
  exact ⟨δ, hδ, fun x hx y hy hxy =>
    abs_quadraticRemainder_le hU hf hsub hx hy hxy hosc⟩

/-- A single state increment of a finite partition. -/
def increment {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  x i.succ - x i.castSucc

/-- The actual maximum absolute state increment, with value zero for the
empty partition. The nonnegative-real codomain makes the empty maximum
unambiguous. -/
def maxIncrement {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin n => ‖increment x i‖₊

theorem abs_increment_le_maxIncrement {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    |increment x i| ≤ (maxIncrement x : ℝ) := by
  exact_mod_cast (Finset.le_sup (f := fun j : Fin n => ‖increment x j‖₊)
    (Finset.mem_univ i))

/-- Exact finite telescoping, including every local Taylor remainder. -/
theorem taylor_partition_identity {n : ℕ} (f : ℝ → ℝ) (x : Fin (n + 1) → ℝ) :
    f (x (Fin.last n)) - f (x 0) =
      (∑ i : Fin n, deriv f (x i.castSucc) * increment x i) +
      (∑ i : Fin n, (1 / 2 : ℝ) * iteratedDeriv 2 f (x i.castSucc) *
        increment x i ^ 2) +
      ∑ i : Fin n, quadraticRemainder f (x i.castSucc) (x i.succ) := by
  have htel : (∑ i : Fin n, (f (x i.succ) - f (x i.castSucc))) =
      f (x (Fin.last n)) - f (x 0) := by
    rw [Finset.sum_sub_distrib]
    have h1 := Fin.sum_univ_succ (fun i : Fin (n + 1) => f (x i))
    have h2 := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => f (x i))
    linarith
  rw [← htel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [quadraticRemainder, increment]
  ring

/-- The total Taylor error is controlled by the second-derivative
oscillation times the realized sum of squared state increments. -/
theorem abs_remainder_sum_le
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b ρ ε : ℝ}
    (hsub : Icc a b ⊆ U) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : ∀ i, x i ∈ Icc a b)
    (hstep : ∀ i : Fin n, |increment x i| ≤ ρ)
    (hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |v - u| ≤ ρ → |iteratedDeriv 2 f v - iteratedDeriv 2 f u| ≤ ε) :
    |∑ i : Fin n, quadraticRemainder f (x i.castSucc) (x i.succ)| ≤
      (ε / 2) * ∑ i : Fin n, increment x i ^ 2 := by
  calc
    _ ≤ ∑ i : Fin n, |quadraticRemainder f (x i.castSucc) (x i.succ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (ε / 2) * increment x i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact abs_quadraticRemainder_le hU hf hsub (hx i.castSucc) (hx i.succ)
        (hstep i) hosc
    _ = _ := by rw [Finset.mul_sum]

/-- The error bound evaluated at the actual maximum state increment.
An oscillation modulus need not be monotone for this statement. -/
theorem abs_remainder_sum_le_modulus
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hsub : Icc a b ⊆ U)
    {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : ∀ i, x i ∈ Icc a b)
    (ω : ℝ≥0 → ℝ)
    (hosc : ∀ ρ : ℝ≥0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |v - u| ≤ (ρ : ℝ) →
        |iteratedDeriv 2 f v - iteratedDeriv 2 f u| ≤ ω ρ) :
    |∑ i : Fin n, quadraticRemainder f (x i.castSucc) (x i.succ)| ≤
      (ω (maxIncrement x) / 2) * ∑ i : Fin n, increment x i ^ 2 :=
  abs_remainder_sum_le hU hf hsub x hx (abs_increment_le_maxIncrement x)
    (hosc (maxIncrement x))

/-- Vanishing maximal state increments and a uniformly bounded sum of their
squares force the actual total Taylor remainder to tend to zero.

The compact `C²` hypothesis supplies the needed oscillation modulus. No
Taylor approximation or remainder limit is assumed in this statement. -/
theorem remainder_sum_tendsto_zero
    {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {a b : ℝ} (hsub : Icc a b ⊆ U)
    (n : ι → ℕ) (x : (k : ι) → Fin (n k + 1) → ℝ)
    (hx : ∀ k i, x k i ∈ Icc a b)
    {C : ℝ} (hC : 0 ≤ C)
    (hquadratic : ∀ᶠ k in l, (∑ i : Fin (n k), increment (x k) i ^ 2) ≤ C)
    (hstep : ∀ δ > 0, ∀ᶠ k in l, ∀ i : Fin (n k), |increment (x k) i| ≤ δ) :
    Tendsto (fun k => ∑ i : Fin (n k),
      quadraticRemainder f (x k i.castSucc) (x k i.succ)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η : ℝ := ε / (C + 1)
  have hC1 : 0 < C + 1 := by linarith
  have hη : 0 < η := div_pos hε hC1
  obtain ⟨δ, hδ, hosc⟩ := exists_second_deriv_oscillation hU hf hsub hη
  have hηeq : η * (C + 1) = ε := by
    dsimp [η]
    exact div_mul_cancel₀ ε hC1.ne'
  have hsmall : (η / 2) * C < ε := by
    nlinarith [mul_nonneg hη.le hC]
  filter_upwards [hquadratic, hstep δ hδ] with k hq hs
  have hb := abs_remainder_sum_le hU hf hsub (x k) (hx k) hs hosc
  have hlt : |∑ i : Fin (n k),
      quadraticRemainder f (x k i.castSucc) (x k i.succ)| < ε :=
    hb.trans_lt ((mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ η / 2)).trans_lt
      hsmall)
  simpa only [Real.dist_eq, sub_zero] using hlt

/-- The concrete maximum-increment version of the deterministic remainder
limit, ready to apply to realized stochastic paths. -/
theorem remainder_sum_tendsto_zero_of_maxIncrement
    {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {a b : ℝ} (hsub : Icc a b ⊆ U)
    (n : ι → ℕ) (x : (k : ι) → Fin (n k + 1) → ℝ)
    (hx : ∀ k i, x k i ∈ Icc a b)
    {C : ℝ} (hC : 0 ≤ C)
    (hquadratic : ∀ᶠ k in l, (∑ i : Fin (n k), increment (x k) i ^ 2) ≤ C)
    (hmax : Tendsto (fun k => (maxIncrement (x k) : ℝ)) l (𝓝 0)) :
    Tendsto (fun k => ∑ i : Fin (n k),
      quadraticRemainder f (x k i.castSucc) (x k i.succ)) l (𝓝 0) := by
  apply remainder_sum_tendsto_zero hU hf hsub n x hx hC hquadratic
  intro δ hδ
  have hδevent := hmax.eventually (gt_mem_nhds hδ)
  filter_upwards [hδevent] with k hk
  intro i
  exact (abs_increment_le_maxIncrement (x k) i).trans hk.le

end ItoPort.TaylorPartition
