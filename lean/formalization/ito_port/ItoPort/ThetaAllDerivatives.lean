import Switching.ThetaDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Every derivative of the actual Theta kernel

The beta-weighted exponential is differentiated under the actual integral
at every order. Its strictly positive integrand proves positivity for all
real states, hence in particular on the manuscript's nonnegative halfline.
-/

noncomputable section
namespace ItoPort.ThetaAllDerivatives
open Switching Set Filter MeasureTheory
open ThetaKernel
open scoped Topology ContDiff

/-- The literal integrand in the nth derivative formula. -/
def integrand (F : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  kernel F x t * (F * (1 - t)) ^ n

/-- An actual integral, later identified with `iteratedDeriv`. -/
def moment (F : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  F * ∫ t in (0 : ℝ)..1, integrand F n x t

theorem integrand_joint_continuous {F : ℝ} (hF : 1 < F) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => integrand F n p.1 p.2) := by
  unfold integrand
  exact (kernel_joint_continuous hF).mul ((continuous_const.mul
    (continuous_const.sub continuous_snd)).pow n)

theorem integrand_continuous {F : ℝ} (hF : 1 < F) (n : ℕ) (x : ℝ) :
    Continuous (integrand F n x) :=
  (integrand_joint_continuous hF n).comp (continuous_const.prodMk continuous_id)

theorem integrand_hasDerivAt (F : ℝ) (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => integrand F n y t) (integrand F (n + 1) x t) x := by
  simpa only [integrand, kernelDerivative, pow_succ, mul_assoc, mul_comm, mul_left_comm]
    using (kernel_hasDerivAt F x t).mul_const ((F * (1 - t)) ^ n)

theorem moment_hasDerivAt {F : ℝ} (hF : 1 < F) (n : ℕ) (x : ℝ) :
    HasDerivAt (moment F n) (moment F (n + 1) x) x := by
  have hcompact : IsCompact (Icc (x - 1) (x + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image
    (integrand_joint_continuous hF (n + 1)).norm.continuousOn
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      ∀ y ∈ Ioo (x - 1) (x + 1), ‖integrand F (n + 1) y t‖ ≤ M := by
    apply Eventually.of_forall
    intro t ht y hy
    have htclosed : t ∈ Icc (0 : ℝ) 1 := by
      apply Ioc_subset_Icc_self
      simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
    exact hM (mem_image_of_mem (fun p : ℝ × ℝ => ‖integrand F (n + 1) p.1 p.2‖)
      (show (y, t) ∈ Icc (x - 1) (x + 1) ×ˢ Icc (0 : ℝ) 1 from
        ⟨⟨hy.1.le, hy.2.le⟩, htclosed⟩))
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand F n) (F' := integrand F (n + 1)) (x₀ := x)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume) (s := Ioo (x - 1) (x + 1))
    (bound := fun _ : ℝ => M)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y => (integrand_continuous hF n y).aestronglyMeasurable)
    ((integrand_continuous hF n x).intervalIntegrable 0 1)
    (integrand_continuous hF (n + 1) x).aestronglyMeasurable
    hbound (continuous_const.intervalIntegrable 0 1)
    (Eventually.of_forall fun t _ y _ => integrand_hasDerivAt F n y t)
  exact hd.2.const_mul F

/-- The manuscript's displayed integral is the genuine nth derivative. -/
theorem iteratedDeriv_eq_moment {F : ℝ} (hF : 1 < F) (n : ℕ) :
    iteratedDeriv n (theta F) = moment F n := by
  induction n with
  | zero =>
    ext x
    simp only [iteratedDeriv_zero, moment, integrand, pow_zero, mul_one, theta]
  | succ n hn =>
    rw [iteratedDeriv_succ, hn]
    exact funext fun x => (moment_hasDerivAt hF n x).deriv

theorem iteratedDeriv_eq_integral {F : ℝ} (hF : 1 < F) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (theta F) x =
      F * ∫ t in (0 : ℝ)..1, t ^ (F - 1) * Real.exp (F * x * (1 - t)) *
        (F * (1 - t)) ^ n := by
  rw [iteratedDeriv_eq_moment hF]
  rfl

theorem moment_pos {F : ℝ} (hF : 1 < F) (n : ℕ) (x : ℝ) : 0 < moment F n x := by
  apply mul_pos (parameter_pos hF)
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    (integrand_continuous hF n x).continuousOn
  · intro t ht
    unfold integrand kernel
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)
      (pow_nonneg (mul_nonneg (parameter_pos hF).le (sub_nonneg.mpr ht.2)) n)
  · refine ⟨1 / 2, by norm_num, ?_⟩
    unfold integrand kernel
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _))
      (pow_pos (mul_pos (parameter_pos hF) (by norm_num)) n)

/-- Strict positivity includes order zero and all real states. -/
theorem iteratedDeriv_pos {F : ℝ} (hF : 1 < F) (n : ℕ) (x : ℝ) :
    0 < iteratedDeriv n (theta F) x := by
  rw [iteratedDeriv_eq_moment hF]
  exact moment_pos hF n x

theorem theta_contDiff {F : ℝ} (hF : 1 < F) : ContDiff ℝ ∞ (theta F) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [iteratedDeriv_eq_moment hF]
  exact fun x => (moment_hasDerivAt hF n x).differentiableAt

/-- The proved positive affine tangent also gives divergence at infinity. -/
theorem theta_tendsto_atTop {F : ℝ} (hF : 1 < F) :
    Tendsto (theta F) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let c : ℝ := F / (F + 1)
  have hc : 0 < c := tangent_coefficient_pos hF
  apply eventually_atTop.2
  refine ⟨max 1 ((b - 1) / c), ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxc : (b - 1) / c ≤ x := (le_max_right _ _).trans hx
  have ht := theta_strict_tangent hF (show 0 < x by linarith)
  have hcx : b - 1 ≤ c * x := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hxc
  change 1 + c * x < theta F x at ht
  linarith

end ItoPort.ThetaAllDerivatives
