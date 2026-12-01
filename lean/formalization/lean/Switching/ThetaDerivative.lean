import Switching.ThetaKernel

/-!
# The actual derivative of the beta-weighted Theta kernel

Differentiation under the integral is justified at every real state by a
uniform bound on a compact rectangle. The resulting derivative is strictly
positive because the actual derivative integrand is positive inside `(0,1)`.
Neither differentiability nor strict derivative positivity is assumed.
-/

noncomputable section

namespace Switching.ThetaDerivative

open Set Filter MeasureTheory
open scoped Topology
open ThetaKernel

def thetaPrime (F x : ℝ) : ℝ := F * ∫ t in (0 : ℝ)..1, kernelDerivative F x t

/-- The origin argument extends to the compact rectangle around any state. -/
theorem theta_hasDerivAt {F : ℝ} (hF : 1 < F) (x : ℝ) :
    HasDerivAt (theta F) (thetaPrime F x) x := by
  have hcompact : IsCompact (Icc (x - 1) (x + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image
    (kernelDerivative_joint_continuous hF).norm.continuousOn
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      ∀ y ∈ Ioo (x - 1) (x + 1), ‖kernelDerivative F y t‖ ≤ M := by
    apply Eventually.of_forall
    intro t ht y hy
    have htclosed : t ∈ Icc (0 : ℝ) 1 := by
      apply Ioc_subset_Icc_self
      simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
    exact hM (mem_image_of_mem (fun p : ℝ × ℝ => ‖kernelDerivative F p.1 p.2‖)
      (show (y, t) ∈ Icc (x - 1) (x + 1) ×ˢ Icc (0 : ℝ) 1 from
        ⟨⟨hy.1.le, hy.2.le⟩, htclosed⟩))
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel F) (F' := kernelDerivative F) (x₀ := x)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume) (s := Ioo (x - 1) (x + 1))
    (bound := fun _ : ℝ => M)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y => (kernel_continuous hF y).aestronglyMeasurable)
    (kernel_intervalIntegrable hF x)
    (kernelDerivative_continuous hF x).aestronglyMeasurable
    hbound (continuous_const.intervalIntegrable 0 1)
    (Eventually.of_forall fun t _ y _ => kernel_hasDerivAt F y t)
  exact hd.2.const_mul F

theorem theta_deriv {F : ℝ} (hF : 1 < F) (x : ℝ) :
    deriv (theta F) x = thetaPrime F x :=
  (theta_hasDerivAt hF x).deriv

theorem thetaPrime_continuous {F : ℝ} (hF : 1 < F) : Continuous (thetaPrime F) :=
  continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (kernelDerivative_joint_continuous hF) 0 1)

theorem kernelDerivative_pos {F x t : ℝ} (hF : 1 < F) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < kernelDerivative F x t := by
  unfold kernelDerivative kernel
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.exp_pos _))
    (mul_pos (parameter_pos hF) (sub_pos.mpr ht.2))

/-- Strict positivity is proved from the beta-weighted exponential integral,
including at zero and at negative states. -/
theorem thetaPrime_pos {F : ℝ} (hF : 1 < F) (x : ℝ) : 0 < thetaPrime F x := by
  apply mul_pos (parameter_pos hF)
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    (kernelDerivative_continuous hF x).continuousOn
  · intro t ht
    unfold kernelDerivative kernel
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)
      (mul_nonneg (parameter_pos hF).le (sub_nonneg.mpr ht.2))
  · exact ⟨1 / 2, by norm_num, kernelDerivative_pos hF (by norm_num)⟩

theorem theta_deriv_pos {F : ℝ} (hF : 1 < F) (x : ℝ) : 0 < deriv (theta F) x := by
  rw [theta_deriv hF x]
  exact thetaPrime_pos hF x

theorem theta_deriv_continuous {F : ℝ} (hF : 1 < F) : Continuous (deriv (theta F)) := by
  have heq : deriv (theta F) = thetaPrime F := funext (theta_deriv hF)
  rw [heq]
  exact thetaPrime_continuous hF

end Switching.ThetaDerivative

end
