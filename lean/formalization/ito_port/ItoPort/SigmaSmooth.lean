import ItoPort.ThetaAllDerivatives
import Switching.SigmaSecondDerivative

/-! Smoothness of the genuine inverse crossing and the CIR sigma integral. -/

noncomputable section
namespace ItoPort.SigmaSmooth
open Switching Set
open Switching.SigmaDerivative Switching.SigmaSecondDerivative
open scoped ContDiff

theorem crossing_contDiffOn {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    ContDiffOn ℝ ∞ (crossing F eta) (Ioi eta) := by
  have hdtheta : ContDiff ℝ ∞ (deriv (ThetaKernel.theta F)) :=
    (contDiff_infty_iff_deriv.mp (ThetaAllDerivatives.theta_contDiff hF)).2
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr (crossing_continuousOn hF heta)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun _ hm => (crossing_hasDerivAt hF heta hm).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have ht : ContDiffOn ℝ (n : WithTop ℕ∞)
        (fun m => deriv (ThetaKernel.theta F) (crossing F eta m)) (Ioi eta) :=
      (hdtheta.of_le (by simp)).comp_contDiffOn ih
    have hden : ContDiffOn ℝ (n : WithTop ℕ∞)
        (fun m => (m - eta) ^ 2 * deriv (ThetaKernel.theta F) (crossing F eta m)) (Ioi eta) :=
      ((contDiffOn_id.sub contDiffOn_const).pow 2).mul ht
    have hh : ContDiffOn ℝ (n : WithTop ℕ∞)
        (fun m => -eta / ((m - eta) ^ 2 * deriv (ThetaKernel.theta F) (crossing F eta m)))
        (Ioi eta) := contDiffOn_const.div hden (fun m hm =>
          (mul_pos (sq_pos_of_pos (sub_pos.mpr hm)) (ThetaDerivative.theta_deriv_pos hF _)).ne')
    exact hh.congr (fun _ hm => crossing_deriv hF heta hm)

theorem primitive_contDiff {F : ℝ} (hF : 1 < F) :
    ContDiff ℝ ∞ (EdgeCeiling.primitive (ThetaKernel.theta F)) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun z => (primitive_hasDerivAt hF z).differentiableAt, ?_⟩
  have he : deriv (EdgeCeiling.primitive (ThetaKernel.theta F)) =
      fun z => ThetaKernel.theta F z - 1 :=
    funext (fun z => (primitive_hasDerivAt hF z).deriv)
  rw [he]
  exact (ThetaAllDerivatives.theta_contDiff hF).sub contDiff_const

theorem sigma_contDiffOn {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    ContDiffOn ℝ ∞ (CIRRatio.sigma F eta) (Ioi eta) := by
  rw [CIRRatio.sigma_eq_theta hF eta]
  have hz := crossing_contDiffOn hF heta
  have hk := (primitive_contDiff hF).comp_contDiffOn hz
  have hh : ContDiffOn ℝ ∞ (fun m => eta * crossing F eta m -
      (m - eta) * EdgeCeiling.primitive (ThetaKernel.theta F) (crossing F eta m)) (Ioi eta) :=
    (contDiffOn_const.mul hz).sub ((contDiffOn_id.sub contDiffOn_const).mul hk)
  exact hh.congr (fun _ hm => sigma_eq_at_crossing hF heta hm)

end ItoPort.SigmaSmooth
