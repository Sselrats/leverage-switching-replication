import ItoPort.SigmaEndpoints
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Logarithmic domination and genuine integrability at the eta endpoint. -/

noncomputable section
namespace ItoPort.SigmaImproperIntegral
open Switching Set Filter MeasureTheory
open Switching.ThetaKernel Switching.SigmaDerivative
open scoped Topology

/-- Restrict the positive beta integral to its left half. -/
theorem theta_exp_lower {F z : ℝ} (hF : 1 < F) (hz : 0 ≤ z) :
    (1 / 2 : ℝ) ^ F * Real.exp (F * z / 2) ≤ theta F z := by
  have hFp := parameter_pos hF
  have hiw : IntervalIntegrable (fun t : ℝ => t ^ (F - 1)) volume 0 (1 / 2) :=
    (weight_continuous hF).intervalIntegrable (0 : ℝ) (1 / 2)
  have hik : IntervalIntegrable (kernel F z) volume 0 (1 / 2) :=
    (kernel_continuous hF z).intervalIntegrable (0 : ℝ) (1 / 2)
  have hhalf : (∫ t in (0 : ℝ)..(1 / 2), t ^ (F - 1)) = (1 / 2 : ℝ) ^ F / F := by
    rw [integral_rpow (Or.inl (by linarith : -1 < F - 1))]
    simp only [sub_add_cancel, Real.zero_rpow hFp.ne', sub_zero]
  have hsmall : (∫ t in (0 : ℝ)..(1 / 2), t ^ (F - 1) * Real.exp (F * z / 2)) ≤
      ∫ t in (0 : ℝ)..(1 / 2), kernel F z t := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hiw.mul_const _) hik
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.1 _)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg hFp.le hz) (show 0 ≤ 1 / 2 - t by linarith [ht.2])]
  have hlarge : (∫ t in (0 : ℝ)..(1 / 2), kernel F z t) ≤
      ∫ t in (0 : ℝ)..1, kernel F z t := by
    apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num) _
      (kernel_intervalIntegrable hF z)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hh := mul_le_mul_of_nonneg_left (hsmall.trans hlarge) hFp.le
  rw [intervalIntegral.integral_mul_const, hhalf] at hh
  calc
    (1 / 2 : ℝ) ^ F * Real.exp (F * z / 2) =
        F * ((1 / 2 : ℝ) ^ F / F * Real.exp (F * z / 2)) := by field_simp
    _ ≤ theta F z := hh

theorem theta_exp_lower_paper {F z : ℝ} (hF : 1 < F) (hz : 0 ≤ z) :
    (2 : ℝ) ^ (-F) * Real.exp (F * z / 2) ≤ theta F z := by
  simpa only [Real.rpow_neg_eq_inv_rpow, one_div] using theta_exp_lower hF hz

theorem crossing_log_bound {F eta m : ℝ} (hF : 1 < F) (heta : 0 < eta) (hm : eta < m) :
    crossing F eta m ≤ (2 / F) *
      (Real.log m - Real.log (m - eta) + F * Real.log 2) := by
  have hFp := parameter_pos hF
  have hmpos := heta.trans hm
  have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.exp_pos _)) (theta_exp_lower hF (crossing_pos hF heta hm).le)
  rw [theta_crossing hF heta hm, Real.log_mul
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) F).ne'
    (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2),
    Real.log_div hmpos.ne' (sub_pos.mpr hm).ne',
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hFp]
  nlinarith

theorem sigma_log_bound {F eta m b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hm : eta < m) (hmb : m ≤ b) :
    CIRRatio.sigma F eta m ≤ (2 * eta / F) *
      (Real.log b - Real.log (m - eta) + F * Real.log 2) := by
  have hk : 0 ≤ EdgeCeiling.primitive (theta F) (crossing F eta m) := by
    apply intervalIntegral.integral_nonneg (crossing_pos hF heta hm).le
    intro t ht
    have hmono := (theta_strictMono hF).monotone ht.1
    rw [theta_zero hF] at hmono
    exact sub_nonneg.mpr hmono
  have hs : CIRRatio.sigma F eta m ≤ eta * crossing F eta m := by
    rw [CIRRatio.sigma_eq_theta hF eta, sigma_eq_at_crossing hF heta hm]
    exact sub_le_self _ (mul_nonneg (sub_pos.mpr hm).le hk)
  have hz := mul_le_mul_of_nonneg_left (crossing_log_bound hF heta hm) heta.le
  have hl := Real.log_le_log (heta.trans hm) hmb
  have hc : 0 < 2 * eta / F := div_pos (by positivity) (parameter_pos hF)
  calc
    CIRRatio.sigma F eta m ≤ eta * crossing F eta m := hs
    _ ≤ (2 * eta / F) * (Real.log m - Real.log (m - eta) + F * Real.log 2) := by
      convert hz using 1; ring
    _ ≤ (2 * eta / F) * (Real.log b - Real.log (m - eta) + F * Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le

/-- Integrability includes the singular endpoint, so the improper integral is genuine. -/
theorem sigma_intervalIntegrable {F eta b : ℝ} (hF : 1 < F) (heta : 0 < eta) (hb : eta < b) :
    IntervalIntegrable (CIRRatio.sigma F eta) volume eta b := by
  have hlog : IntervalIntegrable (fun m : ℝ => Real.log (m - eta)) volume eta b := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := b - eta)).comp_sub_right eta
  have hmajor : IntervalIntegrable (fun m : ℝ => (2 * eta / F) *
      (Real.log b - Real.log (m - eta) + F * Real.log 2)) volume eta b :=
    ((intervalIntegrable_const.sub hlog).add intervalIntegrable_const).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le] at hmajor ⊢
  have hc : ContinuousOn (CIRRatio.sigma F eta) (Ioc eta b) := by
    rw [CIRRatio.sigma_eq_theta hF eta]
    exact (sigma_continuousOn hF heta).mono (fun _ hm => hm.1)
  apply hmajor.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with m hm
  rw [Real.norm_eq_abs, abs_of_pos (SigmaEndpoints.sigma_pos hF heta hm.1)]
  exact sigma_log_bound hF heta hm.1 hm.2

/-- The integrals with positive lower cutoffs converge to the endpoint integral. -/
theorem sigma_improper_tendsto {F eta b : ℝ} (hF : 1 < F) (heta : 0 < eta) (hb : eta < b) :
    Tendsto (fun a => ∫ m in a..b, CIRRatio.sigma F eta m) (𝓝[>] eta)
      (𝓝 (∫ m in eta..b, CIRRatio.sigma F eta m)) := by
  have hi := (intervalIntegrable_iff' (by finiteness)).mp (sigma_intervalIntegrable hF heta hb)
  have hc := (intervalIntegral.continuousOn_primitive_interval_left hi) eta left_mem_uIcc
  apply hc.mono_left
  apply le_inf nhdsWithin_le_nhds
  apply le_principal_iff.mpr
  filter_upwards [Ioc_mem_nhdsGT hb] with a ha
  simpa only [uIcc_of_le hb.le] using Ioc_subset_Icc_self ha

end ItoPort.SigmaImproperIntegral
