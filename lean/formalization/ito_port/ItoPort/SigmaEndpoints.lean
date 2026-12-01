import Switching.SigmaSecondDerivative
import Mathlib.Topology.Order.IntermediateValue

/-! Endpoint limits and the full positive range of the actual CIR sigma integral. -/

noncomputable section
namespace ItoPort.SigmaEndpoints
open Switching Set Filter MeasureTheory
open Switching.SigmaDerivative
open scoped Topology

theorem sigma_pos {F eta m : ℝ} (hF : 1 < F) (heta : 0 < eta) (hm : eta < m) :
    0 < CIRRatio.sigma F eta m := by
  rw [CIRRatio.sigma_eq_theta hF eta]
  exact EdgeCeiling.sigma_pos _ eta (F / (F + 1)) m heta
    (ThetaKernel.tangent_coefficient_pos hF) hm (ThetaKernel.theta_continuousOn hF)
    (ThetaKernel.theta_zero hF) (ThetaKernel.theta_monotoneOn hF)
    (fun _ hx => ThetaKernel.theta_strict_tangent hF hx)

theorem sub_tendsto_atTop (eta : ℝ) :
    Tendsto (fun m : ℝ => m - eta) atTop atTop := by
  simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-eta)
    (tendsto_id : Tendsto (fun m : ℝ => m) atTop atTop)

/-- The actual positive integral decreases to zero at the infinite endpoint. -/
theorem sigma_tendsto_zero {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    Tendsto (CIRRatio.sigma F eta) atTop (𝓝 0) := by
  have hu : Tendsto (fun m : ℝ => (eta ^ 2 / (2 * (F / (F + 1)))) / (m - eta))
      atTop (𝓝 0) := (sub_tendsto_atTop eta).const_div_atTop _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop eta] with m hm
    exact (sigma_pos hF heta hm).le
  · filter_upwards [eventually_gt_atTop eta] with m hm
    simpa only [div_div] using ((CIRRatio.sigma_properties hF heta).2.2.1 m hm).le

/-- Fixed finite-endpoint trials force divergence as the midpoint approaches eta. -/
theorem sigma_tendsto_atTop {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    Tendsto (CIRRatio.sigma F eta) (𝓝[>] eta) atTop := by
  apply tendsto_atTop.2
  intro b
  let z : ℝ := (|b| + 1) / eta
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have he : eta * z = |b| + 1 := by dsimp [z]; field_simp
  have hb : b < eta * z := by rw [he]; linarith [le_abs_self b]
  have ht : Tendsto (fun m : ℝ => eta * z - (m - eta) *
      EdgeCeiling.primitive (ThetaKernel.theta F) z) (𝓝[>] eta) (𝓝 (eta * z)) := by
    have h : Continuous (fun m : ℝ => eta * z - (m - eta) *
        EdgeCeiling.primitive (ThetaKernel.theta F) z) := by fun_prop
    simpa using h.continuousAt.tendsto.mono_left
      (show 𝓝[>] eta ≤ 𝓝 eta from nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_gt_nhds hb)] with m hm hbm
  rw [CIRRatio.sigma_eq_theta hF eta]
  exact hbm.le.trans (trial_le_sigma hF heta hm hz)

/-- Every strictly positive target has exactly one admissible midpoint. -/
theorem exists_unique_sigma_eq {F eta c : ℝ} (hF : 1 < F) (heta : 0 < eta) (hc : 0 < c) :
    ∃! m, eta < m ∧ CIRRatio.sigma F eta m = c := by
  have hcont : ContinuousOn (CIRRatio.sigma F eta) (Ioi eta) := by
    rw [CIRRatio.sigma_eq_theta hF eta]
    exact sigma_continuousOn hF heta
  have htop : (atTop : Filter ℝ) ≤ 𝓟 (Ioi eta) :=
    le_principal_iff.mpr (eventually_gt_atTop eta)
  obtain ⟨m, hm, he⟩ := isPreconnected_Ioi.intermediate_value_Ioi htop
    (show 𝓝[>] eta ≤ 𝓟 (Ioi eta) from inf_le_right) hcont
    (sigma_tendsto_zero hF heta) (sigma_tendsto_atTop hF heta) hc
  refine ⟨m, ⟨hm, he⟩, ?_⟩
  intro n hn
  exact (CIRRatio.sigma_properties hF heta).1.injOn hn.1 hm (hn.2.trans he.symm)

theorem sigma_bijOn {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    BijOn (CIRRatio.sigma F eta) (Ioi eta) (Ioi 0) := by
  refine ⟨fun m hm => sigma_pos hF heta hm, (CIRRatio.sigma_properties hF heta).1.injOn, ?_⟩
  intro c hc
  obtain ⟨m, hm, _⟩ := exists_unique_sigma_eq hF heta hc
  exact ⟨m, hm⟩

/-- The positive inverse-kernel crossing tends to zero at infinity. -/
theorem crossing_tendsto_zero {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    Tendsto (crossing F eta) atTop (𝓝 0) := by
  have hr : Tendsto (fun m : ℝ => 1 + eta / (m - eta)) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add ((sub_tendsto_atTop eta).const_div_atTop eta)
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop eta] with m hm
    exact ha.trans (crossing_pos hF heta hm)
  · intro a ha
    have htheta : 1 < ThetaKernel.theta F a := by
      rw [← ThetaKernel.theta_zero hF]
      exact ThetaKernel.theta_strictMono hF ha
    filter_upwards [eventually_gt_atTop eta, hr.eventually (eventually_lt_nhds htheta)] with m hm hrm
    apply (ThetaKernel.theta_strictMono hF).lt_iff_lt.mp
    rw [theta_crossing hF heta hm]
    have he : m / (m - eta) = 1 + eta / (m - eta) := by
      field_simp [(sub_pos.mpr hm).ne']; ring
    rwa [he]

theorem sigma_second_tendsto_zero {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    Tendsto (deriv (deriv (CIRRatio.sigma F eta))) atTop (𝓝 0) := by
  have hi : Tendsto (fun m : ℝ => (m - eta)⁻¹) atTop (𝓝 0) :=
    (sub_tendsto_atTop eta).inv_tendsto_atTop
  have hd := (ThetaDerivative.theta_deriv_continuous hF).continuousAt.tendsto.comp
    (crossing_tendsto_zero hF heta)
  have hlim : Tendsto (fun m : ℝ => eta ^ 2 * ((m - eta)⁻¹) ^ 3 /
      deriv (ThetaKernel.theta F) (crossing F eta m)) atTop (𝓝 0) := by
    convert ((tendsto_const_nhds : Tendsto (fun _ : ℝ => eta ^ 2) atTop
      (𝓝 (eta ^ 2))).mul (hi.pow 3)).div hd
      (ThetaDerivative.theta_deriv_pos hF 0).ne' using 1 <;> simp
    rfl
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop eta] with m hm
  rw [SigmaSecondDerivative.cir_sigma_second_deriv hF heta hm]
  simp only [inv_pow, div_eq_mul_inv, mul_inv_rev]
  ring

end ItoPort.SigmaEndpoints
