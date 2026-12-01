import Switching.GreenTruncatedMoments

/-!
# Bounds for the actual Gamma tail-to-flux ratio

The truncated zeroth and first moments give
`q(x) = integral_(x,infinity) (t-1) dGamma(t)`. Consequently the actual
ratio `(1-P(x))/q(x)` is at most `1/(x-1)` for `x>1`, converges to zero
at infinity, and is bounded on every positive closed half-line.

These are explicit measure and function statements used for the active
pair bias. They do not assert a diffusion hitting-time representation.
-/

noncomputable section
namespace Switching.GammaTailRatio
open MeasureTheory Set Filter
open scoped Topology

theorem integral_Ioi_one {F x : ℝ} (hF : 1 < F) (hx : 0 ≤ x) :
    (∫ _ in Ioi x, (1 : ℝ) ∂GammaMeasure.law F) = 1 - GreenPoisson.cumulative F x := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have h := integral_add_compl (s := Iic x) measurableSet_Iic
    (integrable_const (1 : ℝ) (μ := GammaMeasure.law F))
  have htotal : (∫ _ : ℝ, (1 : ℝ) ∂GammaMeasure.law F) = 1 := by simp
  rw [compl_Iic, GreenTruncatedMoments.integral_Iic_one hF hx, htotal] at h
  linarith

theorem integral_Ioi_id {F x : ℝ} (hF : 1 < F) (hx : 0 ≤ x) :
    (∫ t in Ioi x, t ∂GammaMeasure.law F) =
      1 - GreenPoisson.cumulative F x + GreenPoisson.flux F x := by
  have h := integral_add_compl (s := Iic x) measurableSet_Iic (GammaMeasure.integrable_id_law hF)
  rw [compl_Iic, GreenTruncatedMoments.integral_Iic_id hF hx,
    GammaMeasure.integral_id_law hF] at h
  linarith

theorem integral_Ioi_excess {F x : ℝ} (hF : 1 < F) (hx : 0 ≤ x) :
    (∫ t in Ioi x, t - 1 ∂GammaMeasure.law F) = GreenPoisson.flux F x := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  rw [integral_sub (GammaMeasure.integrable_id_law hF).integrableOn (integrable_const 1),
    integral_Ioi_id hF hx, integral_Ioi_one hF hx]
  ring

theorem tail_mass_mul_le_flux {F x : ℝ} (hF : 1 < F) (hx : 0 ≤ x) :
    (x - 1) * (1 - GreenPoisson.cumulative F x) ≤ GreenPoisson.flux F x := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  calc
    (x - 1) * (1 - GreenPoisson.cumulative F x) =
        ∫ t in Ioi x, (x - 1) * (1 : ℝ) ∂GammaMeasure.law F := by
      rw [integral_const_mul, integral_Ioi_one hF hx]
    _ ≤ ∫ t in Ioi x, t - 1 ∂GammaMeasure.law F := by
      apply integral_mono_ae (integrable_const _) ((GammaMeasure.integrable_id_law hF).sub
        (integrable_const 1)).integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change (x - 1) * 1 ≤ t - 1
      simpa only [mul_one] using sub_le_sub_right (le_of_lt ht) 1
    _ = GreenPoisson.flux F x := integral_Ioi_excess hF hx

theorem downwardDensity_le_inv {F x : ℝ} (hF : 1 < F) (hx : 1 < x) :
    GreenPoisson.downwardDensity F x ≤ (x - 1)⁻¹ := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hq := GreenPoisson.flux_pos hF hx0
  unfold GreenPoisson.downwardDensity
  apply (div_le_iff₀ hq).2
  have h := tail_mass_mul_le_flux hF hx0.le
  have hp : 0 < x - 1 := sub_pos.mpr hx
  calc
    1 - GreenPoisson.cumulative F x ≤ GreenPoisson.flux F x / (x - 1) :=
      (le_div_iff₀ hp).2 (by simpa only [mul_comm] using h)
    _ = (x - 1)⁻¹ * GreenPoisson.flux F x := by ring

theorem downwardDensity_tendsto_zero {F : ℝ} (hF : 1 < F) :
    Tendsto (GreenPoisson.downwardDensity F) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b + 1)] with x hx
    linarith
  apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp ht)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (GreenPoisson.downwardDensity_pos hF (lt_trans zero_lt_one hx)).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact downwardDensity_le_inv hF hx

theorem downwardDensity_bounded_on_Ici {F a : ℝ} (hF : 1 < F) (ha : 0 < a) :
    ∃ C : ℝ, ∀ x, a ≤ x → |GreenPoisson.downwardDensity F x| ≤ C := by
  have hc : ContinuousOn (GreenPoisson.downwardDensity F) (Icc a (max a 2)) :=
    (GreenPoisson.downwardDensity_continuousOn hF).mono fun _ hx => ha.trans_le hx.1
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max C 1, ?_⟩
  intro x hx
  rw [abs_of_nonneg (GreenPoisson.downwardDensity_pos hF (ha.trans_le hx)).le]
  by_cases hxu : x ≤ max a 2
  · exact (hC ⟨x, ⟨hx, hxu⟩, rfl⟩).trans (le_max_left _ _)
  · have hx2 : 2 < x := (le_max_right a 2).trans_lt (lt_of_not_ge hxu)
    apply (downwardDensity_le_inv hF (by linarith)).trans
    apply le_trans _ (le_max_right C 1)
    have hp : 0 < x - 1 := by linarith
    rw [inv_le_one₀ hp]
    linarith

end Switching.GammaTailRatio
end
