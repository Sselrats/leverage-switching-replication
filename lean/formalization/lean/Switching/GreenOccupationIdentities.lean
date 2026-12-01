import Switching.GreenOccupationKernel
import Switching.GreenTruncatedMoments

/-!
# Actual Green occupation balance and reward identities

The positive finite measures from `GreenOccupationKernel` satisfy the
endpoint balance identities for every original compact C2 test. Their
reward differences are precisely the signed pair-residual integrals.
All formulas are measure identities; no stochastic realization is assumed.
-/

noncomputable section
namespace Switching.GreenOccupationIdentities
open MeasureTheory Set

theorem integral_generator_upward {F a b : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (φ : CompactBalance.TestFunction) :
    (∫ x, GeneratorIdentity.generator F φ x ∂GreenOccupationKernel.upwardMeasure F a b) =
      φ b - φ a := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  rw [GreenOccupationKernel.integral_upward hF ha hab
    (φ.generator_integrable F (GammaMeasure.law F))]
  calc
    _ = ∫ t in a..b, deriv φ t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : 0 < t := ha.trans_le ((uIcc_of_le hab ▸ ht).1)
      dsimp only
      rw [GreenTruncatedMoments.integral_Iic_generator hF ht'.le φ]
      field_simp [(GreenPoisson.flux_pos hF ht').ne']
    _ = φ b - φ a := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (φ.smooth.differentiable (by norm_num) t).hasDerivAt)
      ((φ.smooth.continuous_deriv (by norm_num)).intervalIntegrable a b)

theorem integral_generator_downward {F a b : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (φ : CompactBalance.TestFunction) :
    (∫ x, GeneratorIdentity.generator F φ x ∂GreenOccupationKernel.downwardMeasure F a b) =
      φ a - φ b := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  rw [GreenOccupationKernel.integral_downward hF ha hab
    (φ.generator_integrable F (GammaMeasure.law F))]
  calc
    _ = ∫ t in a..b, -deriv φ t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : 0 < t := ha.trans_le ((uIcc_of_le hab ▸ ht).1)
      dsimp only
      rw [GreenTruncatedMoments.integral_Ioi_generator hF ht'.le φ]
      field_simp [(GreenPoisson.flux_pos hF ht').ne']
    _ = φ a - φ b := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => (φ.smooth.differentiable (by norm_num) t).hasDerivAt)
          ((φ.smooth.continuous_deriv (by norm_num)).intervalIntegrable a b)]
      ring

theorem integral_reward_difference_upward {F a b : ℝ}
    (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) (eta i j : ℝ) :
    (∫ x, (GeneratorIdentity.reward eta j x - GeneratorIdentity.reward eta i x)
      ∂GreenOccupationKernel.upwardMeasure F a b) =
        ∫ t in a..b, CycleNumerator.pairResidual F eta i j t := by
  change (∫ x, (GeneratorIdentity.reward eta j - GeneratorIdentity.reward eta i) x
    ∂GreenOccupationKernel.upwardMeasure F a b) = _
  rw [GreenOccupationKernel.integral_upward hF ha hab
    ((GreenTruncatedMoments.reward_integrable hF eta j).sub
      (GreenTruncatedMoments.reward_integrable hF eta i))]
  apply intervalIntegral.integral_congr
  intro t ht
  exact GreenTruncatedMoments.integral_Iic_reward_difference_div_flux hF
    (ha.trans_le ((uIcc_of_le hab ▸ ht).1)) eta i j

theorem upward_mass {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) :
    (GreenOccupationKernel.upwardMeasure F a b).real univ = GreenPoisson.upward F b a := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hm : (GreenOccupationKernel.upwardMeasure F a b).real univ =
      ∫ _ : ℝ, (1 : ℝ) ∂GreenOccupationKernel.upwardMeasure F a b := by simp
  rw [hm, GreenOccupationKernel.integral_upward hF ha hab (integrable_const (1 : ℝ))]
  apply intervalIntegral.integral_congr
  intro t ht
  change (∫ _ in Iic t, (1 : ℝ) ∂GammaMeasure.law F) / GreenPoisson.flux F t = _
  rw [GreenTruncatedMoments.integral_Iic_one hF
    (ha.trans_le ((uIcc_of_le hab ▸ ht).1)).le]
  rfl

theorem downward_mass {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) :
    (GreenOccupationKernel.downwardMeasure F a b).real univ = GreenPoisson.downward F a b := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hm : (GreenOccupationKernel.downwardMeasure F a b).real univ =
      ∫ _ : ℝ, (1 : ℝ) ∂GreenOccupationKernel.downwardMeasure F a b := by simp
  rw [hm, GreenOccupationKernel.integral_downward hF ha hab (integrable_const (1 : ℝ))]
  apply intervalIntegral.integral_congr
  intro t ht
  have hs := integral_add_compl (s := Iic t) measurableSet_Iic
    (integrable_const (μ := GammaMeasure.law F) (1 : ℝ))
  rw [compl_Iic, GreenTruncatedMoments.integral_Iic_one hF
    (ha.trans_le ((uIcc_of_le hab ▸ ht).1)).le] at hs
  have he : (∫ _ in Ioi t, (1 : ℝ) ∂GammaMeasure.law F) =
      1 - GreenPoisson.cumulative F t := by simpa using (eq_sub_iff_add_eq'.mpr hs)
  change (∫ _ in Ioi t, (1 : ℝ) ∂GammaMeasure.law F) / GreenPoisson.flux F t = _
  rw [he]
  rfl

end Switching.GreenOccupationIdentities
end
