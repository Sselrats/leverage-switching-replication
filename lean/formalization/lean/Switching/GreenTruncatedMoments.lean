import Switching.GreenPoisson
import Switching.CompactBalance
import Switching.CycleNumerator

/-!
# Truncated Gamma moments and probability current

The actual Gamma integrals over a half-line are computed from P and q.
The compact-test generator integral is q times the test derivative. These
identities are the inputs to the Green occupation transport formulas.
No expected hitting time or stochastic process is used here.
-/

noncomputable section
namespace Switching.GreenTruncatedMoments
open MeasureTheory Set Filter
open scoped Topology

theorem setIntegral_law {F : ℝ} (hF : 1 < F) {s : Set ℝ} (hs : MeasurableSet s)
    (r : ℝ → ℝ) :
    (∫ x in s, r x ∂GammaMeasure.law F) =
      ∫ x in s ∩ Ioi 0, r x * GammaMeasure.density F x := by
  rw [← integral_indicator hs, GammaMeasure.integral_law hF]
  simp only [← indicator_mul_left]
  rw [integral_indicator hs, Measure.restrict_restrict hs]

theorem integral_Iic_law {F t : ℝ} (hF : 1 < F) (ht : 0 ≤ t) (r : ℝ → ℝ) :
    (∫ x in Iic t, r x ∂GammaMeasure.law F) =
      ∫ x in 0..t, r x * GammaMeasure.density F x := by
  rw [setIntegral_law hF measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    intervalIntegral.integral_of_le ht]

theorem integral_Iic_one {F t : ℝ} (hF : 1 < F) (ht : 0 ≤ t) :
    (∫ _ in Iic t, (1 : ℝ) ∂GammaMeasure.law F) = GreenPoisson.cumulative F t := by
  rw [integral_Iic_law hF ht]
  simp only [one_mul]
  rfl

theorem integral_Iic_id {F t : ℝ} (hF : 1 < F) (ht : 0 ≤ t) :
    (∫ x in Iic t, x ∂GammaMeasure.law F) =
      GreenPoisson.cumulative F t - GreenPoisson.flux F t := by
  rw [integral_Iic_law hF ht]
  have hq : Continuous (GreenPoisson.flux F) :=
    (continuous_id.mul (GammaMeasure.density_continuous hF)).div_const F
  have hcont := (GreenPoisson.cumulative_continuous hF).sub hq
  have hd : ∀ x ∈ Ioo 0 t, HasDerivAt
      (fun y => GreenPoisson.cumulative F y - GreenPoisson.flux F y)
      (x * GammaMeasure.density F x) x := by
    intro x hx
    convert (GreenPoisson.cumulative_hasDerivAt hF x).sub
      (GreenPoisson.flux_hasDerivAt hF hx.1) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont.continuousOn hd
    ((continuous_id.mul (GammaMeasure.density_continuous hF)).intervalIntegrable 0 t)]
  have hP0 : GreenPoisson.cumulative F 0 = 0 := by
    simp [GreenPoisson.cumulative, CIRRatio.cumulative]
  have hq0 : GreenPoisson.flux F 0 = 0 := by simp [GreenPoisson.flux, CIRRatio.flux]
  simp only [Pi.sub_apply, hP0, hq0, sub_self, sub_zero]

/-- The source term in the weak balance is the actual endpoint current. -/
theorem integral_Iic_generator {F t : ℝ} (hF : 1 < F) (ht : 0 ≤ t)
    (φ : CompactBalance.TestFunction) :
    (∫ x in Iic t, GeneratorIdentity.generator F φ x ∂GammaMeasure.law F) =
      GreenPoisson.flux F t * deriv φ t := by
  rw [integral_Iic_law hF ht]
  have hc := GammaStationarity.current_contDiff F φ.smooth φ.positive
  have hd : ∀ x ∈ Ioo 0 t, HasDerivAt (GammaStationarity.current F φ)
      (GeneratorIdentity.generator F φ x * GammaMeasure.density F x) x := by
    intro x hx
    convert GammaStationarity.current_hasDerivAt (ThetaKernel.parameter_pos hF).ne'
      hx.1 (φ.smooth.differentiable_deriv_two x) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc.continuous.continuousOn hd
    (((GammaStationarity.generator_continuous F φ.smooth).mul
      (GammaMeasure.density_continuous hF)).intervalIntegrable 0 t),
    GammaStationarity.current_zero, sub_zero]
  rfl

theorem integral_Ioi_generator {F t : ℝ} (hF : 1 < F) (ht : 0 ≤ t)
    (φ : CompactBalance.TestFunction) :
    (∫ x in Ioi t, GeneratorIdentity.generator F φ x ∂GammaMeasure.law F) =
      -(GreenPoisson.flux F t * deriv φ t) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hsum := integral_add_compl (s := Iic t) measurableSet_Iic
    (φ.generator_integrable F (GammaMeasure.law F))
  rw [compl_Iic, integral_Iic_generator hF ht φ,
    GammaStationarity.integral_generator_eq_zero hF φ.smooth φ.compact φ.positive] at hsum
  linarith

theorem integral_Iic_reward {F t : ℝ} (hF : 1 < F) (ht : 0 ≤ t) (eta a : ℝ) :
    (∫ x in Iic t, GeneratorIdentity.reward eta a x ∂GammaMeasure.law F) =
      PairCost.meanReward eta a * GreenPoisson.cumulative F t +
        a ^ 2 / 2 * GreenPoisson.flux F t := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hi := (GammaMeasure.integrable_id_law hF).integrableOn (s := Iic t)
  have heq : GeneratorIdentity.reward eta a = fun x => (eta * a) * 1 - (a ^ 2 / 2) * x := by
    funext x
    unfold GeneratorIdentity.reward
    ring
  rw [heq, integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,
    integral_const_mul, integral_Iic_one hF ht, integral_Iic_id hF ht]
  unfold PairCost.meanReward
  ring

theorem reward_integrable {F : ℝ} (hF : 1 < F) (eta a : ℝ) :
    Integrable (GeneratorIdentity.reward eta a) (GammaMeasure.law F) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  exact (integrable_const _).sub (((GammaMeasure.integrable_id_law hF).const_mul _).div_const _)

theorem integral_Iic_reward_difference_div_flux {F t : ℝ} (hF : 1 < F)
    (ht : 0 < t) (eta i j : ℝ) :
    (∫ x in Iic t, GeneratorIdentity.reward eta j x - GeneratorIdentity.reward eta i x
      ∂GammaMeasure.law F) / GreenPoisson.flux F t =
        CycleNumerator.pairResidual F eta i j t := by
  rw [integral_sub (reward_integrable hF eta j).integrableOn
    (reward_integrable hF eta i).integrableOn,
    integral_Iic_reward hF ht.le, integral_Iic_reward hF ht.le]
  have hq := (GreenPoisson.flux_pos hF ht).ne'
  have hP : GreenPoisson.cumulative F t =
      ThetaKernel.theta F t * GreenPoisson.flux F t :=
    (div_eq_iff hq).mp (CIRRatio.gamma_cumulative_div_flux hF ht)
  rw [hP]
  unfold PairCost.meanReward CycleNumerator.pairResidual EdgeCeiling.residual
  field_simp
  ring

end Switching.GreenTruncatedMoments
end
