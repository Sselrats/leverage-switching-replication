import Switching.CutoffGenerator
import Switching.GammaCutoffErrors
import Switching.CompactBalance
import Switching.MenuOccupationCertificate

/-!
# Removing concrete cutoffs from the occupation certificate

Actual smooth cutoffs, Gamma moments, the generator product rule, and the
explicit bias bounds imply convergence of the running generator integrals.
Together with bounded bias differences, labelwise balance for these concrete
cutoff tests yields summed balance and the finite-menu objective bound.

The Gamma marginal and balance for the compact C1,1 cutoff biases remain
inputs. Extending C2 compact-test balance to those biases by mollification,
stationary-measure uniqueness, and stochastic policy realization are not
asserted. No cutoff error or running-convergence premise is left here.
-/

noncomputable section
namespace Switching.CutoffOccupation
open MeasureTheory Set Filter
open scoped BigOperators Topology
open GeneratorIdentity

theorem generator_cutoff_convergence {F K : ℝ} {μ : Measure ℝ} (h : ℝ → ℝ)
    (hF : 1 < F) (hK : 0 ≤ K) (hμ : μ ≤ GammaMeasure.law F)
    (hh : Differentiable ℝ h) (hdh : Continuous (deriv h))
    (hsecond : ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv h) x)
    (hA : Integrable (generator F h) μ)
    (hgrowth : ∀ x, 0 < x → |h x| ≤ K * (1 + x))
    (hderiv : ∀ x, 0 < x → |deriv h x| ≤ K) :
    (∀ N, Integrable (generator F (fun y => SmoothCutoff.cutoff N y * h y)) μ) ∧
      Tendsto (fun N => ∫ x, generator F (fun y => SmoothCutoff.cutoff N y * h y) x ∂μ)
        atTop (𝓝 (∫ x, generator F h x ∂μ)) := by
  have hc N : Integrable (fun x => SmoothCutoff.cutoff N x * generator F h x) μ :=
    SwitchingCutoff.cutoff_mul_integrable μ _ _ hA
      (SmoothCutoff.cutoff_smooth N (n := 0)).continuous.aestronglyMeasurable
      (Eventually.of_forall (SmoothCutoff.cutoff_abs_le_one N))
  have he N := GammaCutoffErrors.productError_integrable h hF hK hμ
    hh.continuous hdh hgrowth hderiv N
  have hid N :
      (∫ x, generator F (fun y => SmoothCutoff.cutoff N y * h y) x ∂μ) =
      (∫ x, SmoothCutoff.cutoff N x * generator F h x ∂μ) +
        ∫ x, GammaCutoffErrors.productError F h N x ∂μ := by
    rw [integral_congr_ae (CutoffGenerator.cutoff_generator_mul_ae hh hsecond N)]
    exact integral_add (hc N) (he N)
  constructor
  · intro N
    exact ((hc N).add (he N)).congr
      (CutoffGenerator.cutoff_generator_mul_ae hh hsecond N).symm
  · have hl := SwitchingCutoff.tendsto_integral_cutoff_mul μ (generator F h)
      SmoothCutoff.cutoff hA
      (fun N => (SmoothCutoff.cutoff_smooth N (n := 0)).continuous.aestronglyMeasurable)
      (fun N => Eventually.of_forall (SmoothCutoff.cutoff_abs_le_one N))
      ((GammaCutoffErrors.ae_pos_of_le_law hμ).mono fun _ hx => SmoothCutoff.tendsto_cutoff hx)
    have he := GammaCutoffErrors.tendsto_integral_productError h hF hK hμ
      hh.continuous hdh hgrowth hderiv
    simpa only [add_zero, ← hid] using hl.add he

/-- No bound or error limit is an input for the actual shifted integral bias. -/
theorem shifted_value_generator_cutoff_convergence {F eta a b : ℝ} {μ : Measure ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b)
    (hm : a = b ∨ eta < (a + b) / 2) (hμ : μ ≤ GammaMeasure.law F) (c : ℝ) :
    (∀ N, Integrable (generator F (fun y => SmoothCutoff.cutoff N y *
      (value F eta a b y + c))) μ) ∧
      Tendsto (fun N => ∫ x, generator F (fun y => SmoothCutoff.cutoff N y *
        (value F eta a b y + c)) x ∂μ) atTop
        (𝓝 (∫ x, generator F (fun y => value F eta a b y + c) x ∂μ)) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le (GammaMeasure.law F) hμ
  have hAC : μ ≪ volume.restrict (Ioi 0) :=
    hμ.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hm' : a = b ∨ eta ≤ (a + b) / 2 := hm.imp id le_of_lt
  have hreg := GeneratorIntegrability.shifted_value_C1 hF eta a b c
  obtain ⟨hg, hd⟩ := GammaCutoffErrors.shifted_value_bounds hF heta.le hab hm' c
  exact generator_cutoff_convergence _ hF
    (add_nonneg (BiasRegularity.slopeBound_nonneg heta.le hab) (abs_nonneg c)) hμ
    hreg.1 hreg.2 (CutoffGenerator.shifted_value_twice_differentiable_ae hF heta hab hm hAC c)
    (GeneratorIntegrability.shifted_value_generator_integrable hF heta hab hm
      ((GammaMeasure.integrable_id_law hF).mono_measure hμ) hAC c) hg hd

open MenuOccupationCertificate

theorem certificate_generator_cutoff_convergence
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (occupation : Fin (N + 1) → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (i : Fin (N + 1)) :
    (∀ J, Integrable (generator F (fun y => SmoothCutoff.cutoff J y *
      certificate F eta cost level i y)) (occupation i)) ∧
      Tendsto (fun J => ∫ x, generator F (fun y => SmoothCutoff.cutoff J y *
        certificate F eta cost level i y) x ∂occupation i) atTop
        (𝓝 (∫ x, generator F (certificate F eta cost level i) x ∂occupation i)) := by
  obtain ⟨hab, hm⟩ := anchor_conditions horder hpremium i
  exact shifted_value_generator_cutoff_convergence hF heta hab hm
    (GammaOccupation.occupation_le_law occupation hmarginal i) _

/-- Labelwise balance for the concrete compact cutoff biases implies the
untruncated summed balance. Switching locations need no moment assumption. -/
theorem summed_balance_of_cutoff_tests
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (occupation : Fin (N + 1) → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (switching : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    [∀ e, IsFiniteMeasure (switching e)]
    (hsupport : ∀ e, ∀ᵐ x ∂switching e, 0 < x)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (htests : ∀ J (i : Fin (N + 1)), CompactBalance.labelBalance F occupation switching i
      (fun x => SmoothCutoff.cutoff J x * certificate F eta cost level i x) = 0) :
    (∑ i : Fin (N + 1), ∫ x, generator F (certificate F eta cost level i) x ∂occupation i) +
      (∑ e, ∫ x, OccupationGap.biasDifference
        (fun i : Fin (N + 1) => certificate F eta cost level i) e x ∂switching e) = 0 := by
  have hr := tendsto_finsetSum Finset.univ (fun i _ =>
    (certificate_generator_cutoff_convergence (cost := cost)
      occupation hmarginal hF heta horder hpremium i).2)
  have hs := SwitchingCutoff.tendsto_truncatedSwitching switching
    (fun i : Fin (N + 1) => certificate F eta cost level i) cost
    (fun e => ((certificate_continuous hF eta cost level e.val.2).sub
      (certificate_continuous hF eta cost level e.val.1)).aestronglyMeasurable)
    (fun e => (hsupport e).mono fun x hx => certificate_difference_abs_le
      hF heta horder hpremium hcost
      (by have := e.val.1.isLt; omega) (by have := e.val.2.isLt; omega) hx.le)
    SmoothCutoff.cutoff
    (fun _ J => (SmoothCutoff.cutoff_smooth J (n := 0)).continuous.aestronglyMeasurable)
    (fun _ J => Eventually.of_forall (SmoothCutoff.cutoff_abs_le_one J))
    (fun e => (hsupport e).mono fun _ hx => SmoothCutoff.tendsto_cutoff hx)
  have hz J :
      (∑ i : Fin (N + 1), ∫ x, generator F (fun y => SmoothCutoff.cutoff J y *
        certificate F eta cost level i y) x ∂occupation i) +
      SwitchingCutoff.truncatedSwitching switching
        (fun i : Fin (N + 1) => certificate F eta cost level i) SmoothCutoff.cutoff J = 0 := by
    unfold SwitchingCutoff.truncatedSwitching
    rw [← CompactBalance.sum_labelBalance F occupation switching
      (fun i : Fin (N + 1) => fun x => SmoothCutoff.cutoff J x * certificate F eta cost level i x)]
    · exact Finset.sum_eq_zero fun i _ => htests J i
    · intro e i
      exact ((SmoothCutoff.cutoff_smooth J (n := 0)).continuous.mul
        (certificate_continuous hF eta cost level i)).integrable_of_hasCompactSupport
        (SmoothCutoff.cutoff_hasCompactSupport J).mul_right
  have hzero : Tendsto (fun J =>
      (∑ i : Fin (N + 1), ∫ x, generator F (fun y => SmoothCutoff.cutoff J y *
        certificate F eta cost level i y) x ∂occupation i) +
      SwitchingCutoff.truncatedSwitching switching
        (fun i : Fin (N + 1) => certificate F eta cost level i) SmoothCutoff.cutoff J)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  exact tendsto_nhds_unique (hr.add hs) hzero

theorem objective_le_anchor_of_cutoff_tests
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (occupation : Fin (N + 1) → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (switching : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    [∀ e, IsFiniteMeasure (switching e)]
    (hsupport : ∀ e, ∀ᵐ x ∂switching e, 0 < x)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (htests : ∀ J (i : Fin (N + 1)), CompactBalance.labelBalance F occupation switching i
      (fun x => SmoothCutoff.cutoff J x * certificate F eta cost level i x) = 0) :
    OccupationGap.objective occupation switching
      (fun i : Fin (N + 1) => reward eta (level i)) cost ≤ PairCost.meanReward eta (level 0) :=
  objective_le_anchor occupation hmarginal switching
    (fun e => (hsupport e).mono fun _ hx => hx.le) hF heta horder hpremium hcost
    (summed_balance_of_cutoff_tests occupation hmarginal switching hsupport hF heta
      horder hpremium hcost htests)

end Switching.CutoffOccupation
end
