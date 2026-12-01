import ItoPort.CIRFeller
import ItoPort.CesaroInvariance

/-!
# Genuine expected finite-horizon averages of a positive CIR solution

The constructed solution's measurability and all-path continuity give bounded
test integrability, continuous time marginals, and the exact signed Fubini
identity. These are the analytic inputs needed to turn an actual regenerative
reward limit into the Cesàro mean used by the invariance argument.
-/

noncomputable section
namespace ItoPort.CIRExpectedAverages
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {hBm : ∀ t, Measurable (B t)}
    {F x : ℝ} (S : CIRConstructedProcess.Solution (μ := μ) hBm F x)

def positiveProcess (t : ℝ≥0) (ω : Ω) : CIRFeller.State :=
  ⟨S.process t ω, S.positive t ω⟩

theorem positiveProcess_measurable : Measurable (Function.uncurry (positiveProcess S)) :=
  S.measurable.subtype_mk

theorem positiveProcess_continuous (ω : Ω) : Continuous (fun t => positiveProcess S t ω) :=
  (S.continuous ω).subtype_mk (fun t => S.positive t ω)

def mean (f : CIRFeller.State →ᵇ ℝ) (T : ℝ) : ℝ :=
  ∫ ω, f (positiveProcess S T.toNNReal ω) ∂μ

def marginal (T : ℝ) : Measure CIRFeller.State :=
  μ.map (positiveProcess S T.toNNReal)

instance marginal_isProbabilityMeasure (T : ℝ) : IsProbabilityMeasure (marginal S T) := by
  unfold marginal
  infer_instance

theorem mean_marginal (f : CIRFeller.State →ᵇ ℝ) (T : ℝ) :
    CesaroInvariance.mean (marginal S) f T = mean S f T := by
  exact integral_map ((positiveProcess_measurable S).comp
    (measurable_const.prodMk measurable_id)).aemeasurable
    f.continuous.measurable.aestronglyMeasurable

def reward (f : CIRFeller.State →ᵇ ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t, f (positiveProcess S t ω) ∂timeMeasure_T T

theorem test_integrable (f : CIRFeller.State →ᵇ ℝ) (t : ℝ≥0) :
    Integrable (fun ω => f (positiveProcess S t ω)) μ := by
  apply (integrable_const ‖f‖).mono'
    (f.continuous.measurable.comp ((positiveProcess_measurable S).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  exact ae_of_all _ fun ω => f.norm_coe_le_norm _

theorem mean_norm_le (f : CIRFeller.State →ᵇ ℝ) (T : ℝ) : ‖mean S f T‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ ω, ‖f (positiveProcess S T.toNNReal ω)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, ‖f‖ ∂μ := integral_mono (test_integrable S f _).norm
      (integrable_const _) (fun ω => f.norm_coe_le_norm _)
    _ = ‖f‖ := by simp

theorem mean_continuous (f : CIRFeller.State →ᵇ ℝ) : Continuous (mean S f) := by
  apply continuous_iff_seqContinuous.mpr
  intro u T hu
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    exact (test_integrable S f (u n).toNNReal).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun ω => f.norm_coe_le_norm _
  · apply ae_of_all
    intro ω
    have hc : Continuous (fun r : ℝ => f (positiveProcess S r.toNNReal ω)) :=
      f.continuous.comp ((positiveProcess_continuous S ω).comp (by fun_prop))
    exact hc.continuousAt.tendsto.comp hu

theorem mean_intervalIntegrable (f : CIRFeller.State →ᵇ ℝ) (a b : ℝ) :
    IntervalIntegrable (mean S f) volume a b :=
  (mean_continuous S f).intervalIntegrable a b

theorem test_product_integrable (f : CIRFeller.State →ᵇ ℝ) (T : ℝ≥0) :
    Integrable (fun z : ℝ≥0 × Ω => f (positiveProcess S z.1 z.2))
      ((timeMeasure_T T).prod μ) := by
  apply (integrable_const ‖f‖).mono'
    (f.continuous.measurable.comp (positiveProcess_measurable S)).aestronglyMeasurable
  exact ae_of_all _ fun z => f.norm_coe_le_norm _

theorem reward_integrable (f : CIRFeller.State →ᵇ ℝ) (T : ℝ≥0) :
    Integrable (reward S f T) μ :=
  (test_product_integrable S f T).integral_prod_right

/-- The expected genuine occupation integral equals the integral of the
actual one-time marginals, with both integrability statements proved above. -/
theorem expected_reward_eq (f : CIRFeller.State →ᵇ ℝ) (T : ℝ≥0) :
    (∫ ω, reward S f T ω ∂μ) = ∫ r in 0..(T : ℝ), mean S f r := by
  calc
    _ = ∫ t, ∫ ω, f (positiveProcess S t ω) ∂μ ∂timeMeasure_T T :=
      (integral_integral_swap (test_product_integrable S f T)).symm
    _ = _ := CIRLampertiFunctional.timeIntegral_eq_interval _ T

theorem average_eq_expected_reward (f : CIRFeller.State →ᵇ ℝ) {T : ℝ} (hT : 0 ≤ T) :
    CesaroInvariance.average (mean S f) T = (∫ ω, reward S f T.toNNReal ω ∂μ) / T := by
  rw [expected_reward_eq, Real.coe_toNNReal _ hT]
  rfl

/-- An explicitly intermediate transport lemma: a separately proved actual
reward limit is converted to the exact marginal Cesàro expression. -/
theorem average_tendsto_of_reward (f : CIRFeller.State →ᵇ ℝ) {l : ℝ}
    (hlim : Tendsto (fun T : ℝ => (∫ ω, reward S f T.toNNReal ω ∂μ) / T)
      atTop (𝓝 l)) : Tendsto (CesaroInvariance.average (mean S f)) atTop (𝓝 l) := by
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (average_eq_expected_reward S f hT).symm

end ItoPort.CIRExpectedAverages
