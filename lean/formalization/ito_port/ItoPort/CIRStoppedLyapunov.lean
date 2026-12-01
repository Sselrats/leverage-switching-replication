import ItoPort.CIRLocalization
import ItoPort.CIRPredictable
import MathFin.Foundations.ItoIntegralProcessGeneral

/-!
# Expected stopped Lyapunov control with an actual Itô integral

The drift is the actual finite-horizon time integral of the stopping mask times
the normalized CIR generator of `V(x) = x - log x`, evaluated at the actual
stopped state. Continuity gives its compact positive range; this yields genuine
integrability, and the already proved generator inequality gives the bound `2T`.
The supplied predictable L² Itô integral has integrable, centered terminal value.

The stopped Itô decomposition is an explicit hypothesis. This module neither
proves an Itô formula nor identifies its supplied integrand with the Lyapunov
derivative times the CIR coefficient. The final positivity implication is
conditional on those stopped decompositions for the actual localization family;
it does not construct a CIR solution or assert unconditional CIR positivity.
-/

noncomputable section

namespace ItoPort.CIRStoppedLyapunov

open MeasureTheory Set Filter ProbabilityTheory
open Switching.GammaLyapunov Switching.GeneratorIdentity
open MathFin.ItoIntegralCLM MathFin.ItoIntegralL2 MathFin.ItoIntegralProcessGeneral
open CIRExitTimes CIRPredictable
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

/-- The actual stopped generator, including the stopping-time endpoint. -/
def stoppedGenerator (F a b : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppingMask (exitTime a b X) t ω * generator F lyapunov (stoppedState a b X t ω)

/-- The actual drift integral on the same time measure used for the Itô construction. -/
def driftIntegral (F a b : ℝ) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t, stoppedGenerator F a b X t ω ∂timeMeasure_T T

/-- An explicit compact-range bound; no expectation or drift bound is assumed. -/
theorem generator_abs_le {F a b y : ℝ} (ha : 0 < a) (hy : y ∈ Icc a b) :
    |generator F lyapunov y| ≤ 2 + |b| + |1 - 1 / F| / a := by
  have hypos := ha.trans_le hy.1
  rw [generator_lyapunov hypos]
  have hdiv : |(1 - 1 / F) / y| ≤ |1 - 1 / F| / a := by
    rw [abs_div, abs_of_pos hypos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ha hy.1
  have habs : |y| ≤ |b| := by
    rw [abs_of_pos hypos]
    exact hy.2.trans (le_abs_self b)
  calc
    |2 - y - (1 - 1 / F) / y| ≤ |2 - y| + |(1 - 1 / F) / y| := abs_sub _ _
    _ ≤ (|2| + |y|) + |(1 - 1 / F) / y| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (2 + |b|) + |1 - 1 / F| / a := by gcongr; norm_num

theorem stoppedGenerator_abs_le {F a b : ℝ} (ha : 0 < a)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    |stoppedGenerator F a b X t ω| ≤ 2 + |b| + |1 - 1 / F| / a := by
  unfold stoppedGenerator stoppingMask
  split_ifs
  · simpa only [one_mul] using generator_abs_le ha (stoppedState_mem_Icc hcont (hinit ω) t)
  · simp only [zero_mul, abs_zero]
    positivity

theorem stoppedGenerator_le_two {F a b : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    stoppedGenerator F a b X t ω ≤ 2 := by
  have hp := stoppedState_pos ha hcont (hinit ω) t
  have hg := generator_lyapunov_le_two_sub_state hF hp
  unfold stoppedGenerator stoppingMask
  split_ifs
  · simp only [one_mul]
    linarith
  · norm_num

/-- Adapted continuous paths and the actual exit time imply joint measurability. -/
theorem stoppedGenerator_measurable {F a b : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) :
    Measurable (Function.uncurry (stoppedGenerator F a b X)) := by
  have hs := stronglyMeasurable_uncurry (state_stronglyPredictable
    (stoppedState_stronglyAdapted a b hX hcont) (stoppedState_continuous a b hcont))
  have hm := stronglyMeasurable_uncurry
    (stoppingMask_stronglyPredictable (exitTime_isStoppingTime a b hX hcont))
  have hg : Measurable (fun z : ℝ≥0 × Ω =>
      2 - stoppedState a b X z.1 z.2 - (1 - 1 / F) / stoppedState a b X z.1 z.2) :=
    (measurable_const.sub hs.measurable).sub (measurable_const.div hs.measurable)
  convert hm.measurable.mul hg using 1
  funext z
  exact congrArg (fun y => stoppingMask (exitTime a b X) z.1 z.2 * y)
    (generator_lyapunov (stoppedState_pos ha hcont (hinit z.2) z.1))

/-- Joint integrability follows from the actual compact stopped range. -/
theorem stoppedGenerator_integrable [IsFiniteMeasure μ] {F a b : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    Integrable (Function.uncurry (stoppedGenerator F a b X)) ((timeMeasure_T T).prod μ) := by
  apply (integrable_const (2 + |b| + |1 - 1 / F| / a)).mono'
    (stoppedGenerator_measurable ha hX hcont hinit).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    simpa only [Function.uncurry, Real.norm_eq_abs] using
      stoppedGenerator_abs_le ha hcont hinit z.1 z.2

/-- Every time slice along a sample path is genuinely integrable. -/
theorem stoppedGenerator_time_integrable {F a b : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) (ω : Ω) :
    Integrable (fun t => stoppedGenerator F a b X t ω) (timeMeasure_T T) := by
  apply (integrable_const (2 + |b| + |1 - 1 / F| / a)).mono'
    (((stoppedGenerator_measurable ha hX hcont hinit).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  exact Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs, Function.comp_apply, Function.uncurry, id_eq] using
      stoppedGenerator_abs_le ha hcont hinit t ω

theorem driftIntegral_integrable [IsFiniteMeasure μ] {F a b : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    Integrable (driftIntegral F a b X T) μ :=
  (stoppedGenerator_integrable ha hX hcont hinit T).integral_prod_right

/-- The `2T` estimate is derived by integrating the pointwise generator inequality. -/
theorem driftIntegral_le {F a b : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) (ω : Ω) :
    driftIntegral F a b X T ω ≤ 2 * T := by
  calc
    driftIntegral F a b X T ω ≤ ∫ _, (2 : ℝ) ∂timeMeasure_T T :=
      integral_mono (stoppedGenerator_time_integrable ha hX hcont hinit T ω)
        (integrable_const 2) (fun t => stoppedGenerator_le_two hF ha hcont hinit t ω)
    _ = 2 * T := by
      simp [integral_const, Measure.real_def, timeMeasure_T, timeMeasure_Ioc, mul_comm]

variable [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The actual centered Itô noise discharges the stopped expectation estimate.
The supplied identity is explicitly the remaining stopped Itô-formula hypothesis. -/
theorem expected_lyapunov_le_of_stoppedIto {F a b x : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b)
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hito : ∀ᵐ ω ∂μ, lyapunov (stoppedState a b X T ω) =
      lyapunov x + driftIntegral F a b X T ω + itoIntegralCLM_T hB T hBmeas φ ω) :
    (∫ ω, lyapunov (stoppedState a b X T ω) ∂μ) ≤ lyapunov x + 2 * T := by
  have hd := driftIntegral_integrable (μ := μ) (F := F) ha hX hcont hinit T
  have hn := (Lp.memLp (itoIntegralCLM_T hB T hBmeas φ)).integrable (by norm_num)
  have hc : Integrable (fun ω => lyapunov x + driftIntegral F a b X T ω) μ :=
    (integrable_const (lyapunov x)).add hd
  rw [integral_congr_ae hito, integral_add hc hn,
    integral_add (integrable_const (lyapunov x)) hd, integral_const, probReal_univ, one_smul,
    integral_itoIntegralCLM_T hB T hBmeas φ, add_zero]
  apply add_le_add le_rfl
  calc
    ∫ ω, driftIntegral F a b X T ω ∂μ ≤ ∫ _, (2 * (T : ℝ)) ∂μ :=
      integral_mono hd (integrable_const _) (driftIntegral_le hF ha hX hcont hinit T)
    _ = 2 * T := by simp

/-- Conditional positivity from actual stopped Itô decompositions for every
localization interval and natural-number horizon. No expectation bound is an input. -/
theorem positive_paths_ae_of_stoppedIto {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω = x)
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hito : ∀ m n : ℕ, ∃ φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (m : ℝ≥0) hBmeas),
      ∀ᵐ ω ∂μ,
        lyapunov (stoppedState (CIRLocalization.lower x n) (CIRLocalization.upper x n)
          X (m : ℝ≥0) ω) = lyapunov x +
          driftIntegral F (CIRLocalization.lower x n) (CIRLocalization.upper x n)
            X (m : ℝ≥0) ω + itoIntegralCLM_T hB (m : ℝ≥0) hBmeas φ ω) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, 0 < X T ω := by
  apply CIRLocalization.positive_paths_ae hx hX hcont hinit
  intro m
  refine ⟨lyapunov x + 2 * (m : ℝ), fun n => ?_⟩
  obtain ⟨φ, hφ⟩ := hito m n
  apply expected_lyapunov_le_of_stoppedIto hF (CIRLocalization.lower_pos x n)
    hX hcont (fun ω => ?_) hB (m : ℝ≥0) hBmeas φ hφ
  rw [hinit ω]
  exact ⟨(CIRLocalization.initial_mem_interval hx n).1.le,
    (CIRLocalization.initial_mem_interval hx n).2.le⟩

end ItoPort.CIRStoppedLyapunov

end
