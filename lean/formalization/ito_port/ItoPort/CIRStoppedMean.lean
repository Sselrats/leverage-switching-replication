import ItoPort.CIRMomentBootstrap
import ItoPort.CIRPredictable
import MathFin.Foundations.ItoIntegralProcessGeneral

/-!
# The coarse first moment from an actual compactly stopped state equation

The stopped drift uses the actual exit time, its predictable stopping mask,
and the actual stopped state. Compact positive range supplies integrability
and the pointwise upper bound on this drift. The mean-zero property of the
actual CLM Itô integral then gives `E[X_{T∧τ}] ≤ x + T`.

The stopped state equation itself remains an explicit input, as does its L²
predictable diffusion class. This file proves neither a stopping identity for
stochastic integrals nor an Itô formula, and does not construct a CIR process.
The final theorem uses the existing Fatou localization argument to obtain a
true unstopped first moment without assuming that integrability in advance.
-/

noncomputable section

namespace ItoPort.CIRStoppedMean

open MeasureTheory ProbabilityTheory Filter Set CIRExitTimes CIRLocalization
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoIntegralProcessGeneral
open scoped Topology NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

/-- The actual stopped CIR drift integrand; the endpoint convention is `t ≤ τ`. -/
def driftIntegrand (a b : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  CIRPredictable.stoppingMask (exitTime a b X) t ω * (1 - stoppedState a b X t ω)

/-- Time integration is against the actual finite-horizon Lebesgue measure. -/
def stoppedDrift (a b : ℝ) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t, driftIntegrand a b X t ω ∂timeMeasure_T T

theorem driftIntegrand_stronglyPredictable (a b : ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) :
    IsStronglyPredictable 𝓕 (driftIntegrand a b X) := by
  exact (CIRPredictable.stoppingMask_stronglyPredictable
    (exitTime_isStoppingTime a b hX hcont)).mul
    (stronglyMeasurable_const.sub (CIRPredictable.state_stronglyPredictable
      (stoppedState_stronglyAdapted a b hX hcont) (stoppedState_continuous a b hcont)))

theorem driftIntegrand_stronglyMeasurable (a b : ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) :
    StronglyMeasurable (Function.uncurry (driftIntegrand a b X)) :=
  (driftIntegrand_stronglyPredictable a b hX hcont).mono 𝓕.predictable_le_prod

/-- Positivity of the compact stopped state gives the drift upper bound, without an SDE input. -/
theorem driftIntegrand_le_one {a b : ℝ} (ha : 0 < a)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    driftIntegrand a b X t ω ≤ 1 := by
  have hp := stoppedState_pos ha hcont (hinit ω) t
  unfold driftIntegrand CIRPredictable.stoppingMask
  split_ifs <;> simp only [one_mul, zero_mul] <;> linarith

/-- Compact range gives an absolute bound needed for genuine integrability. -/
theorem abs_driftIntegrand_le {a b : ℝ} (ha : 0 < a)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    |driftIntegrand a b X t ω| ≤ 1 + |b| := by
  have hi := stoppedState_mem_Icc hcont (hinit ω) t
  have hp := ha.trans_le hi.1
  unfold driftIntegrand CIRPredictable.stoppingMask
  split_ifs
  · simp only [one_mul]
    calc |1 - stoppedState a b X t ω| ≤ |(1 : ℝ)| + |stoppedState a b X t ω| := abs_sub _ _
      _ = 1 + stoppedState a b X t ω := by rw [abs_one, abs_of_pos hp]
      _ ≤ 1 + |b| := by linarith [hi.2, le_abs_self b]
  · simp only [zero_mul, abs_zero]
    positivity

theorem driftIntegrand_integrable_prod {a b : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    Integrable (Function.uncurry (driftIntegrand a b X)) ((timeMeasure_T T).prod μ) := by
  apply (integrable_const (1 + |b|)).mono'
    (driftIntegrand_stronglyMeasurable a b hX hcont).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    simpa only [Function.uncurry, Real.norm_eq_abs] using
      abs_driftIntegrand_le ha hcont hinit z.1 z.2

theorem driftIntegrand_integrable_time {a b : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) (ω : Ω) :
    Integrable (fun t => driftIntegrand a b X t ω) (timeMeasure_T T) := by
  have hm : StronglyMeasurable (fun t => driftIntegrand a b X t ω) :=
    (driftIntegrand_stronglyMeasurable a b hX hcont).comp_measurable
      (measurable_id.prodMk measurable_const)
  apply (integrable_const (1 + |b|)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs] using abs_driftIntegrand_le ha hcont hinit t ω

theorem stoppedDrift_integrable {a b : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    Integrable (stoppedDrift a b X T) μ :=
  (driftIntegrand_integrable_prod ha hX hcont hinit T).integral_prod_right

/-- The actual stopped time drift never exceeds the elapsed deterministic horizon. -/
theorem stoppedDrift_le {a b : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) (ω : Ω) :
    stoppedDrift a b X T ω ≤ T := by
  calc stoppedDrift a b X T ω ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂timeMeasure_T T :=
      integral_mono (driftIntegrand_integrable_time ha hX hcont hinit T ω)
        (integrable_const 1) (fun t => driftIntegrand_le_one ha hcont hinit t ω)
    _ = T := by
      simp [integral_const, timeMeasure_T, measureReal_def, timeMeasure_Ioc]

/-- The stopped moment bound follows from the actual CLM noise being centered.
No drift upper bound, stopped integrability, or first-moment formula is assumed. -/
theorem stopped_integrable_and_mean_le {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {a b x : ℝ} (ha : 0 < a) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hdecomp : ∀ᵐ ω ∂μ, stoppedState a b X T ω =
      x + stoppedDrift a b X T ω + itoIntegralCLM_T hB T hBmeas φ ω) :
    Integrable (stoppedState a b X T) μ ∧
      (∫ ω, stoppedState a b X T ω ∂μ) ≤ x + T := by
  refine ⟨CIRMomentBootstrap.stoppedState_integrable ha hX hcont hinit T, ?_⟩
  have hd := stoppedDrift_integrable (μ := μ) ha hX hcont hinit T
  have hn := (Lp.memLp (itoIntegralCLM_T hB T hBmeas φ)).integrable (by norm_num)
  have hc : Integrable (fun ω => x + stoppedDrift a b X T ω) μ :=
    (integrable_const x).add hd
  calc (∫ ω, stoppedState a b X T ω ∂μ) =
        ∫ ω, x + stoppedDrift a b X T ω + itoIntegralCLM_T hB T hBmeas φ ω ∂μ :=
      integral_congr_ae hdecomp
    _ = x + ∫ ω, stoppedDrift a b X T ω ∂μ := by
      rw [integral_add hc hn, integral_add (integrable_const x) hd,
        integral_itoIntegralCLM_T hB T hBmeas]
      simp
    _ ≤ x + T := by
      have hmean : (∫ ω, stoppedDrift a b X T ω ∂μ) ≤ T := by
        calc (∫ ω, stoppedDrift a b X T ω ∂μ) ≤ ∫ _ : Ω, (T : ℝ) ∂μ :=
            integral_mono hd (integrable_const _) (stoppedDrift_le ha hX hcont hinit T)
          _ = T := by simp
      linarith

/-- Combining actual stopped state equations with localization yields a genuine
unstopped first moment by Fatou; it is not an assumed integrability hypothesis. -/
theorem integrable_and_mean_le_of_localized_equations {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {x : ℝ} (hx : 0 < x) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (hinit : ∀ ω, X 0 ω = x)
    (hloc : ∀ᵐ ω ∂μ, ∀ S : ℝ≥0, ∃ n, (S : WithTop ℝ≥0) <
      exitTime (lower x n) (upper x n) X ω) (T : ℝ≥0)
    (φ : ℕ → Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hdecomp : ∀ n, ∀ᵐ ω ∂μ, stoppedState (lower x n) (upper x n) X T ω =
      x + stoppedDrift (lower x n) (upper x n) X T ω +
        itoIntegralCLM_T hB T hBmeas (φ n) ω) :
    Integrable (X T) μ ∧ (∫ ω, X T ω ∂μ) ≤ x + T := by
  apply CIRMomentBootstrap.integrable_and_mean_le_of_stopped hx hX hcont hinit hloc T
  intro n
  have hi : ∀ ω, X 0 ω ∈ Icc (lower x n) (upper x n) := by
    intro ω
    rw [hinit ω]
    exact ⟨(initial_mem_interval hx n).1.le, (initial_mem_interval hx n).2.le⟩
  exact (stopped_integrable_and_mean_le hB hBmeas (lower_pos x n) hX hcont hi T
    (φ n) (hdecomp n)).2

end ItoPort.CIRStoppedMean
