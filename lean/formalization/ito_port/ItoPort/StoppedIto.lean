import ItoPort.FiniteStopping
import ItoPort.StoppingApproximation
import ItoPort.StoppedIntegrandLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Random stopping of the actual continuous Itô integral

For every bounded stopping time of the raw Brownian natural filtration, the
continuous Itô representative evaluated at that time equals the actual Itô
integral of the stopped predictable L² input. Finite dyadic stopping times,
square dominated convergence, and uniqueness of convergence in measure prove
the identity. Integrability and zero expectation are consequences, not inputs.

This does not assert the identity for a larger filtration. In particular,
product-a.e. predictable representatives alone do not identify evaluation of
an arbitrary process at a random time.
-/

noncomputable section

namespace ItoPort.StoppedIto

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open StoppedIntegrandLimit
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}

theorem finite_stoppedIntegrand_eq_stopLp (T : ℝ≥0) (K : Finset ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hK : ∀ ω, τ ω ∈ K) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    FiniteStopping.stoppedIntegrand T K hBmeas hτ φ = stopLp T hBmeas τ hτ φ := by
  apply Lp.ext
  exact (FiniteStopping.stoppedIntegrand_coe T K hBmeas hτ hK φ).trans
    (coeFn_stopLp T hBmeas τ hτ φ).symm

variable [IsProbabilityMeasure μ]

/-- The actual bounded random-stopping identity for the continuous representative. -/
theorem integral_stopLp (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ ω, τ ω ≤ T) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (stopLp T hBmeas τ hτ φ)) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ (τ ω) ω := by
  let τn := StoppingApproximation.approx T τ
  have hτn (n : ℕ) : IsStoppingTime (natFiltration hBmeas)
      (fun ω => (τn n ω : WithTop ℝ≥0)) :=
    StoppingApproximation.approx_isStoppingTime (natFiltration hBmeas) T hτ n
  let J (n : ℕ) := itoIntegralCLM_T hB T hBmeas (stopLp T hBmeas (τn n) (hτn n) φ)
  have he (n : ℕ) : ⇑(J n) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ (τn n ω) ω := by
    have h := FiniteStopping.integral_stoppedIntegrand_continuousMod hB T
      (StoppingApproximation.grid T n) hBmeas hBcont (hτn n)
      (StoppingApproximation.approx_mem_grid T τ hτT n)
      (fun _ hu => (StoppingApproximation.grid_mem_Icc T n hu).2) φ
    rwa [finite_stoppedIntegrand_eq_stopLp T (StoppingApproximation.grid T n)
      hBmeas (hτn n) (StoppingApproximation.approx_mem_grid T τ hτT n) φ] at h
  have hLp := tendsto_itoIntegral_stopLp hB T hBmeas τ τn hτ hτn φ
    (StoppingApproximation.le_approx T τ hτT) (StoppingApproximation.approx_tendsto T τ hτT)
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n => J n ω) atTop
      (𝓝 (itoContinuousMod T hBmeas φ (τ ω) ω)) := by
    filter_upwards [ae_all_iff.mpr he,
      itoContinuousMod_continuousOn hB T hBmeas hBcont φ] with ω he hcont
    have ht : Tendsto (fun n => τn n ω) atTop (𝓝[Icc 0 T] (τ ω)) :=
      tendsto_nhdsWithin_iff.mpr ⟨StoppingApproximation.approx_tendsto T τ hτT ω,
        Eventually.of_forall fun n => ⟨bot_le, StoppingApproximation.approx_le T τ n ω⟩⟩
    have hc := (hcont (τ ω) ⟨bot_le, hτT ω⟩).tendsto.comp ht
    exact hc.congr (fun n => (he n).symm)
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hLp)
    (tendstoInMeasure_of_tendsto_ae (fun n => Lp.aestronglyMeasurable (J n)) hae)

theorem stopped_memLp (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ ω, τ ω ≤ T) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    MemLp (fun ω => itoContinuousMod T hBmeas φ (τ ω) ω) 2 μ :=
  (Lp.memLp _).ae_eq (integral_stopLp hB T hBmeas hBcont hτ hτT φ)

theorem stopped_integrable_centered (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ ω, τ ω ≤ T) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Integrable (fun ω => itoContinuousMod T hBmeas φ (τ ω) ω) μ ∧
      (∫ ω, itoContinuousMod T hBmeas φ (τ ω) ω ∂μ) = 0 := by
  refine ⟨(stopped_memLp hB T hBmeas hBcont hτ hτT φ).integrable (by norm_num), ?_⟩
  rw [← integral_congr_ae (integral_stopLp hB T hBmeas hBcont hτ hτT φ)]
  exact integral_itoIntegralCLM_T hB T hBmeas _

/-- A possibly infinite exit time can always be stopped at a finite horizon. -/
theorem integral_stopLp_cap (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (natFiltration hBmeas) σ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (stopLp T hBmeas (StoppingApproximation.cap T σ)
      (StoppingApproximation.cap_isStoppingTime (natFiltration hBmeas) T hσ) φ)) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ (StoppingApproximation.cap T σ ω) ω :=
  integral_stopLp hB T hBmeas hBcont
    (StoppingApproximation.cap_isStoppingTime (natFiltration hBmeas) T hσ)
    (StoppingApproximation.cap_le T σ) φ

end ItoPort.StoppedIto
