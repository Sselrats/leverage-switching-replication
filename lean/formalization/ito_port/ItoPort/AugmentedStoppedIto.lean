import ItoPort.AugmentedFiniteStopping
import ItoPort.AugmentedStoppedIntegrand
import ItoPort.StoppingApproximation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Bounded stopping after measurable-null augmentation

The actual continuous Itô process can be stopped at a bounded stopping time
of `augFiltration`. The integrand is represented in the original predictable
L² domain, with equality to its mask under the ordinary product measure.
Finite stopping atoms and L² limits establish the identity; no optional
sampling or zero-mean hypothesis for the stopped process is assumed.

The scope is the specific measurable-null augmentation of the Brownian natural
filtration. It is not an arbitrary usual filtration.
-/

noncomputable section

namespace ItoPort.AugmentedStoppedIto

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open AugmentedStoppedIntegrand
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}

theorem integral_augStopLp (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ ω, τ ω ≤ T) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (augStopLp T hBmeas τ hτ φ)) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ (τ ω) ω := by
  let τn := StoppingApproximation.approx T τ
  have hτn (n : ℕ) : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τn n ω : WithTop ℝ≥0)) :=
    StoppingApproximation.approx_isStoppingTime (augFiltration (μ := μ) hBmeas) T hτ n
  let J (n : ℕ) := itoIntegralCLM_T hB T hBmeas (augStopLp T hBmeas (τn n) (hτn n) φ)
  have he (n : ℕ) : ⇑(J n) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ (τn n ω) ω :=
    AugmentedFiniteStopping.integral_augStopLp_continuousMod hB T
      (StoppingApproximation.grid T n) hBmeas hBcont (hτn n)
      (StoppingApproximation.approx_mem_grid T τ hτT n)
      (fun _ hu => (StoppingApproximation.grid_mem_Icc T n hu).2) φ
  have hLp := tendsto_itoIntegral_augStopLp hB T hBmeas τ τn hτ hτn φ
    (StoppingApproximation.le_approx T τ hτT) (StoppingApproximation.approx_tendsto T τ hτT)
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n => J n ω) atTop
      (𝓝 (itoContinuousMod T hBmeas φ (τ ω) ω)) := by
    filter_upwards [ae_all_iff.mpr he,
      itoContinuousMod_continuousOn hB T hBmeas hBcont φ] with ω he hcont
    have ht : Tendsto (fun n => τn n ω) atTop (𝓝[Icc 0 T] (τ ω)) :=
      tendsto_nhdsWithin_iff.mpr ⟨StoppingApproximation.approx_tendsto T τ hτT ω,
        Eventually.of_forall fun n => ⟨bot_le, StoppingApproximation.approx_le T τ n ω⟩⟩
    exact ((hcont (τ ω) ⟨bot_le, hτT ω⟩).tendsto.comp ht).congr (fun n => (he n).symm)
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hLp)
    (tendstoInMeasure_of_tendsto_ae (fun n => Lp.aestronglyMeasurable (J n)) hae)

theorem stopped_memLp (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ ω, τ ω ≤ T) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    MemLp (fun ω => itoContinuousMod T hBmeas φ (τ ω) ω) 2 μ :=
  (Lp.memLp _).ae_eq (integral_augStopLp hB T hBmeas hBcont hτ hτT φ)

theorem stopped_integrable_centered (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ ω, τ ω ≤ T) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Integrable (fun ω => itoContinuousMod T hBmeas φ (τ ω) ω) μ ∧
      (∫ ω, itoContinuousMod T hBmeas φ (τ ω) ω ∂μ) = 0 := by
  refine ⟨(stopped_memLp hB T hBmeas hBcont hτ hτT φ).integrable (by norm_num), ?_⟩
  rw [← integral_congr_ae (integral_augStopLp hB T hBmeas hBcont hτ hτT φ)]
  exact integral_itoIntegralCLM_T hB T hBmeas _

theorem integral_augStopLp_cap (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (augFiltration (μ := μ) hBmeas) σ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (augStopLp T hBmeas (StoppingApproximation.cap T σ)
      (StoppingApproximation.cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hσ) φ)) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ (StoppingApproximation.cap T σ ω) ω :=
  integral_augStopLp hB T hBmeas hBcont
    (StoppingApproximation.cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hσ)
    (StoppingApproximation.cap_le T σ) φ

end ItoPort.AugmentedStoppedIto
