import ItoPort.AugmentedStoppedIto

/-!
# Linearity and energy contraction at one augmented stopping time

For a fixed stopping time of the port's measurable-null augmented Brownian
filtration, the existing `augStopLp` construction is linear and contractive.
These facts concern two input integrands at the same stopping time. They follow
from the actual ordinary-product-a.e. masked representative and its L² norm;
the augmented mask is not assumed to be raw predictable.

The original Itô CLM isometry gives the exact energy of the difference of two
stopped integrals. For a stopping time bounded by the finite horizon, the proved
stopping identity transfers this result to the actual continuous Itô processes
evaluated at that stopping time. No noise bound or stopping identity is assumed.
The scope remains the specific `augFiltration` and a fixed finite horizon.
-/

noncomputable section

namespace ItoPort.AugmentedStopAlgebra

open MeasureTheory ProbabilityTheory
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open AugmentedStoppedIntegrand StoppedIntegrandLimit
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

section FiniteMeasure

variable [IsFiniteMeasure μ]

/-- Stopping at one fixed augmented stopping time preserves addition of inputs. -/
theorem augStopLp_add (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    augStopLp T hBmeas τ hτ (φ + ψ) =
      augStopLp T hBmeas τ hτ φ + augStopLp T hBmeas τ hτ ψ := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  filter_upwards [coeFn_augStopLp T hBmeas τ hτ (φ + ψ),
    coeFn_augStopLp T hBmeas τ hτ φ, coeFn_augStopLp T hBmeas τ hτ ψ,
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod (Lp.coeFn_add φ ψ),
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (Lp.coeFn_add (augStopLp T hBmeas τ hτ φ) (augStopLp T hBmeas τ hτ ψ))]
      with z hsum hφ hψ hin hout
  rw [hsum, hout, Pi.add_apply, hφ, hψ, hin, Pi.add_apply, mul_add]

/-- Stopping at one fixed augmented stopping time preserves scalar multiplication. -/
theorem augStopLp_smul (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (c : ℝ) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    augStopLp T hBmeas τ hτ (c • φ) = c • augStopLp T hBmeas τ hτ φ := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  filter_upwards [coeFn_augStopLp T hBmeas τ hτ (c • φ),
    coeFn_augStopLp T hBmeas τ hτ φ,
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod (Lp.coeFn_smul c φ),
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (Lp.coeFn_smul c (augStopLp T hBmeas τ hτ φ))] with z hsmul hφ hin hout
  rw [hsmul, hout, Pi.smul_apply, hφ, hin, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

/-- In particular, two inputs may be subtracted before or after stopping. -/
theorem augStopLp_sub (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    augStopLp T hBmeas τ hτ (φ - ψ) =
      augStopLp T hBmeas τ hτ φ - augStopLp T hBmeas τ hτ ψ := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    (augStopLp_add T hBmeas τ hτ φ ((-1 : ℝ) • ψ)).trans
      (congrArg (fun f => augStopLp T hBmeas τ hτ φ + f)
        (augStopLp_smul T hBmeas τ hτ (-1) ψ))

/-- The zero-one mask cannot increase the actual raw L² norm. -/
theorem norm_augStopLp_le (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖augStopLp T hBmeas τ hτ φ‖ ≤ ‖φ‖ := by
  have htrim : eLpNorm φ 2 (trimMeasure_T (μ := μ) T hBmeas) =
      eLpNorm φ 2 ((timeMeasure_T T).prod μ) :=
    eLpNorm_trim _ (Lp.stronglyMeasurable φ)
  rw [augStopLp_norm, Lp.norm_def, htrim]
  apply ENNReal.toReal_mono (rawLp_memLp_prod T hBmeas φ).ne_top
  apply eLpNorm_mono_ae
    ((masked_stronglyMeasurable T hBmeas τ hτ φ).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mask_abs_le_one τ z)

/-- One fixed augmented stopping operator is a contraction on differences. -/
theorem norm_augStopLp_sub_le (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖augStopLp T hBmeas τ hτ φ - augStopLp T hBmeas τ hτ ψ‖ ≤ ‖φ - ψ‖ := by
  rw [← augStopLp_sub]
  exact norm_augStopLp_le T hBmeas τ hτ (φ - ψ)

/-- The single stopped class has exactly the ordinary-product masked energy. -/
theorem norm_augStopLp_sq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖augStopLp T hBmeas τ hτ φ‖ ^ 2 =
      ∫ z, (mask τ z * φ z) ^ 2 ∂(timeMeasure_T T).prod μ := by
  have htrim : (∫ z, (augStopLp T hBmeas τ hτ φ z) ^ 2
      ∂trimMeasure_T (μ := μ) T hBmeas) =
      ∫ z, (augStopLp T hBmeas τ hτ φ z) ^ 2 ∂(timeMeasure_T T).prod μ :=
    (integral_trim (natFiltration hBmeas).predictable_le_prod
      ((Lp.stronglyMeasurable (augStopLp T hBmeas τ hτ φ)).pow 2)).symm
  rw [lp_two_norm_sq, htrim]
  apply integral_congr_ae
  filter_upwards [coeFn_augStopLp T hBmeas τ hτ φ] with z hz
  rw [hz]

end FiniteMeasure

section Brownian

variable [IsProbabilityMeasure μ]

/-- Itô isometry applies to the actual difference of the two stopped classes. -/
theorem itoIntegral_augStopLp_sub_norm_sq (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖itoIntegralCLM_T hB T hBmeas (augStopLp T hBmeas τ hτ φ) -
      itoIntegralCLM_T hB T hBmeas (augStopLp T hBmeas τ hτ ψ)‖ ^ 2 =
        ‖augStopLp T hBmeas τ hτ (φ - ψ)‖ ^ 2 := by
  rw [← map_sub, itoIntegralCLM_T_norm, ← augStopLp_sub]

/-- Stopping cannot enlarge the Itô energy of an input difference. -/
theorem itoIntegral_augStopLp_sub_norm_sq_le (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖itoIntegralCLM_T hB T hBmeas (augStopLp T hBmeas τ hτ φ) -
      itoIntegralCLM_T hB T hBmeas (augStopLp T hBmeas τ hτ ψ)‖ ^ 2 ≤
        ‖φ - ψ‖ ^ 2 := by
  rw [itoIntegral_augStopLp_sub_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_augStopLp_le T hBmeas τ hτ (φ - ψ)) 2

/-- The actual stopped continuous-process difference belongs to L². -/
theorem stopped_sub_memLp (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    MemLp (fun ω => itoContinuousMod T hBmeas φ (τ ω) ω -
      itoContinuousMod T hBmeas ψ (τ ω) ω) 2 μ :=
  (AugmentedStoppedIto.stopped_memLp hB T hBmeas hBcont hτ hτT φ).sub
    (AugmentedStoppedIto.stopped_memLp hB T hBmeas hBcont hτ hτT ψ)

/-- Exact energy identity for two actual continuous Itô processes at the same
bounded augmented stopping time. -/
theorem stopped_sub_sq_integral (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    (∫ ω, (itoContinuousMod T hBmeas φ (τ ω) ω -
      itoContinuousMod T hBmeas ψ (τ ω) ω) ^ 2 ∂μ) =
        ‖augStopLp T hBmeas τ hτ (φ - ψ)‖ ^ 2 := by
  rw [← itoIntegral_augStopLp_sub_norm_sq hB, lp_two_norm_sq]
  apply integral_congr_ae
  filter_upwards [
    AugmentedStoppedIto.integral_augStopLp hB T hBmeas hBcont hτ hτT φ,
    AugmentedStoppedIto.integral_augStopLp hB T hBmeas hBcont hτ hτT ψ,
    Lp.coeFn_sub
      (itoIntegralCLM_T hB T hBmeas (augStopLp T hBmeas τ hτ φ))
      (itoIntegralCLM_T hB T hBmeas (augStopLp T hBmeas τ hτ ψ))]
      with ω hφ hψ hsub
  rw [hsub, Pi.sub_apply, hφ, hψ]

/-- The exact energy can also be written using the ordinary-product masked
representative of the input difference. -/
theorem stopped_sub_sq_integral_eq_masked (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    (∫ ω, (itoContinuousMod T hBmeas φ (τ ω) ω -
      itoContinuousMod T hBmeas ψ (τ ω) ω) ^ 2 ∂μ) =
        ∫ z, (mask τ z * (φ z - ψ z)) ^ 2 ∂(timeMeasure_T T).prod μ := by
  rw [stopped_sub_sq_integral hB T hBmeas hBcont τ hτ hτT, norm_augStopLp_sq]
  apply integral_congr_ae
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (Lp.coeFn_sub φ ψ)] with z hz
  rw [hz, Pi.sub_apply]

/-- The squared L² difference of the actual stopped evaluations is bounded by
the original input-difference energy. -/
theorem stopped_sub_sq_integral_le (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    (∫ ω, (itoContinuousMod T hBmeas φ (τ ω) ω -
      itoContinuousMod T hBmeas ψ (τ ω) ω) ^ 2 ∂μ) ≤ ‖φ - ψ‖ ^ 2 := by
  rw [stopped_sub_sq_integral hB T hBmeas hBcont τ hτ hτT]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_augStopLp_le T hBmeas τ hτ (φ - ψ)) 2

end Brownian

end ItoPort.AugmentedStopAlgebra
