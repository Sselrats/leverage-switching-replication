import ItoPort.PredictableAugmentation
import ItoPort.StoppedIntegrandLimit

/-!
# Actual raw L² classes of augmented stopped integrands

An input `φ` is already a raw predictable finite-horizon L² class. A stopping
time for the measurable-null-augmented natural filtration supplies an augmented
predictable mask. Its product with `φ` is converted by `rawClass` into an actual
raw predictable L² input. The representative identity holds for the ordinary
product measure. Square dominated convergence on that product measure proves
convergence for finite stopping times approaching from above.

This uses exactly `augFiltration` from the port, not arbitrary usual augmentation.
The integral remains the original raw Itô CLM. Identification with its continuous
representative evaluated at a random stopping time is a separate theorem.
-/

noncomputable section

namespace ItoPort.AugmentedStoppedIntegrand

open MeasureTheory ProbabilityTheory Filter
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open StoppedIntegrandLimit PredictableAugmentation
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- Enlarging each filtration time enlarges the predictable σ-algebra. -/
theorem raw_predictable_le_aug (hBmeas : ∀ t, Measurable (B t)) :
    (natFiltration hBmeas).predictable ≤ (augFiltration (μ := μ) hBmeas).predictable := by
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    exact measurableSet_predictable_singleton_bot_prod (𝓕 := augFiltration (μ := μ) hBmeas)
      ((le_sup_left : natFiltration hBmeas 0 ≤
        natFiltration hBmeas 0 ⊔ MathFin.ItoLocalMartingale.nullsAlg mΩ μ) A hA)
  · intro t A hA
    exact measurableSet_predictable_Ioi_prod (𝓕 := augFiltration (μ := μ) hBmeas)
      ((le_sup_left : natFiltration hBmeas t ≤
        natFiltration hBmeas t ⊔ MathFin.ItoLocalMartingale.nullsAlg mΩ μ) A hA)

/-- A raw L² representative also has finite energy for the ordinary product measure. -/
theorem rawLp_memLp_prod (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    MemLp (⇑φ) 2 ((timeMeasure_T T).prod μ) :=
  memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod (Lp.memLp φ)

/-- The actual masked representative is augmented-predictable. -/
theorem masked_stronglyMeasurable (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable]
      (fun z => mask τ z * φ z) := by
  have hm : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] (mask τ) :=
    CIRPredictable.stoppingMask_stronglyPredictable hτ
  exact hm.mul ((Lp.stronglyMeasurable φ).mono (raw_predictable_le_aug hBmeas))

/-- Multiplication by the actual zero-one mask preserves product L² integrability. -/
theorem masked_memLp_prod (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    MemLp (fun z => mask τ z * φ z) 2 ((timeMeasure_T T).prod μ) := by
  apply (rawLp_memLp_prod T hBmeas φ).mono
    ((masked_stronglyMeasurable T hBmeas τ hτ φ).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mask_abs_le_one τ z)

variable [IsFiniteMeasure μ]

/-- The actual raw predictable L² input for an augmented stopping time. -/
def augStopLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  rawClass T hBmeas (masked_stronglyMeasurable T hBmeas τ hτ φ)
    (masked_memLp_prod T hBmeas τ hτ φ)

/-- The equality is ordinary product-a.e.; it is not merely a trimmed integral identity. -/
theorem coeFn_augStopLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(augStopLp T hBmeas τ hτ φ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => mask τ z * φ z :=
  rawClass_ae_eq T hBmeas (masked_stronglyMeasurable T hBmeas τ hτ φ)
    (masked_memLp_prod T hBmeas τ hτ φ)

/-- The construction retains the actual product-measure L² energy. -/
theorem augStopLp_norm (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖augStopLp T hBmeas τ hτ φ‖ =
      (eLpNorm (fun z => mask τ z * φ z) 2 ((timeMeasure_T T).prod μ)).toReal :=
  rawClass_norm T hBmeas (masked_stronglyMeasurable T hBmeas τ hτ φ)
    (masked_memLp_prod T hBmeas τ hτ φ)

/-- On raw stopping times the augmented construction is exactly the raw masked class. -/
theorem augStopLp_eq_stopLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hraw : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    augStopLp T hBmeas τ hτ φ = stopLp T hBmeas τ hraw φ := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  have hr : (stopLp T hBmeas τ hraw φ : ℝ≥0 × Ω → ℝ)
      =ᵐ[(timeMeasure_T T).prod μ] fun z => mask τ z * φ z :=
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (coeFn_stopLp T hBmeas τ hraw φ)
  exact (coeFn_augStopLp T hBmeas τ hτ φ).trans hr.symm

/-- Differences have the ordinary product square-integral norm formula. -/
theorem norm_augStopLp_sub_sq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ σ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hσ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (σ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖augStopLp T hBmeas τ hτ φ - augStopLp T hBmeas σ hσ φ‖ ^ 2 =
      ∫ z, ((mask τ z - mask σ z) * φ z) ^ 2 ∂(timeMeasure_T T).prod μ := by
  have hmeas : StronglyMeasurable[(natFiltration hBmeas).predictable]
      (fun z => ((augStopLp T hBmeas τ hτ φ - augStopLp T hBmeas σ hσ φ)
        z) ^ 2) :=
    (Lp.stronglyMeasurable (augStopLp T hBmeas τ hτ φ -
      augStopLp T hBmeas σ hσ φ)).pow 2
  have htrim : (∫ z, ((augStopLp T hBmeas τ hτ φ - augStopLp T hBmeas σ hσ φ)
      z) ^ 2 ∂trimMeasure_T (μ := μ) T hBmeas) =
      ∫ z, ((augStopLp T hBmeas τ hτ φ - augStopLp T hBmeas σ hσ φ)
        z) ^ 2 ∂(timeMeasure_T T).prod μ :=
    (integral_trim (natFiltration hBmeas).predictable_le_prod hmeas).symm
  rw [lp_two_norm_sq, htrim]
  apply integral_congr_ae
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (Lp.coeFn_sub (augStopLp T hBmeas τ hτ φ) (augStopLp T hBmeas σ hσ φ)),
    coeFn_augStopLp T hBmeas τ hτ φ, coeFn_augStopLp T hBmeas σ hσ φ]
      with z hsub hτz hσz
  rw [hsub, Pi.sub_apply, hτz, hσz]
  ring

/-- Product-measure DCT proves convergence of actual raw classes from augmented masks. -/
theorem tendsto_augStopLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0) (τn : ℕ → Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτn : ∀ n, IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τn n ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (habove : ∀ n ω, τ ω ≤ τn n ω)
    (hlim : ∀ ω, Tendsto (fun n => τn n ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n => augStopLp T hBmeas (τn n) (hτn n) φ) atTop
      (𝓝 (augStopLp T hBmeas τ hτ φ)) := by
  have hmn (n : ℕ) : StronglyMeasurable (mask (τn n)) :=
    (CIRPredictable.stoppingMask_stronglyPredictable (hτn n)).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod
  have hm : StronglyMeasurable (mask τ) :=
    (CIRPredictable.stoppingMask_stronglyPredictable hτ).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod
  have hφ : StronglyMeasurable (φ : ℝ≥0 × Ω → ℝ) :=
    (Lp.stronglyMeasurable φ).mono (natFiltration hBmeas).predictable_le_prod
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun z => ((mask (τn n) z - mask τ z) * φ z) ^ 2) ((timeMeasure_T T).prod μ) :=
    ((((hmn n).sub hm).mul hφ).pow 2).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      ‖((mask (τn n) z - mask τ z) * φ z) ^ 2‖ ≤ (φ z) ^ 2 := by
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact masked_difference_sq_le (τn n) τ φ z
  have hpoint : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      Tendsto (fun n => ((mask (τn n) z - mask τ z) * φ z) ^ 2) atTop (𝓝 0) := by
    filter_upwards with z
    simpa using (((tendsto_mask habove hlim z).sub
      (tendsto_const_nhds (x := mask τ z))).mul
        (tendsto_const_nhds (x := φ z))).pow 2
  have hsq : Tendsto (fun n => ∫ z, ((mask (τn n) z - mask τ z) * φ z) ^ 2
      ∂(timeMeasure_T T).prod μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun z => (φ z) ^ 2)
      hmeas (rawLp_memLp_prod T hBmeas φ).integrable_sq hbound hpoint
  have hn : Tendsto (fun n =>
      ‖augStopLp T hBmeas (τn n) (hτn n) φ - augStopLp T hBmeas τ hτ φ‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [norm_augStopLp_sub_sq] using hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hn

/-- The original raw Itô CLM converges on these actual augmented stopped inputs. -/
theorem tendsto_itoIntegral_augStopLp [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0) (τn : ℕ → Ω → ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτn : ∀ n, IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (τn n ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (habove : ∀ n ω, τ ω ≤ τn n ω)
    (hlim : ∀ ω, Tendsto (fun n => τn n ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n => itoIntegralCLM_T hB T hBmeas
      (augStopLp T hBmeas (τn n) (hτn n) φ)) atTop
      (𝓝 (itoIntegralCLM_T hB T hBmeas (augStopLp T hBmeas τ hτ φ))) :=
  ((itoIntegralCLM_T hB T hBmeas).continuous.tendsto _).comp
    (tendsto_augStopLp T hBmeas τ τn hτ hτn φ habove hlim)

end ItoPort.AugmentedStoppedIntegrand
