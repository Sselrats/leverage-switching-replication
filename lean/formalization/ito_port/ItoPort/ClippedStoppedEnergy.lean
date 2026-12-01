import ItoPort.ClippedCoefficientComparison
import ItoPort.FiniteSolutionStopping
import ItoPort.AugmentedStopAlgebra
import ItoPort.SolutionDifferenceEnergy
import ItoPort.HorizonCoefficientGluing

/-!
# Actual difference energy before a common CIR localization exit

Two actual finite-horizon solutions may use different outer clipping intervals.
Stopping both at the first exit from a shared positive inner interval yields
bounded continuous adapted states. Their genuine L² integrability follows from
this literal range, without a moment assumption at random times.

The original solution equations, the proved stopping identity, and the actual
Itô isometry imply a closed integral inequality for the stopped difference.
No stopped equation, noise energy estimate, or uniqueness conclusion is an input.
-/

noncomputable section

namespace ItoPort.ClippedStoppedEnergy

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open CIRLocalCoefficients ClippedCoefficientComparison
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- Stopping at a possibly infinite random time preserves every continuous path.
No stopping-time measurability is needed for this pathwise assertion. -/
theorem stoppedProcess_continuous {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous (fun t => X t ω))
    (ρ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous (fun t => stoppedProcess X ρ t ω) := by
  by_cases ht : ρ ω = ⊤
  · simpa only [stoppedProcess, ht, min_eq_left le_top, WithTop.untopA,
      WithTop.untopD_coe] using hX ω
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ht
    have hc := (hX ω).comp (continuous_id.min (continuous_const (y := s)))
    change Continuous (fun t => X (min t s) ω) at hc
    simpa only [stoppedProcess, ← hs, ← WithTop.coe_min, WithTop.untopA,
      WithTop.untopD_coe] using hc

theorem stoppedProcess_eq_cap {X : ℝ≥0 → Ω → ℝ}
    (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess X ρ t ω = X (StoppingApproximation.cap t ρ ω) ω := by
  simp only [stoppedProcess, StoppingApproximation.cap, min_comm]

variable {T : ℝ≥0} {hBmeas : ∀ t, Measurable (B t)}
  {F l₁ u₁ l₂ u₂ x₀ : ℝ}
  (a b : ℝ)
  (S : FiniteHorizonSolution.Solution (μ := μ) T hBmeas
    (clippedDrift l₁ u₁) (clippedDiffusion F l₁ u₁) x₀)
  (R : FiniteHorizonSolution.Solution (μ := μ) T hBmeas
    (clippedDrift l₂ u₂) (clippedDiffusion F l₂ u₂) x₀)

local notation "ρ" => commonExit a b S.process R.process

def difference (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppedProcess S.process ρ t ω - stoppedProcess R.process ρ t ω

def energy (t : ℝ≥0) : ℝ := ∫ ω, (difference a b S R t ω) ^ 2 ∂μ

theorem commonExit_stopping :
    IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ :=
  commonExit_isStoppingTime a b S.adapted R.adapted S.continuous R.continuous

theorem difference_continuous (ω : Ω) : Continuous (fun t => difference a b S R t ω) :=
  (stoppedProcess_continuous S.continuous ρ ω).sub
    (stoppedProcess_continuous R.continuous ρ ω)

theorem difference_stronglyAdapted :
    StronglyAdapted (augFiltration (μ := μ) hBmeas) (difference a b S R) :=
  (S.adapted.stoppedProcess S.continuous (commonExit_stopping a b S R)).sub
    (R.adapted.stoppedProcess R.continuous (commonExit_stopping a b S R))

theorem difference_stronglyMeasurable :
    StronglyMeasurable (Function.uncurry (difference a b S R)) :=
  ((difference_stronglyAdapted a b S R).isStronglyPredictable_of_leftContinuous
    (fun ω _ => (difference_continuous a b S R ω).continuousAt.continuousWithinAt)).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod

/-- A literal common-exit range bound controls the difference at every time and sample. -/
theorem difference_abs_le (hx : x₀ ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    |difference a b S R t ω| ≤ b - a := by
  have h := stopped_commonExit_mem_Icc (a := a) (b := b) (ω := ω) S.continuous R.continuous
    (by simpa only [S.initial ω] using hx) (by simpa only [R.initial ω] using hx) t
  change |stoppedProcess S.process ρ t ω - stoppedProcess R.process ρ t ω| ≤ b - a
  exact abs_le.mpr ⟨by linarith [h.1.1, h.1.2, h.2.1, h.2.2],
    by linarith [h.1.1, h.1.2, h.2.1, h.2.2]⟩

theorem difference_slice_memLp (hx : x₀ ∈ Icc a b) (t : ℝ≥0) :
    MemLp (difference a b S R t) 2 μ := by
  apply MemLp.of_bound
    (((difference_stronglyAdapted a b S R) t).mono
      ((augFiltration (μ := μ) hBmeas).le t)).aestronglyMeasurable (b - a)
  exact Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs] using difference_abs_le a b S R hx t ω

theorem difference_memLp (hx : x₀ ∈ Icc a b) (t : ℝ≥0) :
    MemLp (Function.uncurry (difference a b S R)) 2 ((timeMeasure_T t).prod μ) := by
  apply MemLp.of_bound (difference_stronglyMeasurable a b S R).aestronglyMeasurable (b - a)
  apply Eventually.of_forall
  intro z
  change |difference a b S R z.1 z.2| ≤ b - a
  exact difference_abs_le a b S R hx z.1 z.2

theorem energy_nonneg (t : ℝ≥0) : 0 ≤ energy a b S R t :=
  integral_nonneg fun _ => sq_nonneg _

theorem energy_integrable (hx : x₀ ∈ Icc a b) (t : ℝ≥0) :
    Integrable (energy a b S R) (timeMeasure_T t) :=
  (difference_memLp a b S R hx t).integrable_sq.integral_prod_left

def driftDifference (s : ℝ≥0) (ω : Ω) : ℝ :=
  CIRPredictable.stoppingMask ρ s ω *
    (clippedDrift l₁ u₁ (S.process s ω) - clippedDrift l₂ u₂ (R.process s ω))

def diffusionDifference (s : ℝ≥0) (ω : Ω) : ℝ :=
  CIRPredictable.stoppingMask ρ s ω *
    (clippedDiffusion F l₁ u₁ (S.process s ω) -
      clippedDiffusion F l₂ u₂ (R.process s ω))

theorem driftDifference_stronglyMeasurable :
    StronglyMeasurable (Function.uncurry (driftDifference a b S R)) := by
  exact ((CIRPredictable.stoppingMask_stronglyPredictable
    (commonExit_stopping a b S R)).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod).mul
    (((clippedDrift_lipschitz l₁ u₁).continuous.comp_stronglyMeasurable
      (SolutionDifferenceEnergy.process_stronglyMeasurable S)).sub
    ((clippedDrift_lipschitz l₂ u₂).continuous.comp_stronglyMeasurable
      (SolutionDifferenceEnergy.process_stronglyMeasurable R)))

theorem diffusionDifference_stronglyMeasurable :
    StronglyMeasurable (Function.uncurry (diffusionDifference a b S R)) := by
  have hc (l u : ℝ) : Continuous (clippedDiffusion F l u) :=
    Real.continuous_sqrt.comp (((clip_lipschitz l u).continuous.const_mul 2).div_const F)
  exact ((CIRPredictable.stoppingMask_stronglyPredictable
    (commonExit_stopping a b S R)).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod).mul
    (((hc l₁ u₁).comp_stronglyMeasurable
      (SolutionDifferenceEnergy.process_stronglyMeasurable S)).sub
    ((hc l₂ u₂).comp_stronglyMeasurable
      (SolutionDifferenceEnergy.process_stronglyMeasurable R)))

section Bounds

variable (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
  (hx : x₀ ∈ Icc a b)

include hl₁a hbu₁ hl₂a hbu₂ hx

theorem driftDifference_abs_le (s : ℝ≥0) (ω : Ω) :
    |driftDifference a b S R s ω| ≤ |difference a b S R s ω| :=
  masked_cross_drift_sub_le hl₁a hbu₁ hl₂a hbu₂ S.continuous R.continuous
    (by simpa only [S.initial ω] using hx) (by simpa only [R.initial ω] using hx)
    (commonExit_le_left a b S.process R.process ω)
    (commonExit_le_right a b S.process R.process ω) s

theorem driftDifference_memLp (t : ℝ≥0) :
    MemLp (Function.uncurry (driftDifference a b S R)) 2 ((timeMeasure_T t).prod μ) := by
  apply (difference_memLp a b S R hx t).mono
    (driftDifference_stronglyMeasurable a b S R).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    change |driftDifference a b S R z.1 z.2| ≤ |difference a b S R z.1 z.2|
    exact driftDifference_abs_le a b S R hl₁a hbu₁ hl₂a hbu₂ hx z.1 z.2

theorem driftDifference_energy_le (t : ℝ≥0) :
    (∫ z, (driftDifference a b S R z.1 z.2) ^ 2 ∂(timeMeasure_T t).prod μ) ≤
      ∫ s, energy a b S R s ∂timeMeasure_T t := by
  change _ ≤ ∫ s, ∫ ω, (Function.uncurry (difference a b S R) (s, ω)) ^ 2
    ∂μ ∂timeMeasure_T t
  rw [← integral_prod _ (difference_memLp a b S R hx t).integrable_sq]
  apply integral_mono_ae
    (driftDifference_memLp a b S R hl₁a hbu₁ hl₂a hbu₂ hx t).integrable_sq
    (difference_memLp a b S R hx t).integrable_sq
  exact Eventually.of_forall fun z => by
    change (driftDifference a b S R z.1 z.2) ^ 2 ≤ (difference a b S R z.1 z.2) ^ 2
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr
        (driftDifference_abs_le a b S R hl₁a hbu₁ hl₂a hbu₂ hx z.1 z.2)

theorem diffusionDifference_abs_le (hF : 0 < F) (ha : 0 < a)
    (s : ℝ≥0) (ω : Ω) :
    |diffusionDifference a b S R s ω| ≤
      (diffusionConstant F a : ℝ) * |difference a b S R s ω| :=
  masked_cross_diffusion_sub_le hF ha hl₁a hbu₁ hl₂a hbu₂ S.continuous R.continuous
    (by simpa only [S.initial ω] using hx) (by simpa only [R.initial ω] using hx)
    (commonExit_le_left a b S.process R.process ω)
    (commonExit_le_right a b S.process R.process ω) s

theorem diffusionDifference_memLp (hF : 0 < F) (ha : 0 < a) (t : ℝ≥0) :
    MemLp (Function.uncurry (diffusionDifference a b S R)) 2
      ((timeMeasure_T t).prod μ) := by
  apply (difference_memLp a b S R hx t).of_le_mul
    (diffusionDifference_stronglyMeasurable a b S R).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    change |diffusionDifference a b S R z.1 z.2| ≤
      (diffusionConstant F a : ℝ) * |difference a b S R z.1 z.2|
    exact diffusionDifference_abs_le a b S R hl₁a hbu₁ hl₂a hbu₂ hx hF ha z.1 z.2

theorem diffusionDifference_energy_le (hF : 0 < F) (ha : 0 < a) (t : ℝ≥0) :
    (∫ z, (diffusionDifference a b S R z.1 z.2) ^ 2 ∂(timeMeasure_T t).prod μ) ≤
      (diffusionConstant F a : ℝ) ^ 2 * ∫ s, energy a b S R s ∂timeMeasure_T t := by
  change _ ≤ (diffusionConstant F a : ℝ) ^ 2 *
    ∫ s, ∫ ω, (Function.uncurry (difference a b S R) (s, ω)) ^ 2 ∂μ ∂timeMeasure_T t
  rw [← integral_prod _ (difference_memLp a b S R hx t).integrable_sq,
    ← integral_const_mul]
  apply integral_mono_ae
    (diffusionDifference_memLp a b S R hl₁a hbu₁ hl₂a hbu₂ hx hF ha t).integrable_sq
    ((difference_memLp a b S R hx t).integrable_sq.const_mul _)
  exact Eventually.of_forall fun z => by
    change (diffusionDifference a b S R z.1 z.2) ^ 2 ≤
      (diffusionConstant F a : ℝ) ^ 2 * (difference a b S R z.1 z.2) ^ 2
    simpa only [sq_abs, mul_pow] using
      (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (NNReal.coe_nonneg _) (abs_nonneg _))).mpr
        (diffusionDifference_abs_le a b S R hl₁a hbu₁ hl₂a hbu₂ hx hF ha z.1 z.2)

end Bounds

/-- The two actual continuous Itô processes evaluated at the same capped exit. -/
def noiseDifference (t : ℝ≥0) (ω : Ω) : ℝ :=
  itoContinuousMod T hBmeas S.diffusion (StoppingApproximation.cap t ρ ω) ω -
    itoContinuousMod T hBmeas R.diffusion (StoppingApproximation.cap t ρ ω) ω

theorem noiseDifference_memLp (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (noiseDifference a b S R t) 2 μ :=
  AugmentedStopAlgebra.stopped_sub_memLp hB T hBmeas hBcont
    (StoppingApproximation.cap t ρ)
    (StoppingApproximation.cap_isStoppingTime _ t (commonExit_stopping a b S R))
    (fun ω => (StoppingApproximation.cap_le t ρ ω).trans ht) S.diffusion R.diffusion

/-- Capping at `t` restricts the actual ordinary-product noise energy to the prefix.
Both coefficient identities are used only in ordinary product measure. -/
theorem masked_diffusion_energy_eq {t : ℝ≥0} (ht : t ≤ T) :
    (∫ z, (StoppedIntegrandLimit.mask (StoppingApproximation.cap t ρ) z *
      (S.diffusion z - R.diffusion z)) ^ 2 ∂(timeMeasure_T T).prod μ) =
        ∫ z, (diffusionDifference a b S R z.1 z.2) ^ 2 ∂(timeMeasure_T t).prod μ := by
  calc
    _ = ∫ z, (HorizonExtension.band t).indicator
        (fun z => (diffusionDifference a b S R z.1 z.2) ^ 2) z
        ∂(timeMeasure_T T).prod μ := by
      have htime : ∀ᵐ s ∂timeMeasure_T T, s ∈ Ioc (0 : ℝ≥0) T :=
        ae_restrict_mem measurableSet_Ioc
      apply integral_congr_ae
      filter_upwards [S.coefficient, R.coefficient,
        Measure.quasiMeasurePreserving_fst.ae htime] with z hS hR hz
      rw [hS, hR]
      have hcap : z.1 ≤ StoppingApproximation.cap t ρ z.2 ↔
          (z.1 : WithTop ℝ≥0) ≤ ρ z.2 ∧ z.1 ≤ t := by
        rw [← WithTop.coe_le_coe, StoppingApproximation.coe_cap, le_min_iff]
        exact and_congr_right fun _ => WithTop.coe_le_coe
      by_cases hst : z.1 ≤ t
      · have hin : z ∈ HorizonExtension.band t := ⟨⟨hz.1, hst⟩, mem_univ _⟩
        rw [indicator_of_mem hin]
        have heq : z.1 ≤ StoppingApproximation.cap t ρ z.2 ↔
            (z.1 : WithTop ℝ≥0) ≤ ρ z.2 := hcap.trans (and_iff_left hst)
        simp only [StoppedIntegrandLimit.mask_eq_if, heq, diffusionDifference,
          CIRPredictable.stoppingMask]
      · have hout : z ∉ HorizonExtension.band t := fun h => hst h.1.2
        have hnot : ¬ z.1 ≤ StoppingApproximation.cap t ρ z.2 :=
          fun h => hst (h.trans (StoppingApproximation.cap_le t ρ z.2))
        simp only [StoppedIntegrandLimit.mask_eq_if, hnot, ite_false,
          indicator_of_notMem hout, zero_mul, zero_pow (by norm_num : 2 ≠ 0)]
    _ = _ := by
      rw [integral_indicator (show MeasurableSet (HorizonExtension.band t) from
        measurableSet_Ioc.prod MeasurableSet.univ),
        HorizonCoefficientGluing.product_restrict_band t T ht]

/-- Exact stopped-noise energy from the actual Itô isometry and the actual coefficient classes. -/
theorem noiseDifference_energy_eq (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, (noiseDifference a b S R t ω) ^ 2 ∂μ) =
      ∫ z, (diffusionDifference a b S R z.1 z.2) ^ 2 ∂(timeMeasure_T t).prod μ :=
  (AugmentedStopAlgebra.stopped_sub_sq_integral_eq_masked hB T hBmeas hBcont
    (StoppingApproximation.cap t ρ)
    (StoppingApproximation.cap_isStoppingTime _ t (commonExit_stopping a b S R))
    (fun ω => (StoppingApproximation.cap_le t ρ ω).trans ht)
    S.diffusion R.diffusion).trans (masked_diffusion_energy_eq a b S R ht)

/-- Subtract the two actual solution equations at the same bounded stopping time.
The drift integrals are pathwise integrable before they are subtracted. -/
theorem difference_equation_at {t : ℝ≥0} (ht : t ≤ T) :
    (difference a b S R t) =ᵐ[μ] fun ω =>
      (∫ s, driftDifference a b S R s ω ∂timeMeasure_T t) +
        noiseDifference a b S R t ω := by
  filter_upwards [
    FiniteSolutionStopping.process_equation_at_cap T hBmeas S
      (clippedDrift_lipschitz l₁ u₁) t ht ρ,
    FiniteSolutionStopping.process_equation_at_cap T hBmeas R
      (clippedDrift_lipschitz l₂ u₂) t ht ρ] with ω hS hR
  have hd : (∫ s, driftDifference a b S R s ω ∂timeMeasure_T t) =
      (∫ s, CIRPredictable.stoppingMask ρ s ω * clippedDrift l₁ u₁ (S.process s ω)
        ∂timeMeasure_T t) -
      (∫ s, CIRPredictable.stoppingMask ρ s ω * clippedDrift l₂ u₂ (R.process s ω)
        ∂timeMeasure_T t) := by
    simp only [driftDifference, mul_sub]
    exact integral_sub
      (FiniteSolutionStopping.masked_drift_integrable T hBmeas S
        (clippedDrift_lipschitz l₁ u₁) t ρ ω)
      (FiniteSolutionStopping.masked_drift_integrable T hBmeas R
        (clippedDrift_lipschitz l₂ u₂) t ρ ω)
  simp only [difference, stoppedProcess_eq_cap, hS, hR, hd, noiseDifference]
  ring

/-- Actual common-exit energy inequality. The only coefficient comparison
assumptions say that both clippings contain the same positive inner interval. -/
theorem energy_le
    (hl₁a : l₁ ≤ a) (hbu₁ : b ≤ u₁) (hl₂a : l₂ ≤ a) (hbu₂ : b ≤ u₂)
    (hx : x₀ ∈ Icc a b) (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hF : 0 < F) (ha : 0 < a) {t : ℝ≥0} (ht : t ≤ T) :
    energy a b S R t ≤ 2 * ((T : ℝ) + (diffusionConstant F a : ℝ) ^ 2) *
      ∫ s, energy a b S R s ∂timeMeasure_T t := by
  let D : Ω → ℝ := fun ω => ∫ s, driftDifference a b S R s ω ∂timeMeasure_T t
  let M : Ω → ℝ := noiseDifference a b S R t
  have hg := driftDifference_memLp a b S R hl₁a hbu₁ hl₂a hbu₂ hx t
  have hmom := SolutionDifferenceEnergy.drift_integral_moments t hg
  have hD : MemLp D 2 μ := hmom.1
  have hM : MemLp M 2 μ := noiseDifference_memLp a b S R hB hBcont ht
  have hsplit : energy a b S R t ≤
      2 * ((∫ ω, (D ω) ^ 2 ∂μ) + ∫ ω, (M ω) ^ 2 ∂μ) := by
    calc
      _ ≤ ∫ ω, 2 * ((D ω) ^ 2 + (M ω) ^ 2) ∂μ := by
        apply integral_mono_ae (difference_slice_memLp a b S R hx t).integrable_sq
          ((hD.integrable_sq.add hM.integrable_sq).const_mul 2)
        filter_upwards [difference_equation_at a b S R ht] with ω hω
        change difference a b S R t ω = D ω + M ω at hω
        change (difference a b S R t ω) ^ 2 ≤ 2 * ((D ω) ^ 2 + (M ω) ^ 2)
        rw [hω]
        nlinarith [sq_nonneg (D ω - M ω)]
      _ = _ := by
        rw [integral_const_mul, integral_add hD.integrable_sq hM.integrable_sq]
  have hE : 0 ≤ ∫ s, energy a b S R s ∂timeMeasure_T t :=
    integral_nonneg (energy_nonneg a b S R)
  have hd : (∫ ω, (D ω) ^ 2 ∂μ) ≤
      (T : ℝ) * ∫ s, energy a b S R s ∂timeMeasure_T t := by
    calc
      _ ≤ (t : ℝ) * ∫ z, (driftDifference a b S R z.1 z.2) ^ 2
          ∂(timeMeasure_T t).prod μ := hmom.2
      _ ≤ (t : ℝ) * ∫ s, energy a b S R s ∂timeMeasure_T t :=
        mul_le_mul_of_nonneg_left
          (driftDifference_energy_le a b S R hl₁a hbu₁ hl₂a hbu₂ hx t) t.2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hE
  have hm : (∫ ω, (M ω) ^ 2 ∂μ) ≤
      (diffusionConstant F a : ℝ) ^ 2 * ∫ s, energy a b S R s ∂timeMeasure_T t := by
    rw [show M = noiseDifference a b S R t from rfl,
      noiseDifference_energy_eq a b S R hB hBcont ht]
    exact diffusionDifference_energy_le a b S R hl₁a hbu₁ hl₂a hbu₂ hx hF ha t
  nlinarith

end ItoPort.ClippedStoppedEnergy
