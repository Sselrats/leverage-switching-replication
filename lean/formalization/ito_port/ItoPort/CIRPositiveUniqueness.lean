import ItoPort.CIRConstructedProcess
import ItoPort.ClippedCompatibility

/-!
# Pathwise uniqueness of positive CIR solutions in the actual Itô class

The input consists only of continuous adapted positive paths, their common
initial value, and an actual finite-horizon raw L² diffusion class with its
coefficient identity and common-event equation. No moment formula, uniform
moment bound, uniqueness, or nonexplosion conclusion is assumed.

The common-exit argument is adapted from the internal audited
`ClippedStoppedEnergy` and `ClippedCompatibility` modules. Compact stopping
provides the L² estimates; positive continuous paths remove localization.
This concerns the existing Brownian-augmentation Itô class, not a new general
locally-L² semimartingale framework.
-/

noncomputable section
namespace ItoPort.CIRPositiveUniqueness

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open CIRLocalCoefficients ClippedCoefficientComparison
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- Minimal positive CIR data in the existing finite-horizon raw Itô spaces.
In particular, no expectation or square-moment hypothesis is a field. -/
structure Solution (hBmeas : ∀ t, Measurable (B t)) (F x₀ : ℝ) where
  process : ℝ≥0 → Ω → ℝ
  continuous : ∀ ω, Continuous (fun t => process t ω)
  adapted : StronglyAdapted (augFiltration (μ := μ) hBmeas) process
  initial : ∀ ω, process 0 ω = x₀
  positive : ∀ t ω, 0 < process t ω
  diffusionClass : ∀ T, Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)
  diffusionClass_coe : ∀ T,
    ⇑(diffusionClass T) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => diffusion F (process z.1 z.2)
  equation : ∀ T, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
    process t ω = x₀ + (∫ s, drift (process s ω) ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas (diffusionClass T) t ω

namespace Solution
variable {hBmeas : ∀ t, Measurable (B t)} {F x₀ : ℝ}
  (S : Solution (μ := μ) hBmeas F x₀)

theorem stronglyMeasurable : StronglyMeasurable (Function.uncurry S.process) :=
  (CIRPredictable.state_stronglyPredictable S.adapted S.continuous).mono
    (augFiltration (μ := μ) hBmeas).predictable_le_prod

theorem drift_integrable (t : ℝ≥0) (ω : Ω) :
    Integrable (fun s => drift (S.process s ω)) (timeMeasure_T t) :=
  (drift_lipschitz.continuous.comp (S.continuous ω)).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem equation_at_cap (T t : ℝ≥0) (ht : t ≤ T) (ρ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂μ, S.process (StoppingApproximation.cap t ρ ω) ω = x₀ +
      (∫ s, CIRPredictable.stoppingMask ρ s ω * drift (S.process s ω)
        ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas (S.diffusionClass T) (StoppingApproximation.cap t ρ ω) ω := by
  apply StoppedDrift.ae_equation_at_cap t x₀ ρ S.process
    (fun s ω => itoContinuousMod T hBmeas (S.diffusionClass T) s ω) drift
  · exact ae_of_all μ (S.drift_integrable t)
  · filter_upwards [S.equation T] with ω hω s hs
    simpa only [timeMeasure_T] using hω s (hs.trans ht)

end Solution

variable {T : ℝ≥0} {hBmeas : ∀ t, Measurable (B t)} {F x₀ : ℝ}
  (a b : ℝ) (S R : Solution (μ := μ) hBmeas F x₀)

local notation "ρ" => commonExit a b S.process R.process

def difference (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppedProcess S.process ρ t ω - stoppedProcess R.process ρ t ω

def energy (t : ℝ≥0) : ℝ := ∫ ω, (difference a b S R t ω) ^ 2 ∂μ

theorem commonExit_stopping :
    IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ :=
  commonExit_isStoppingTime a b S.adapted R.adapted S.continuous R.continuous

theorem difference_continuous (ω : Ω) : Continuous (fun t => difference a b S R t ω) :=
  (ClippedStoppedEnergy.stoppedProcess_continuous S.continuous ρ ω).sub
    (ClippedStoppedEnergy.stoppedProcess_continuous R.continuous ρ ω)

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
    (drift (S.process s ω) - drift (R.process s ω))

def diffusionDifference (s : ℝ≥0) (ω : Ω) : ℝ :=
  CIRPredictable.stoppingMask ρ s ω *
    (diffusion F (S.process s ω) -
      diffusion F (R.process s ω))

theorem driftDifference_stronglyMeasurable :
    StronglyMeasurable (Function.uncurry (driftDifference a b S R)) := by
  exact ((CIRPredictable.stoppingMask_stronglyPredictable
    (commonExit_stopping a b S R)).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod).mul
    ((drift_lipschitz.continuous.comp_stronglyMeasurable S.stronglyMeasurable).sub
      (drift_lipschitz.continuous.comp_stronglyMeasurable R.stronglyMeasurable))

theorem diffusionDifference_stronglyMeasurable :
    StronglyMeasurable (Function.uncurry (diffusionDifference a b S R)) := by
  have hc : Continuous (diffusion F) :=
    Real.continuous_sqrt.comp ((continuous_id.const_mul 2).div_const F)
  exact ((CIRPredictable.stoppingMask_stronglyPredictable
    (commonExit_stopping a b S R)).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod).mul
    ((hc.comp_stronglyMeasurable S.stronglyMeasurable).sub
      (hc.comp_stronglyMeasurable R.stronglyMeasurable))

section Bounds

variable (hx : x₀ ∈ Icc a b)

include hx

omit hx in
theorem driftDifference_abs_le (s : ℝ≥0) (ω : Ω) :
    |driftDifference a b S R s ω| ≤ |difference a b S R s ω| := by
  by_cases hs : (s : WithTop ℝ≥0) ≤ ρ ω
  · simp only [driftDifference, CIRPredictable.stoppingMask, hs, ite_true, one_mul,
      difference, stoppedProcess_eq_before hs]
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      drift_lipschitz.dist_le_mul (S.process s ω) (R.process s ω)
  · simp only [driftDifference, CIRPredictable.stoppingMask, hs, ite_false,
      zero_mul, abs_zero]
    exact abs_nonneg _

theorem driftDifference_memLp (t : ℝ≥0) :
    MemLp (Function.uncurry (driftDifference a b S R)) 2 ((timeMeasure_T t).prod μ) := by
  apply (difference_memLp a b S R hx t).mono
    (driftDifference_stronglyMeasurable a b S R).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    change |driftDifference a b S R z.1 z.2| ≤ |difference a b S R z.1 z.2|
    exact driftDifference_abs_le a b S R z.1 z.2

theorem driftDifference_energy_le (t : ℝ≥0) :
    (∫ z, (driftDifference a b S R z.1 z.2) ^ 2 ∂(timeMeasure_T t).prod μ) ≤
      ∫ s, energy a b S R s ∂timeMeasure_T t := by
  change _ ≤ ∫ s, ∫ ω, (Function.uncurry (difference a b S R) (s, ω)) ^ 2
    ∂μ ∂timeMeasure_T t
  rw [← integral_prod _ (difference_memLp a b S R hx t).integrable_sq]
  apply integral_mono_ae
    (driftDifference_memLp a b S R hx t).integrable_sq
    (difference_memLp a b S R hx t).integrable_sq
  exact Eventually.of_forall fun z => by
    change (driftDifference a b S R z.1 z.2) ^ 2 ≤ (difference a b S R z.1 z.2) ^ 2
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr
        (driftDifference_abs_le a b S R z.1 z.2)

theorem diffusionDifference_abs_le (hF : 0 < F) (ha : 0 < a)
    (s : ℝ≥0) (ω : Ω) :
    |diffusionDifference a b S R s ω| ≤
      (diffusionConstant F a : ℝ) * |difference a b S R s ω| := by
  by_cases hs : (s : WithTop ℝ≥0) ≤ ρ ω
  · have hr := state_mem_Icc_until_commonExit S.continuous R.continuous
      (by simpa only [S.initial ω] using hx)
      (by simpa only [R.initial ω] using hx) hs
    simp only [diffusionDifference, CIRPredictable.stoppingMask, hs, ite_true, one_mul,
      difference, stoppedProcess_eq_before hs]
    simpa only [Real.dist_eq] using
      (diffusion_lipschitzOn hF ha).dist_le_mul _ hr.1 _ hr.2
  · simp only [diffusionDifference, CIRPredictable.stoppingMask, hs, ite_false,
      zero_mul, abs_zero]
    positivity

theorem diffusionDifference_memLp (hF : 0 < F) (ha : 0 < a) (t : ℝ≥0) :
    MemLp (Function.uncurry (diffusionDifference a b S R)) 2
      ((timeMeasure_T t).prod μ) := by
  apply (difference_memLp a b S R hx t).of_le_mul
    (diffusionDifference_stronglyMeasurable a b S R).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    change |diffusionDifference a b S R z.1 z.2| ≤
      (diffusionConstant F a : ℝ) * |difference a b S R z.1 z.2|
    exact diffusionDifference_abs_le a b S R hx hF ha z.1 z.2

theorem diffusionDifference_energy_le (hF : 0 < F) (ha : 0 < a) (t : ℝ≥0) :
    (∫ z, (diffusionDifference a b S R z.1 z.2) ^ 2 ∂(timeMeasure_T t).prod μ) ≤
      (diffusionConstant F a : ℝ) ^ 2 * ∫ s, energy a b S R s ∂timeMeasure_T t := by
  change _ ≤ (diffusionConstant F a : ℝ) ^ 2 *
    ∫ s, ∫ ω, (Function.uncurry (difference a b S R) (s, ω)) ^ 2 ∂μ ∂timeMeasure_T t
  rw [← integral_prod _ (difference_memLp a b S R hx t).integrable_sq,
    ← integral_const_mul]
  apply integral_mono_ae
    (diffusionDifference_memLp a b S R hx hF ha t).integrable_sq
    ((difference_memLp a b S R hx t).integrable_sq.const_mul _)
  exact Eventually.of_forall fun z => by
    change (diffusionDifference a b S R z.1 z.2) ^ 2 ≤
      (diffusionConstant F a : ℝ) ^ 2 * (difference a b S R z.1 z.2) ^ 2
    simpa only [sq_abs, mul_pow] using
      (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (NNReal.coe_nonneg _) (abs_nonneg _))).mpr
        (diffusionDifference_abs_le a b S R hx hF ha z.1 z.2)

end Bounds

/-- The two actual continuous Itô processes evaluated at the same capped exit. -/
def noiseDifference (t : ℝ≥0) (ω : Ω) : ℝ :=
  itoContinuousMod T hBmeas (S.diffusionClass T) (StoppingApproximation.cap t ρ ω) ω -
    itoContinuousMod T hBmeas (R.diffusionClass T) (StoppingApproximation.cap t ρ ω) ω

theorem noiseDifference_memLp (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (noiseDifference (T := T) a b S R t) 2 μ :=
  AugmentedStopAlgebra.stopped_sub_memLp hB T hBmeas hBcont
    (StoppingApproximation.cap t ρ)
    (StoppingApproximation.cap_isStoppingTime _ t (commonExit_stopping a b S R))
    (fun ω => (StoppingApproximation.cap_le t ρ ω).trans ht) (S.diffusionClass T) (R.diffusionClass T)

/-- Capping at `t` restricts the actual ordinary-product noise energy to the prefix.
Both coefficient identities are used only in ordinary product measure. -/
theorem masked_diffusion_energy_eq {t : ℝ≥0} (ht : t ≤ T) :
    (∫ z, (StoppedIntegrandLimit.mask (StoppingApproximation.cap t ρ) z *
      ((S.diffusionClass T) z - (R.diffusionClass T) z)) ^ 2 ∂(timeMeasure_T T).prod μ) =
        ∫ z, (diffusionDifference a b S R z.1 z.2) ^ 2 ∂(timeMeasure_T t).prod μ := by
  calc
    _ = ∫ z, (HorizonExtension.band t).indicator
        (fun z => (diffusionDifference a b S R z.1 z.2) ^ 2) z
        ∂(timeMeasure_T T).prod μ := by
      have htime : ∀ᵐ s ∂timeMeasure_T T, s ∈ Ioc (0 : ℝ≥0) T :=
        ae_restrict_mem measurableSet_Ioc
      apply integral_congr_ae
      filter_upwards [S.diffusionClass_coe T, R.diffusionClass_coe T,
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
    (∫ ω, (noiseDifference (T := T) a b S R t ω) ^ 2 ∂μ) =
      ∫ z, (diffusionDifference a b S R z.1 z.2) ^ 2 ∂(timeMeasure_T t).prod μ :=
  (AugmentedStopAlgebra.stopped_sub_sq_integral_eq_masked hB T hBmeas hBcont
    (StoppingApproximation.cap t ρ)
    (StoppingApproximation.cap_isStoppingTime _ t (commonExit_stopping a b S R))
    (fun ω => (StoppingApproximation.cap_le t ρ ω).trans ht)
    (S.diffusionClass T) (R.diffusionClass T)).trans (masked_diffusion_energy_eq a b S R ht)

/-- Subtract the two actual solution equations at the same bounded stopping time.
The drift integrals are pathwise integrable before they are subtracted. -/
theorem difference_equation_at {t : ℝ≥0} (ht : t ≤ T) :
    (difference a b S R t) =ᵐ[μ] fun ω =>
      (∫ s, driftDifference a b S R s ω ∂timeMeasure_T t) +
        noiseDifference (T := T) a b S R t ω := by
  filter_upwards [S.equation_at_cap T t ht ρ, R.equation_at_cap T t ht ρ]
    with ω hS hR
  have hd : (∫ s, driftDifference a b S R s ω ∂timeMeasure_T t) =
      (∫ s, CIRPredictable.stoppingMask ρ s ω * drift (S.process s ω)
        ∂timeMeasure_T t) -
      (∫ s, CIRPredictable.stoppingMask ρ s ω * drift (R.process s ω)
        ∂timeMeasure_T t) := by
    simp only [driftDifference, mul_sub]
    exact integral_sub
      (StoppedDrift.integrable_mask t ρ (S.drift_integrable t ω) ω)
      (StoppedDrift.integrable_mask t ρ (R.drift_integrable t ω) ω)
  simp only [difference, ClippedStoppedEnergy.stoppedProcess_eq_cap, hS, hR, hd, noiseDifference]
  ring

/-- Actual common-exit energy inequality for the literal CIR coefficients.
The positive lower endpoint gives the local diffusion Lipschitz constant. -/
theorem energy_le
    (hx : x₀ ∈ Icc a b) (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hF : 0 < F) (ha : 0 < a) {t : ℝ≥0} (ht : t ≤ T) :
    energy a b S R t ≤ 2 * ((T : ℝ) + (diffusionConstant F a : ℝ) ^ 2) *
      ∫ s, energy a b S R s ∂timeMeasure_T t := by
  let D : Ω → ℝ := fun ω => ∫ s, driftDifference a b S R s ω ∂timeMeasure_T t
  let M : Ω → ℝ := noiseDifference (T := T) a b S R t
  have hg := driftDifference_memLp a b S R hx t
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
          (driftDifference_energy_le a b S R hx t) t.2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hE
  have hm : (∫ ω, (M ω) ^ 2 ∂μ) ≤
      (diffusionConstant F a : ℝ) ^ 2 * ∫ s, energy a b S R s ∂timeMeasure_T t := by
    rw [show M = noiseDifference (T := T) a b S R t from rfl,
      noiseDifference_energy_eq a b S R hB hBcont ht]
    exact diffusionDifference_energy_le a b S R hx hF ha t
  nlinarith

/-- The actual common-stopped energy vanishes by the integral Gronwall theorem. -/
theorem stopped_energy_zero (hx : x₀ ∈ Icc a b) (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 0 < F) (ha : 0 < a) :
    ∀ t ≤ T, energy a b S R t = 0 := by
  apply IntegralGronwall.eq_zero_of_integral_le T
    (2 * ((T : ℝ) + (diffusionConstant F a : ℝ) ^ 2))
    (energy a b S R) (energy_integrable a b S R hx T)
  · exact fun t _ => energy_nonneg a b S R t
  · exact fun _ ht => energy_le a b S R hx hB hBcont hF ha ht

/-- One common event of agreement for the stopped paths on a finite horizon. -/
theorem stopped_eq_on_horizon (hx : x₀ ∈ Icc a b) (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 0 < F) (ha : 0 < a) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      stoppedProcess S.process ρ t ω = stoppedProcess R.process ρ t ω := by
  apply ProcessEnergyEquality.eq_on_horizon T
  · exact ae_of_all μ fun ω => (ClippedStoppedEnergy.stoppedProcess_continuous
      S.continuous ρ ω).continuousOn
  · exact ae_of_all μ fun ω => (ClippedStoppedEnergy.stoppedProcess_continuous
      R.continuous ρ ω).continuousOn
  · exact fun t _ => difference_slice_memLp a b S R hx t
  · exact stopped_energy_zero a b S R hx hB hBcont hF ha

/-- Agreement includes the common exit's boundary time. -/
theorem eq_until_commonExit (hx : x₀ ∈ Icc a b) (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 0 < F) (ha : 0 < a) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → (t : WithTop ℝ≥0) ≤ ρ ω →
      S.process t ω = R.process t ω := by
  filter_upwards [stopped_eq_on_horizon a b S R hx hB hBcont hF ha]
    with ω hω t ht hρ
  simpa only [stoppedProcess_eq_before hρ] using hω t ht

/-- Canonical positive compact intervals exhaust every prescribed positive
lower bound and finite upper bound. This assertion is deterministic. -/
theorem exists_interval_contains {x ε M : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, CIRLocalization.lower x n < ε ∧ M < CIRLocalization.upper x n := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (-Real.log ε - Switching.GammaLyapunov.lyapunov x - 1)
      (M / 2 - Switching.GammaLyapunov.lyapunov x - Real.log 2))
  refine ⟨n, ?_, ?_⟩
  · rw [CIRLocalization.lower, ← Real.exp_log hε, Real.exp_lt_exp]
    have h := (le_max_left _ _).trans_lt hn
    linarith
  · dsimp [CIRLocalization.upper]
    have h := (le_max_right _ _).trans_lt hn
    linarith

/-- Every pair of positive continuous paths stays inside some common compact
interval through a fixed horizon. Thus localization is removed pathwise,
without an expected Lyapunov estimate or any moment assumption. -/
theorem common_exits_unbounded (T : ℝ≥0) (ω : Ω) :
    ∃ n : ℕ, (T : WithTop ℝ≥0) < commonExit
      (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n) S.process R.process ω := by
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ≥0) T).Nonempty from ⟨0, le_rfl, bot_le⟩)
    (((S.continuous ω).min (R.continuous ω)).continuousOn)
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ≥0) T).Nonempty from ⟨0, le_rfl, bot_le⟩)
    (((S.continuous ω).max (R.continuous ω)).continuousOn)
  obtain ⟨n, hnlow, hnupper⟩ := exists_interval_contains (x := x₀)
    (M := max (S.process r ω) (R.process r ω))
    (lt_min (S.positive s ω) (R.positive s ω))
  have hS : ∀ t : ℝ≥0, t ≤ T → S.process t ω ∈ Ioo
      (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n) := by
    intro t ht
    exact ⟨(hnlow.trans_le (hmin ⟨bot_le, ht⟩)).trans_le (min_le_left _ _),
      (le_max_left _ _).trans_lt ((hmax ⟨bot_le, ht⟩).trans_lt hnupper)⟩
  have hR : ∀ t : ℝ≥0, t ≤ T → R.process t ω ∈ Ioo
      (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n) := by
    intro t ht
    exact ⟨(hnlow.trans_le (hmin ⟨bot_le, ht⟩)).trans_le (min_le_right _ _),
      (le_max_right _ _).trans_lt ((hmax ⟨bot_le, ht⟩).trans_lt hnupper)⟩
  refine ⟨n, lt_min ?_ ?_⟩
  · apply lt_of_not_ge
    intro hexit
    obtain ⟨t, ht, hboundary⟩ := (CIRExitTimes.exitTime_le_iff S.continuous T ω).mp hexit
    exact (CIRExitTimes.not_mem_boundaryTarget.mpr (hS t ht)) hboundary
  · apply lt_of_not_ge
    intro hexit
    obtain ⟨t, ht, hboundary⟩ := (CIRExitTimes.exitTime_le_iff R.continuous T ω).mp hexit
    exact (CIRExitTimes.not_mem_boundaryTarget.mpr (hR t ht)) hboundary

/-- Positive solutions with the same Brownian driver and initial value are
indistinguishable. Only actual finite-horizon L² integrands are required. -/
theorem indistinguishable (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 0 < F) (hx : 0 < x₀) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, S.process t ω = R.process t ω := by
  have hn : ∀ n m : ℕ, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ (m : ℝ≥0) →
      (t : WithTop ℝ≥0) ≤ commonExit (CIRLocalization.lower x₀ n)
        (CIRLocalization.upper x₀ n) S.process R.process ω →
      S.process t ω = R.process t ω := by
    intro n m
    have hi := CIRLocalization.initial_mem_interval hx n
    exact eq_until_commonExit _ _ S R ⟨hi.1.le, hi.2.le⟩ hB hBcont hF
      (CIRLocalization.lower_pos x₀ n)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hn n))] with ω hω
  intro t
  obtain ⟨n, hn⟩ := common_exits_unbounded S R t ω
  obtain ⟨m, hm⟩ := exists_nat_gt t
  exact hω n m t hm.le hn.le

/-- Forget the moment fields of the stronger constructed-solution interface. -/
def ofConstructed (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x₀) :
    Solution (μ := μ) hBmeas F x₀ where
  process := S.process
  continuous := S.continuous
  adapted := S.adapted
  initial := S.initial
  positive := S.positive
  diffusionClass := S.diffusionClass
  diffusionClass_coe := S.diffusionClass_coe
  equation := S.equation

/-- Any two supplied solutions in the existing constructed-solution interface
have the same paths on one probability-one event. Their moment fields play no role. -/
theorem constructed_indistinguishable
    (S R : CIRConstructedProcess.Solution (μ := μ) hBmeas F x₀)
    (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 0 < F) (hx : 0 < x₀) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, S.process t ω = R.process t ω :=
  indistinguishable (ofConstructed S) (ofConstructed R) hB hBcont hF hx

/-- A supplied positive solution of the same actual raw Itô equation agrees
with the explicitly constructed canonical CIR process. -/
theorem eq_construct (S : Solution (μ := μ) hBmeas F x₀)
    (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 1 < F) (hx : 0 < x₀) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, S.process t ω =
      (CIRConstructedProcess.construct hB hBmeas hBcont F x₀ hF hx).process t ω :=
  indistinguishable S
    (ofConstructed (CIRConstructedProcess.construct hB hBmeas hBcont F x₀ hF hx))
    hB hBcont (by linarith) hx

end ItoPort.CIRPositiveUniqueness
