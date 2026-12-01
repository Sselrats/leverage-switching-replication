import ItoPort.FiniteHorizonSolution
import ItoPort.CIRIntegrandL2
import ItoPort.HorizonExtension

/-!
# Genuine energy estimates for differences of finite-horizon solutions

Slice and product integrability are derived from the actual solution records.
The estimates below use Lebesgue drift integrals and the actual L² Itô operator;
no uniqueness statement or desired stochastic energy estimate is an assumption.
-/

noncomputable section

namespace ItoPort.SolutionDifferenceEnergy

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {hBmeas : ∀ t, Measurable (B t)} {b σ : ℝ → ℝ} {x₀ : ℝ}

abbrev Solution := FiniteHorizonSolution.Solution (μ := μ) T hBmeas b σ x₀

/-- Continuous adaptation supplies ordinary joint strong measurability. -/
theorem process_stronglyMeasurable (S : Solution (μ := μ) (T := T) (hBmeas := hBmeas)
    (b := b) (σ := σ) (x₀ := x₀)) : StronglyMeasurable (Function.uncurry S.process) :=
  (S.adapted.isStronglyPredictable_of_leftContinuous
    (fun ω _ => (S.continuous ω).continuousAt.continuousWithinAt)).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod

/-- The record's genuine uniform slice moments imply product L² membership
on every finite interval, including after the recorded horizon. -/
theorem process_memLp (S : Solution (μ := μ) (T := T) (hBmeas := hBmeas)
    (b := b) (σ := σ) (x₀ := x₀)) (t : ℝ≥0) :
    MemLp (Function.uncurry S.process) 2 ((timeMeasure_T t).prod μ) := by
  have hm := process_stronglyMeasurable S
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply CIRIntegrandL2.integrable_prod_of_integral_bound (hm.pow 2).measurable
    (Eventually.of_forall fun _ => sq_nonneg _)
  · exact Eventually.of_forall fun s => (S.moments s).1.integrable_sq
  · exact Eventually.of_forall fun s => (S.moments s).2

variable (S R : Solution (μ := μ) (T := T) (hBmeas := hBmeas) (b := b) (σ := σ) (x₀ := x₀))

/-- The actual difference has genuine square-integrable time slices. -/
theorem difference_slice_memLp (t : ℝ≥0) :
    MemLp (fun ω => S.process t ω - R.process t ω) 2 μ :=
  (S.moments t).1.sub (R.moments t).1

/-- The actual difference has genuine product L² membership. -/
theorem difference_memLp (t : ℝ≥0) :
    MemLp (fun z : ℝ≥0 × Ω => S.process z.1 z.2 - R.process z.1 z.2) 2
      ((timeMeasure_T t).prod μ) :=
  (process_memLp S t).sub (process_memLp R t)

/-- The time-dependent second moment is genuinely integrable. -/
theorem energy_integrable (t : ℝ≥0) :
    Integrable (fun s => ∫ ω, (S.process s ω - R.process s ω) ^ 2 ∂μ)
      (timeMeasure_T t) :=
  (difference_memLp S R t).integrable_sq.integral_prod_left

/-- A Lipschitz coefficient difference inherits product L² membership. -/
theorem coefficient_difference_memLp {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ≥0) :
    MemLp (fun z : ℝ≥0 × Ω => f (S.process z.1 z.2) - f (R.process z.1 z.2))
      2 ((timeMeasure_T t).prod μ) := by
  apply (difference_memLp S R t).of_le_mul
  · exact (hf.continuous.comp_aestronglyMeasurable
      (process_memLp S t).aestronglyMeasurable).sub
      (hf.continuous.comp_aestronglyMeasurable (process_memLp R t).aestronglyMeasurable)
  · exact Eventually.of_forall fun z => hf.norm_sub_le _ _

/-- Squared Lipschitz control in the exact ordinary product measure. -/
theorem coefficient_difference_energy_le {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ≥0) :
    (∫ z : ℝ≥0 × Ω, (f (S.process z.1 z.2) - f (R.process z.1 z.2)) ^ 2
      ∂((timeMeasure_T t).prod μ)) ≤ (L : ℝ) ^ 2 *
        ∫ s, ∫ ω, (S.process s ω - R.process s ω) ^ 2 ∂μ ∂timeMeasure_T t := by
  rw [← integral_prod _ (difference_memLp S R t).integrable_sq, ← integral_const_mul]
  refine integral_mono_ae (coefficient_difference_memLp S R hf t).integrable_sq
    ((difference_memLp S R t).integrable_sq.const_mul _) ?_
  filter_upwards with z
  have h := pow_le_pow_left₀ (norm_nonneg _) (hf.norm_sub_le
    (S.process z.1 z.2) (R.process z.1 z.2)) 2
  simpa only [mul_pow, Real.norm_eq_abs, sq_abs] using h

/-- Cauchy–Schwarz and Fubini give a fixed-time drift energy estimate
from genuine product L² membership. -/
theorem drift_integral_moments {g : ℝ≥0 × Ω → ℝ} (t : ℝ≥0)
    (hg : MemLp g 2 ((timeMeasure_T t).prod μ)) :
    MemLp (fun ω => ∫ s, g (s, ω) ∂timeMeasure_T t) 2 μ ∧
    (∫ ω, (∫ s, g (s, ω) ∂timeMeasure_T t) ^ 2 ∂μ) ≤
      (t : ℝ) * ∫ z, (g z) ^ 2 ∂((timeMeasure_T t).prod μ) := by
  have hslices : ∀ᵐ ω ∂μ, MemLp (fun s => g (s, ω)) 2 (timeMeasure_T t) := by
    filter_upwards [hg.aestronglyMeasurable.prodMk_right, hg.integrable_sq.prod_left_ae]
      with ω hm hi
    exact (memLp_two_iff_integrable_sq hm).mpr hi
  have hbound : ∀ᵐ ω ∂μ, (∫ s, g (s, ω) ∂timeMeasure_T t) ^ 2 ≤
      (t : ℝ) * ∫ s, (g (s, ω)) ^ 2 ∂timeMeasure_T t := by
    filter_upwards [hslices] with ω hω
    have h := sq_integral_le_measureReal_mul hω
    simpa [measureReal_def, timeMeasure_T, timeMeasure_Ioc] using h
  have hm := (hg.integrable (by norm_num)).integral_prod_right.aestronglyMeasurable
  have hdom := hg.integrable_sq.integral_prod_right.const_mul (t : ℝ)
  have hi : Integrable (fun ω => (∫ s, g (s, ω) ∂timeMeasure_T t) ^ 2) μ :=
    hdom.mono_nonneg (hm.pow 2) (Eventually.of_forall fun _ => sq_nonneg _) hbound
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi, ?_⟩
  calc
    _ ≤ ∫ ω, (t : ℝ) * ∫ s, (g (s, ω)) ^ 2 ∂timeMeasure_T t ∂μ :=
      integral_mono_ae hi hdom hbound
    _ = _ := by rw [integral_const_mul, integral_prod_symm _ hg.integrable_sq]

/-- The actual drift difference has the Lipschitz energy bound. -/
theorem drift_difference_energy_le {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, (∫ s, b (S.process s ω) - b (R.process s ω) ∂timeMeasure_T t) ^ 2 ∂μ)
      ≤ (T : ℝ) * (Lb : ℝ) ^ 2 *
        ∫ s, ∫ ω, (S.process s ω - R.process s ω) ^ 2 ∂μ ∂timeMeasure_T t := by
  have hm := coefficient_difference_memLp S R hb t
  have hd := (drift_integral_moments t hm).2
  have hbnd := coefficient_difference_energy_le S R hb t
  have he : 0 ≤ ∫ s, ∫ ω, (S.process s ω - R.process s ω) ^ 2 ∂μ ∂timeMeasure_T t :=
    integral_nonneg fun s => integral_nonneg fun ω => sq_nonneg _
  calc
    _ ≤ (t : ℝ) * ((Lb : ℝ) ^ 2 *
        ∫ s, ∫ ω, (S.process s ω - R.process s ω) ^ 2 ∂μ ∂timeMeasure_T t) :=
      hd.trans (mul_le_mul_of_nonneg_left hbnd t.2)
    _ ≤ (T : ℝ) * ((Lb : ℝ) ^ 2 *
        ∫ s, ∫ ω, (S.process s ω - R.process s ω) ^ 2 ∂μ ∂timeMeasure_T t) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (mul_nonneg (sq_nonneg _) he)
    _ = _ := by ring

/-- Lipschitz coefficients themselves are square integrable on finite product
measures; the coefficient's value at zero is retained. -/
theorem coefficient_memLp (S : Solution (μ := μ) (T := T) (hBmeas := hBmeas)
    (b := b) (σ := σ) (x₀ := x₀)) {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ≥0) :
    MemLp (fun z : ℝ≥0 × Ω => f (S.process z.1 z.2)) 2
      ((timeMeasure_T t).prod μ) := by
  have h := (MathFin.SDEExistence.lipschitz_sub_const hf).comp_memLp
    (by simp) (process_memLp S t)
  have ha := h.add (memLp_const (f 0))
  change MemLp (fun z : ℝ≥0 × Ω => (f (S.process z.1 z.2) - f 0) + f 0) 2 _ at ha
  simpa only [sub_add_cancel] using ha

/-- The existing time-indexed Itô isometry gives the exact prefix energy,
not a bound by the whole-horizon input norm. -/
theorem ito_process_energy (hB : IsPreBrownianReal B μ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, (itoProcessCLM hB T t hBmeas φ ω) ^ 2 ∂μ) =
      ∫ z, (φ z) ^ 2 ∂((timeMeasure_T t).prod μ) := by
  rw [← lp_two_norm_sq, itoProcessCLM_norm_sq hB ht hBmeas φ]
  change (∫ z, (φ z) ^ 2 ∂(trimMeasure_T (μ := μ) T hBmeas).restrict
    (HorizonExtension.band t)) = _
  rw [HorizonExtension.trim_restrict_band t T ht hBmeas]
  exact (integral_trim (natFiltration hBmeas).predictable_le_prod
    ((Lp.stronglyMeasurable φ).pow 2)).symm

/-- Actual diffusion difference classes have their stated coefficient
representatives on every prefix. -/
theorem diffusion_difference_coefficient {t : ℝ≥0} (ht : t ≤ T) :
    ⇑(S.diffusion - R.diffusion) =ᵐ[(timeMeasure_T t).prod μ]
      fun z => σ (S.process z.1 z.2) - σ (R.process z.1 z.2) := by
  have he : ⇑(S.diffusion - R.diffusion) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => σ (S.process z.1 z.2) - σ (R.process z.1 z.2) := by
    filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (Lp.coeFn_sub S.diffusion R.diffusion), S.coefficient, R.coefficient]
      with z hs hS hR
    simpa only [Pi.sub_apply, hS, hR] using hs
  exact he.filter_mono (ae_mono (Measure.prod_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl))

/-- The actual martingale difference satisfies the Lipschitz prefix-energy bound. -/
theorem ito_difference_energy_le (hB : IsPreBrownianReal B μ)
    {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, (itoProcessCLM hB T t hBmeas (S.diffusion - R.diffusion) ω) ^ 2 ∂μ) ≤
      (Lσ : ℝ) ^ 2 *
        ∫ s, ∫ ω, (S.process s ω - R.process s ω) ^ 2 ∂μ ∂timeMeasure_T t := by
  rw [ito_process_energy hB _ ht]
  calc
    _ = ∫ z : ℝ≥0 × Ω, (σ (S.process z.1 z.2) - σ (R.process z.1 z.2)) ^ 2
        ∂((timeMeasure_T t).prod μ) := by
      apply integral_congr_ae
      filter_upwards [diffusion_difference_coefficient S R ht] with z hz
      rw [hz]
    _ ≤ _ := coefficient_difference_energy_le S R hσ t

/-- Subtracting the actual solution equations yields the actual linear Itô
operator applied to their integrand difference. -/
theorem difference_equation_at (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {Lb : ℝ≥0} (hb : LipschitzWith Lb b) {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω => S.process t ω - R.process t ω) =ᵐ[μ] fun ω =>
      (∫ s, b (S.process s ω) - b (R.process s ω) ∂timeMeasure_T t) +
        itoProcessCLM hB T t hBmeas (S.diffusion - R.diffusion) ω := by
  have hS := (coefficient_memLp S hb t).integrable (by norm_num)
  have hR := (coefficient_memLp R hb t).integrable (by norm_num)
  have hmap : ⇑(itoProcessCLM hB T t hBmeas (S.diffusion - R.diffusion)) =ᵐ[μ]
      fun ω => itoProcessCLM hB T t hBmeas S.diffusion ω -
        itoProcessCLM hB T t hBmeas R.diffusion ω := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [S.equation, R.equation, hS.prod_left_ae, hR.prod_left_ae,
    itoContinuousMod_modification hB T hBmeas hBcont S.diffusion ht,
    itoContinuousMod_modification hB T hBmeas hBcont R.diffusion ht, hmap]
    with ω hSE hRE hSI hRI hSM hRM hM
  rw [hSE t ht, hRE t ht, hSM, hRM, integral_sub hSI hRI, hM]
  ring

/-- Fixed-time difference energy of two actual solutions with the same initial
value. All square and time integrability was derived above; only the actual
Brownian assumptions and coefficient Lipschitz constants enter the bound. -/
theorem energy_le (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, (S.process t ω - R.process t ω) ^ 2 ∂μ) ≤
      2 * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) *
        ∫ s, ∫ ω, (S.process s ω - R.process s ω) ^ 2 ∂μ ∂timeMeasure_T t := by
  let D : Ω → ℝ := fun ω =>
    ∫ s, b (S.process s ω) - b (R.process s ω) ∂timeMeasure_T t
  let M := itoProcessCLM hB T t hBmeas (S.diffusion - R.diffusion)
  have hD : MemLp D 2 μ :=
    (drift_integral_moments t (coefficient_difference_memLp S R hb t)).1
  have hM := Lp.memLp M
  have heq := difference_equation_at S R hB hBcont hb ht
  have hineq : (∫ ω, (S.process t ω - R.process t ω) ^ 2 ∂μ) ≤
      2 * ((∫ ω, (D ω) ^ 2 ∂μ) + ∫ ω, (M ω) ^ 2 ∂μ) := by
    calc
      _ ≤ ∫ ω, 2 * ((D ω) ^ 2 + (M ω) ^ 2) ∂μ := by
        refine integral_mono_ae (difference_slice_memLp S R t).integrable_sq
          ((hD.integrable_sq.add hM.integrable_sq).const_mul 2) ?_
        filter_upwards [heq] with ω hω
        change S.process t ω - R.process t ω = D ω + M ω at hω
        rw [hω]
        nlinarith [sq_nonneg (D ω - M ω)]
      _ = _ := by rw [integral_const_mul, integral_add hD.integrable_sq hM.integrable_sq]
  have hd := drift_difference_energy_le S R hb ht
  have hm := ito_difference_energy_le S R hB hσ ht
  change (∫ ω, (D ω) ^ 2 ∂μ) ≤ _ at hd
  change (∫ ω, (M ω) ^ 2 ∂μ) ≤ _ at hm
  nlinarith

end ItoPort.SolutionDifferenceEnergy
