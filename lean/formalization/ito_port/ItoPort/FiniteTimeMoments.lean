/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho

The drift energy argument extends the Cauchy–Schwarz/Fubini proof of
MathFin/Foundations/DriftProcessPredictable.lean, via ItoPort/TailDriftBounds.lean,
to the actual fixed-time continuous representatives.
Modified and extended for Lean 4.34, 2026-10-01. See THIRD_PARTY.json.
-/
import ItoPort.TailLocalSolution
import ItoPort.CIRLocalModification

/-!
# Genuine second moments at every finite time

Actual predictable L² drift and Itô inputs give L² time slices and uniform
second-moment bounds for their constructed continuous representatives. For a
tail solution, genuine uniform moments of the forcing are the only additional
moment input: the two integrand norms are finite by their actual construction.
The statements include zero horizons and the restart endpoint. They do not
assert an untruncated CIR solution or exchange timewise Itô modifications with
indistinguishability.
-/

noncomputable section

namespace ItoPort.FiniteTimeMoments

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- Tail support and actual L² input imply a genuine second moment of the
continuous drift at each time. The constant uses only the input energy. -/
theorem drift_slice_moments (T a : ℝ≥0) (ha : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (g : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hg : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas, z.1 ≤ a → g z = 0)
    {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (driftContinuousMod T hBmeas g t) 2 μ ∧
      (∫ ω, (driftContinuousMod T hBmeas g t ω) ^ 2 ∂μ)
        ≤ ((T : ℝ) - a) * ‖g‖ ^ 2 := by
  have hp := memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod (Lp.memLp g)
  have hzero := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod hg
  have hzeroSlices := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hzero)
  have hslices : ∀ᵐ ω ∂μ, MemLp (fun s => g (s, ω)) 2 (timeMeasure_T T) := by
    filter_upwards [hp.aestronglyMeasurable.prodMk_right, hp.integrable_sq.prod_left_ae]
      with ω hm hi
    exact (memLp_two_iff_integrable_sq hm).mpr hi
  have hbound : ∀ᵐ ω ∂μ, (driftContinuousMod T hBmeas g t ω) ^ 2 ≤
      ((T : ℝ) - a) * ∫ s, (g (s, ω)) ^ 2 ∂timeMeasure_T T := by
    filter_upwards [hslices, hzeroSlices, CIRLocalSolution.drift_eq_setIntegral_all T hBmeas g]
      with ω hω hz he
    change ∀ᵐ s ∂timeMeasure_T T, s ≤ a → g (s, ω) = 0 at hz
    rw [he t ht, TailDriftBounds.integral_eq_tail ht hz]
    refine (TailDriftBounds.tail_integral_sq_le ha ht hω).trans ?_
    by_cases hat : a < t
    · rw [indicator_of_mem (show t ∈ Ioi a from hat)]
    · rw [indicator_of_notMem (show t ∉ Ioi a from hat)]
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ha))
        (integral_nonneg fun s => sq_nonneg _)
  have hmeas : AEStronglyMeasurable (driftContinuousMod T hBmeas g t) μ :=
    ((driftContinuousMod_stronglyAdapted T hBmeas g t).mono
      ((natFiltration hBmeas).le t)).aestronglyMeasurable
  have hdom := hp.integrable_sq.integral_prod_right.const_mul ((T : ℝ) - a)
  have hint : Integrable (fun ω => (driftContinuousMod T hBmeas g t ω) ^ 2) μ :=
    hdom.mono_nonneg (hmeas.pow 2) (ae_of_all _ fun ω => sq_nonneg _) hbound
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hint, ?_⟩
  calc
    (∫ ω, (driftContinuousMod T hBmeas g t ω) ^ 2 ∂μ)
        ≤ ∫ ω, ((T : ℝ) - a) * ∫ s, (g (s, ω)) ^ 2 ∂timeMeasure_T T ∂μ :=
      integral_mono_ae hint hdom hbound
    _ = ((T : ℝ) - a) * ‖g‖ ^ 2 := by
      rw [integral_const_mul, TailDriftBounds.norm_sq_eq_prod_integral,
        integral_prod_symm _ hp.integrable_sq]

/-- The initial-time version requires no support premise: time zero is null
for the actual predictable time measure. -/
theorem drift_slice_moments_full (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (g : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (driftContinuousMod T hBmeas g t) 2 μ ∧
      (∫ ω, (driftContinuousMod T hBmeas g t ω) ^ 2 ∂μ) ≤ (T : ℝ) * ‖g‖ ^ 2 := by
  have hz : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas, z.1 ≤ 0 → g z = 0 := by
    filter_upwards [ae_fst_mem_Ioc_trimMeasure_T (μ := μ) T hBmeas] with z hz hz0
    exact (not_lt_of_ge hz0 hz.1).elim
  simpa using drift_slice_moments T 0 bot_le hBmeas g hz ht

/-- The actual Itô representative has every horizon time slice in L². Its
energy is bounded by the norm of the existing input class. -/
theorem ito_slice_moments (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (itoContinuousMod T hBmeas φ t) 2 μ ∧
      (∫ ω, (itoContinuousMod T hBmeas φ t ω) ^ 2 ∂μ) ≤ ‖φ‖ ^ 2 := by
  have heq := itoContinuousMod_modification hB T hBmeas hBcont φ ht
  refine ⟨(Lp.memLp (itoProcessCLM hB T t hBmeas φ)).ae_eq heq.symm, ?_⟩
  calc
    (∫ ω, (itoContinuousMod T hBmeas φ t ω) ^ 2 ∂μ)
        = ∫ ω, (itoProcessCLM hB T t hBmeas φ ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [heq] with ω hω
      rw [hω]
    _ = ‖itoProcessCLM hB T t hBmeas φ‖ ^ 2 := (lp_two_norm_sq _).symm
    _ ≤ ‖φ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (itoProcessCLM_norm_le hB T t hBmeas φ) 2

omit [IsProbabilityMeasure μ] in
/-- The elementary three-term estimate retains genuine integrability of the
sum, rather than relying on totalized integrals. -/
theorem sum_slice_moments {u v w : Ω → ℝ} {Cu Cv Cw : ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hCu : (∫ ω, (u ω) ^ 2 ∂μ) ≤ Cu)
    (hCv : (∫ ω, (v ω) ^ 2 ∂μ) ≤ Cv)
    (hCw : (∫ ω, (w ω) ^ 2 ∂μ) ≤ Cw) :
    MemLp (fun ω => u ω + v ω + w ω) 2 μ ∧
      (∫ ω, (u ω + v ω + w ω) ^ 2 ∂μ) ≤ 3 * (Cu + Cv + Cw) := by
  have hs : MemLp (fun ω => u ω + v ω + w ω) 2 μ := (hu.add hv).add hw
  refine ⟨hs, ?_⟩
  calc
    (∫ ω, (u ω + v ω + w ω) ^ 2 ∂μ)
        ≤ ∫ ω, 3 * ((u ω) ^ 2 + (v ω) ^ 2 + (w ω) ^ 2) ∂μ := by
      refine integral_mono_ae hs.integrable_sq
        (((hu.integrable_sq.add hv.integrable_sq).add hw.integrable_sq).const_mul 3) ?_
      filter_upwards with ω
      nlinarith [sq_nonneg (u ω - v ω), sq_nonneg (u ω - w ω), sq_nonneg (v ω - w ω)]
    _ = 3 * ((∫ ω, (u ω) ^ 2 ∂μ) + (∫ ω, (v ω) ^ 2 ∂μ) +
        (∫ ω, (w ω) ^ 2 ∂μ)) := by
      have huv : Integrable (fun ω => (u ω) ^ 2 + (v ω) ^ 2) μ :=
        hu.integrable_sq.add hv.integrable_sq
      rw [integral_const_mul, integral_add huv hw.integrable_sq,
        integral_add hu.integrable_sq hv.integrable_sq]
    _ ≤ 3 * (Cu + Cv + Cw) := by linarith

/-- A forcing with genuine uniform second moments plus actual tail drift and
Itô inputs has uniform slice moments. No moment assumption is made on the output. -/
theorem forcing_sum_moments (hB : IsPreBrownianReal B μ) (T a : ℝ≥0) (ha : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (η : ℝ≥0 → Ω → ℝ) (g φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hg : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas, z.1 ≤ a → g z = 0)
    {C : ℝ} (hη : ∀ t : ℝ≥0, t ≤ T → MemLp (η t) 2 μ)
    (hC : ∀ t : ℝ≥0, t ≤ T → (∫ ω, (η t ω) ^ 2 ∂μ) ≤ C)
    {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun ω => η t ω + driftContinuousMod T hBmeas g t ω +
      itoContinuousMod T hBmeas φ t ω) 2 μ ∧
    (∫ ω, (η t ω + driftContinuousMod T hBmeas g t ω +
      itoContinuousMod T hBmeas φ t ω) ^ 2 ∂μ)
        ≤ 3 * (C + ((T : ℝ) - a) * ‖g‖ ^ 2 + ‖φ‖ ^ 2) := by
  obtain ⟨hd, hDb⟩ := drift_slice_moments T a ha hBmeas g hg ht
  obtain ⟨hi, hIb⟩ := ito_slice_moments hB T hBmeas hBcont φ ht
  exact sum_slice_moments (hη t ht) hd hi (hC t ht) hDb hIb

section Tail

variable (hB : IsPreBrownianReal B μ) (T a : ℝ≥0) (haT : a ≤ T)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
  (η : ℝ≥0 → Ω → ℝ)
  (hη : IsStronglyPredictable
    (MathFin.ItoIntegralProcessLocalMartingaleGeneral.augFiltration (μ := μ) hBmeas) η)
  (hη2 : MemLp (Function.uncurry η) 2 ((timeMeasure_T T).prod μ))
  (hc : ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ < 1)

/-- The actual tail Picard solution inherits uniform genuine second moments
from its forcing. Both energy terms refer to its constructed integrand classes. -/
theorem tail_process_slice_moments {C : ℝ}
    (hηslice : ∀ t : ℝ≥0, t ≤ T → MemLp (η t) 2 μ)
    (hηbound : ∀ t : ℝ≥0, t ≤ T → (∫ ω, (η t ω) ^ 2 ∂μ) ≤ C)
    {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (TailLocalSolution.process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc t) 2 μ ∧
      (∫ ω, (TailLocalSolution.process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc t ω) ^ 2 ∂μ)
        ≤ 3 * (C + ((T : ℝ) - a) *
          ‖TailLocalSolution.driftClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc‖ ^ 2 +
          ‖TailLocalSolution.diffusionClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc‖ ^ 2) := by
  apply forcing_sum_moments hB T a haT hBmeas hBcont η _ _ _ hηslice hηbound ht
  exact TailItoBounds.restrictAfter_vanishes_before T a hBmeas _

end Tail

section Initial

variable (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
  (x₀ : ℝ) (hc : (T : ℝ) * Lb + Real.sqrt (T : ℝ) * Lσ < 1)

/-- The original actual Picard solution has every time slice in L², with a
finite explicit bound determined by its initial value and its two inputs. -/
theorem base_process_slice_moments {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (CIRLocalSolution.process hB T hBmeas hBcont hb hσ x₀ hc t) 2 μ ∧
      (∫ ω, (CIRLocalSolution.process hB T hBmeas hBcont hb hσ x₀ hc t ω) ^ 2 ∂μ)
        ≤ 3 * (x₀ ^ 2 + (T : ℝ) *
          ‖CIRLocalSolution.driftClass hB T hBmeas hBcont hb hσ x₀ hc‖ ^ 2 +
          ‖CIRLocalSolution.diffusionClass hB T hBmeas hBcont hb hσ x₀ hc‖ ^ 2) := by
  obtain ⟨hd, hDb⟩ := drift_slice_moments_full T hBmeas
    (CIRLocalSolution.driftClass hB T hBmeas hBcont hb hσ x₀ hc) ht
  obtain ⟨hi, hIb⟩ := ito_slice_moments hB T hBmeas hBcont
    (CIRLocalSolution.diffusionClass hB T hBmeas hBcont hb hσ x₀ hc) ht
  exact sum_slice_moments (memLp_const x₀) hd hi (by simp) hDb hIb

/-- Repairing and freezing the actual solution preserves the same bound at
every nonnegative time, not only almost every time. -/
theorem modified_process_slice_moments (t : ℝ≥0) :
    MemLp (CIRLocalModification.process hB T hBmeas hBcont hb hσ x₀ hc t) 2 μ ∧
      (∫ ω, (CIRLocalModification.process hB T hBmeas hBcont hb hσ x₀ hc t ω) ^ 2 ∂μ)
        ≤ 3 * (x₀ ^ 2 + (T : ℝ) *
          ‖CIRLocalSolution.driftClass hB T hBmeas hBcont hb hσ x₀ hc‖ ^ 2 +
          ‖CIRLocalSolution.diffusionClass hB T hBmeas hBcont hb hσ x₀ hc‖ ^ 2) := by
  obtain ⟨hm, hbnd⟩ := base_process_slice_moments hB T hBmeas hBcont hb hσ x₀ hc
    (min_le_right t T)
  have heq : CIRLocalModification.process hB T hBmeas hBcont hb hσ x₀ hc t =ᵐ[μ]
      CIRLocalSolution.process hB T hBmeas hBcont hb hσ x₀ hc (min t T) := by
    filter_upwards [CIRLocalModification.process_ae_eq_clamp hB T hBmeas hBcont hb hσ x₀ hc]
      with ω hω using hω t
  refine ⟨hm.ae_eq heq.symm, ?_⟩
  calc
    (∫ ω, (CIRLocalModification.process hB T hBmeas hBcont hb hσ x₀ hc t ω) ^ 2 ∂μ)
        = ∫ ω, (CIRLocalSolution.process hB T hBmeas hBcont hb hσ x₀ hc (min t T) ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [heq] with ω hω
      rw [hω]
    _ ≤ _ := hbnd

end Initial

end ItoPort.FiniteTimeMoments
