/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho

The energy argument below adapts the Cauchy–Schwarz/Fubini proof of
`driftSimpleProcessLp_norm_le` in MathFin/Foundations/DriftProcessPredictable.lean
to an actual L² integrand supported after a deterministic time.
Modified and extended for Lean 4.34, 2026-10-01. See THIRD_PARTY.json.
-/
import ItoPort.CIRLocalSolution
import MathFin.Foundations.ItoIntegralLocality

/-!
# Drift estimates on a terminal time interval

These estimates use the actual drift operator on the raw Brownian predictable
L² space. An integrand that vanishes before `a` produces zero drift before `a`;
its assembled drift has operator bound `T - a`. The proof derives the pathwise
Lebesgue integral from the constructed continuous modification and applies
Cauchy–Schwarz on `(a,t]`, followed by Fubini. It does not assume a shifted
Brownian filtration or a stochastic differential equation.
-/

noncomputable section

namespace ItoPort.TailDriftBounds

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal

private instance finiteTimeInterval (a b : ℝ≥0) :
    IsFiniteMeasure (timeMeasure.restrict (Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩

/-- Removing an initial interval where an integrand vanishes almost everywhere
does not alter its accumulated Lebesgue integral. -/
theorem integral_eq_tail {T a t : ℝ≥0} (ht : t ≤ T) {f : ℝ≥0 → ℝ}
    (hf : ∀ᵐ s ∂timeMeasure_T T, s ≤ a → f s = 0) :
    (∫ s in Ioc (0 : ℝ≥0) t, f s ∂timeMeasure)
      = ∫ s in Ioc a t, f s ∂timeMeasure := by
  have hft : ∀ᵐ s ∂timeMeasure.restrict (Ioc (0 : ℝ≥0) t), s ≤ a → f s = 0 :=
    hf.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl))
  have heq : f =ᵐ[timeMeasure.restrict (Ioc (0 : ℝ≥0) t)] (Ioi a).indicator f := by
    filter_upwards [hft] with s hs
    by_cases h : a < s
    · simp [h]
    · simp [h, hs (le_of_not_gt h)]
  rw [integral_congr_ae heq, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have hs : Ioi a ∩ Ioc (0 : ℝ≥0) t = Ioc a t := by
    ext s
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, lt_of_le_of_lt (bot_le : 0 ≤ a) h.1, h.2⟩
  rw [hs]

/-- The pointwise squared tail integral is bounded by the remaining horizon
times the full slice energy, and is exactly zero before the restart time. -/
theorem tail_integral_sq_le {T a t : ℝ≥0} (ha : a ≤ T) (ht : t ≤ T)
    {f : ℝ≥0 → ℝ} (hf : MemLp f 2 (timeMeasure_T T)) :
    (∫ s in Ioc a t, f s ∂timeMeasure) ^ 2 ≤
      (Ioi a).indicator (fun _ => ((T : ℝ) - a) *
        ∫ s, (f s) ^ 2 ∂timeMeasure_T T) t := by
  by_cases hat : a < t
  · rw [indicator_of_mem (show t ∈ Ioi a from hat)]
    have hsub : Ioc a t ⊆ Ioc (0 : ℝ≥0) T :=
      fun s hs => ⟨lt_of_le_of_lt (bot_le : 0 ≤ a) hs.1, hs.2.trans ht⟩
    have hft := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hcs := sq_integral_le_measureReal_mul hft
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hat.le))] at hcs
    refine hcs.trans (mul_le_mul ?_ ?_ (integral_nonneg fun s => sq_nonneg _)
      (sub_nonneg.mpr (by exact_mod_cast ha)))
    · exact sub_le_sub_right (by exact_mod_cast ht) _
    · exact setIntegral_mono_set hf.integrable_sq (ae_of_all _ fun s => sq_nonneg _)
        hsub.eventuallyLE
  · rw [Ioc_eq_empty hat, setIntegral_empty, zero_pow (by decide),
      indicator_of_notMem (show t ∉ Ioi a from hat)]

/-- Integrating the preceding bound introduces a second factor `T-a`. -/
theorem integrated_tail_bound {T a : ℝ≥0} (ha : a ≤ T) (E : ℝ) :
    (∫ t, (Ioi a).indicator (fun _ => ((T : ℝ) - a) * E) t ∂timeMeasure_T T)
      = ((T : ℝ) - a) ^ 2 * E := by
  rw [integral_indicator measurableSet_Ioi, timeMeasure_T,
    Measure.restrict_restrict measurableSet_Ioi]
  have heq : Ioi a ∩ Ioc (0 : ℝ≥0) T = Ioc a T := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, lt_of_le_of_lt (bot_le : 0 ≤ a) h.1, h.2⟩
  rw [heq, integral_const, measureReal_def, Measure.restrict_apply_univ,
    timeMeasure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast ha)),
    smul_eq_mul]
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The raw predictable L² norm is the ordinary product energy of its
representative. -/
theorem norm_sq_eq_prod_integral (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖φ‖ ^ 2 = ∫ z, (φ z) ^ 2 ∂((timeMeasure_T T).prod μ) := by
  rw [lp_two_norm_sq]
  exact (integral_trim (natFiltration hBmeas).predictable_le_prod
    ((Lp.stronglyMeasurable φ).pow 2)).symm

/-- Actual drift energy on a terminal time interval. -/
theorem driftProcessAssembled_norm_le_of_vanishes_before (T a : ℝ≥0) (ha : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hφ : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas, z.1 ≤ a → φ z = 0) :
    ‖driftProcessAssembled T hBmeas φ‖ ≤ ((T : ℝ) - a) * ‖φ‖ := by
  let D := driftProcessAssembled T hBmeas φ
  have hp := memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod (Lp.memLp φ)
  have hd := memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod (Lp.memLp D)
  have hreal := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (driftProcessAssembled_coeFn T hBmeas φ)
  have hzero := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod hφ
  have hslices : ∀ᵐ ω ∂μ, MemLp (fun s => φ (s, ω)) 2 (timeMeasure_T T) := by
    filter_upwards [hp.aestronglyMeasurable.prodMk_right, hp.integrable_sq.prod_left_ae]
      with ω hm hi
    exact (memLp_two_iff_integrable_sq hm).mpr hi
  have hrealSlices := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hreal)
  have hzeroSlices := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hzero)
  have hbound : ∀ᵐ ω ∂μ,
      (∫ t, (D (t, ω)) ^ 2 ∂timeMeasure_T T) ≤
        ((T : ℝ) - a) ^ 2 * ∫ t, (φ (t, ω)) ^ 2 ∂timeMeasure_T T := by
    filter_upwards [hslices, hrealSlices, hzeroSlices, hd.integrable_sq.prod_left_ae,
      CIRLocalSolution.drift_eq_setIntegral_all T hBmeas φ] with ω hω hr hz hi he
    rw [← integrated_tail_bound ha]
    refine integral_mono_ae hi ((integrable_const _).indicator measurableSet_Ioi) ?_
    filter_upwards [hr, ae_restrict_mem (μ := timeMeasure) measurableSet_Ioc] with t hrt ht
    change D (t, ω) = driftContinuousMod T hBmeas φ t ω at hrt
    change ∀ᵐ s ∂timeMeasure_T T, s ≤ a → φ (s, ω) = 0 at hz
    rw [hrt, he t ht.2, integral_eq_tail ht.2 hz]
    exact tail_integral_sq_le ha ht.2 hω
  have hsq : ‖D‖ ^ 2 ≤ (((T : ℝ) - a) * ‖φ‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_prod_integral, norm_sq_eq_prod_integral,
      integral_prod_symm _ hd.integrable_sq, integral_prod_symm _ hp.integrable_sq,
      ← integral_const_mul]
    exact integral_mono_ae hd.integrable_sq.integral_prod_right
      (hp.integrable_sq.integral_prod_right.const_mul _) hbound
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast ha)) (norm_nonneg _))).mp hsq

/-- Restriction to the tail makes the deterministic drift contraction constant
the remaining horizon, while preserving the original absolute-time filtration. -/
theorem driftProcessAssembled_restrictAfter_norm_le (T a : ℝ≥0) (ha : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖driftProcessAssembled T hBmeas (restrictAfterCLM T a hBmeas φ)‖
      ≤ ((T : ℝ) - a) * ‖φ‖ := by
  have hs : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas,
      z.1 ≤ a → (restrictAfterCLM T a hBmeas φ) z = 0 := by
    filter_upwards [coeFn_restrictAfterCLM T a hBmeas φ] with z hz hza
    rw [hz, ite_eq_right (not_lt.mpr hza)]
  have hn : ‖restrictAfterCLM T a hBmeas φ‖ ≤ ‖φ‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [coeFn_restrictAfterCLM T a hBmeas φ] with z hz
    rw [hz]
    split_ifs
    · exact le_rfl
    · simp
  exact (driftProcessAssembled_norm_le_of_vanishes_before T a ha hBmeas _ hs).trans
    (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr (by exact_mod_cast ha)))

/-- On one common full-measure event the actual continuous drift is zero
at every time before the integrand is switched on. -/
theorem driftContinuousMod_eq_zero_before (T a : ℝ≥0) (ha : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hφ : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas, z.1 ≤ a → φ z = 0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a → driftContinuousMod T hBmeas φ t ω = 0 := by
  have hz := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod hφ
  have hs := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hz)
  filter_upwards [hs, CIRLocalSolution.drift_eq_setIntegral_all T hBmeas φ] with ω hω he
  intro t ht
  change ∀ᵐ s ∂timeMeasure_T T, s ≤ a → φ (s, ω) = 0 at hω
  rw [he t (ht.trans ha), integral_eq_tail (ht.trans ha) hω,
    Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]

/-- The actual restricted-integrand drift preserves the whole initial segment,
including the restart endpoint. -/
theorem driftContinuousMod_restrictAfter_eq_zero_before (T a : ℝ≥0) (ha : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a →
      driftContinuousMod T hBmeas (restrictAfterCLM T a hBmeas φ) t ω = 0 := by
  apply driftContinuousMod_eq_zero_before T a ha hBmeas
  filter_upwards [coeFn_restrictAfterCLM T a hBmeas φ] with z hz hza
  rw [hz, ite_eq_right (not_lt.mpr hza)]

end ItoPort.TailDriftBounds
