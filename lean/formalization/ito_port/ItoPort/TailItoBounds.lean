/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho

Modified and extended for the CIR formalization, 2026-10-01.
The tail-energy argument adapts `itoProcessAssembled_norm_le` from
MathFin/Foundations/ItoProcessPredictable.lean, upstream MathFin commit
3559d7afc6f708f03dca11a4f36fd8894f06f166. It retains the actual Itô operators
and replaces the whole-horizon energy bound by its deterministic tail bound.
-/
import MathFin.Foundations.ItoProcessPredictable
import MathFin.Foundations.ItoIntegralLocality

/-!
# Deterministic tail bounds for the actual assembled Itô process

A predictable integrand vanishing through time `a` produces an Itô process
vanishing through `a`. Its space-time L² norm is bounded by `sqrt (T-a)` times
the integrand norm. Applying the actual `restrictAfterCLM` gives the estimate
needed for Picard iterations on a short tail of a larger finite horizon.

The support statements refer to the raw predictable trim measure. Product
measure identities are transferred to that trim only after establishing raw
predictable measurability. No stochastic equation or infinite-horizon solution
is assumed or constructed here.
-/

noncomputable section

namespace ItoPort.TailItoBounds

open MeasureTheory ProbabilityTheory Filter
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcess MathFin.ItoIntegralProcessGeneral
open MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- Deterministic restriction is a contraction on the actual predictable L² space. -/
theorem restrictAfter_norm_le (T a : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖restrictAfterCLM T a hBmeas φ‖ ≤ ‖φ‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_restrictAfterCLM T a hBmeas φ] with p hp
  rw [hp]
  split_ifs <;> simp

/-- The restriction is supported strictly after the chosen deterministic time. -/
theorem restrictAfter_vanishes_before (T a : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ p ∂(trimMeasure_T (μ := μ) T hBmeas),
      p.1 ≤ a → (restrictAfterCLM T a hBmeas φ) p = 0 := by
  filter_upwards [coeFn_restrictAfterCLM T a hBmeas φ] with p hp hpa
  rw [hp, ite_eq_right (not_lt.mpr hpa)]

/-- Exact real mass of the remaining time interval. -/
theorem timeMeasure_T_real_Ioc (T a : ℝ≥0) (haT : a ≤ T) :
    (timeMeasure_T T).real (Set.Ioc a T) = (T : ℝ) - a := by
  rw [measureReal_def, timeMeasure_T, Measure.restrict_apply measurableSet_Ioc]
  have hsub : Set.Ioc a T ⊆ Set.Ioc (0 : ℝ≥0) T :=
    fun _ ht => ⟨lt_of_le_of_lt (show (0 : ℝ≥0) ≤ a from zero_le) ht.1, ht.2⟩
  rw [Set.inter_eq_left.mpr hsub, timeMeasure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr haT))]

variable [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)

/-- The actual assembled operator has the shorter-horizon bound on tail-supported inputs. -/
theorem itoProcessAssembled_norm_le_of_vanishes_before (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hφ : ∀ᵐ p ∂(trimMeasure_T (μ := μ) T hBmeas), p.1 ≤ a → φ p = 0) :
    ‖itoProcessAssembled hB T hBmeas hBcont φ‖ ≤ Real.sqrt ((T : ℝ) - a) * ‖φ‖ := by
  have hsq : ‖itoProcessAssembled hB T hBmeas hBcont φ‖ ^ 2 ≤
      ((T : ℝ) - a) * ‖φ‖ ^ 2 := by
    rw [itoProcessAssembled_norm_sq]
    have hpt : ∀ᵐ t ∂(timeMeasure_T T), ‖itoProcessCLM hB T t hBmeas φ‖ ^ 2 ≤
        (Set.Ioc a T).indicator (fun _ => ‖φ‖ ^ 2) t := by
      filter_upwards [ae_restrict_mem (μ := timeMeasure) measurableSet_Ioc] with t ht
      by_cases hat : a < t
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc a T from ⟨hat, ht.2⟩)]
        exact pow_le_pow_left₀ (norm_nonneg _) (itoProcessCLM_norm_le hB T t hBmeas φ) 2
      · have hta : t ≤ a := le_of_not_gt hat
        have hzero := itoProcessCLM_eq_zero_of_vanishes_before hB T t ht.2 hBmeas φ
          (by filter_upwards [hφ] with p hp hpt using hp (hpt.trans hta))
        rw [hzero, norm_zero, zero_pow two_ne_zero,
          Set.indicator_of_notMem (fun h => hat h.1)]
    calc
      ∫ t, ‖itoProcessCLM hB T t hBmeas φ‖ ^ 2 ∂(timeMeasure_T T)
          ≤ ∫ t, (Set.Ioc a T).indicator (fun _ => ‖φ‖ ^ 2) t ∂(timeMeasure_T T) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((integrable_const _).indicator measurableSet_Ioc) hpt
      _ = ((T : ℝ) - a) * ‖φ‖ ^ 2 := by
        rw [integral_indicator measurableSet_Ioc, setIntegral_const,
          timeMeasure_T_real_Ioc T a haT, smul_eq_mul]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (sub_nonneg.mpr (NNReal.coe_le_coe.mpr haT)),
    Real.sqrt_sq (norm_nonneg _)] at h

/-- Strong tail bound retaining the norm of the actual restricted input. -/
theorem itoProcessAssembled_restrictAfter_norm_le (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖itoProcessAssembled hB T hBmeas hBcont (restrictAfterCLM T a hBmeas φ)‖ ≤
      Real.sqrt ((T : ℝ) - a) * ‖restrictAfterCLM T a hBmeas φ‖ :=
  itoProcessAssembled_norm_le_of_vanishes_before hB T a haT hBmeas hBcont _
    (restrictAfter_vanishes_before T a hBmeas φ)

/-- The short-tail Itô estimate, expressed in the original input norm. -/
theorem itoProcessAssembled_restrictAfter_norm_le_input (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖itoProcessAssembled hB T hBmeas hBcont (restrictAfterCLM T a hBmeas φ)‖ ≤
      Real.sqrt ((T : ℝ) - a) * ‖φ‖ :=
  (itoProcessAssembled_restrictAfter_norm_le hB T a haT hBmeas hBcont φ).trans
    (mul_le_mul_of_nonneg_left (restrictAfter_norm_le T a hBmeas φ) (Real.sqrt_nonneg _))

/-- Tail-supported inputs give tail-supported assembled output in the predictable trim. -/
theorem itoProcessAssembled_vanishes_before (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hφ : ∀ᵐ p ∂(trimMeasure_T (μ := μ) T hBmeas), p.1 ≤ a → φ p = 0) :
    ∀ᵐ p ∂(trimMeasure_T (μ := μ) T hBmeas),
      p.1 ≤ a → (itoProcessAssembled hB T hBmeas hBcont φ) p = 0 := by
  let S : Set (ℝ≥0 × Ω) := Set.Iic a ×ˢ Set.univ
  let f := Function.uncurry (itoContinuousMod T hBmeas φ)
  have hS : MeasurableSet[(natFiltration hBmeas).predictable] S :=
    measurableSet_predictable_Iic_prod (𝓕 := natFiltration hBmeas) MeasurableSet.univ
  have hf : StronglyMeasurable[(natFiltration hBmeas).predictable] f :=
    itoContinuousMod_isStronglyPredictable hB T hBmeas hBcont φ
  have hg : StronglyMeasurable[(natFiltration hBmeas).predictable] (S.indicator f) :=
    hf.indicator hS
  have hprod : S.indicator f =ᵐ[(timeMeasure_T T).prod μ] (fun _ => (0 : ℝ)) := by
    have hset : MeasurableSet {p : ℝ≥0 × Ω | S.indicator f p = 0} :=
      measurableSet_eq_fun (hg.mono (natFiltration hBmeas).predictable_le_prod).measurable
        measurable_const
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae hset]
    exact ae_of_all _ fun t => by
      by_cases hta : t ≤ a
      · have hzero := itoProcessCLM_eq_zero_of_vanishes_before hB T t (hta.trans haT)
          hBmeas φ (by filter_upwards [hφ] with p hp hpt using hp (hpt.trans hta))
        filter_upwards [itoContinuousMod_modification hB T hBmeas hBcont φ (hta.trans haT),
          Lp.coeFn_zero ℝ 2 μ] with ω hmod hz
        rw [Set.indicator_of_mem (show (t, ω) ∈ S from ⟨hta, Set.mem_univ _⟩)]
        change itoContinuousMod T hBmeas φ t ω = 0
        rw [hmod, hzero]
        exact hz
      · filter_upwards with ω
        exact Set.indicator_of_notMem (fun h => hta h.1) f
  have htrim : S.indicator f =ᵐ[trimMeasure_T (μ := μ) T hBmeas] (fun _ => (0 : ℝ)) :=
    hg.ae_eq_trim_of_stronglyMeasurable (natFiltration hBmeas).predictable_le_prod
      stronglyMeasurable_const hprod
  have hcoe : ⇑(itoProcessAssembled hB T hBmeas hBcont φ)
      =ᵐ[trimMeasure_T (μ := μ) T hBmeas] f :=
    (memLp_itoContinuousMod hB T hBmeas hBcont φ).coeFn_toLp
  filter_upwards [htrim, hcoe] with p hp hc hpa
  rw [hc]
  simpa only [Set.indicator_of_mem (show p ∈ S from ⟨hpa, Set.mem_univ _⟩)] using hp

/-- The assembled process of an actually restricted input vanishes before the restart. -/
theorem itoProcessAssembled_restrictAfter_vanishes_before (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ p ∂(trimMeasure_T (μ := μ) T hBmeas), p.1 ≤ a →
      (itoProcessAssembled hB T hBmeas hBcont (restrictAfterCLM T a hBmeas φ)) p = 0 :=
  itoProcessAssembled_vanishes_before hB T a haT hBmeas hBcont _
    (restrictAfter_vanishes_before T a hBmeas φ)

/-- Difference bound used by the actual tail Picard map. -/
theorem itoProcessAssembled_restrictAfter_sub_norm_le (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖itoProcessAssembled hB T hBmeas hBcont (restrictAfterCLM T a hBmeas φ) -
      itoProcessAssembled hB T hBmeas hBcont (restrictAfterCLM T a hBmeas ψ)‖ ≤
      Real.sqrt ((T : ℝ) - a) * ‖φ - ψ‖ := by
  simpa only [map_sub, itoProcessAssembled_sub] using
    itoProcessAssembled_restrictAfter_norm_le_input hB T a haT hBmeas hBcont (φ - ψ)

include hB in
/-- On one common full-measure event, the actual continuous modification of a
 tail-supported input vanishes at every time through the restart. -/
theorem itoContinuousMod_zero_before (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hφ : ∀ᵐ p ∂(trimMeasure_T (μ := μ) T hBmeas), p.1 ≤ a → φ p = 0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a → itoContinuousMod T hBmeas φ t ω = 0 := by
  have hc : ∀ᵐ ω ∂μ, Continuous fun t : Set.Icc (0 : ℝ≥0) a =>
      itoContinuousMod T hBmeas φ t ω := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont φ] with ω hω
    exact hω.comp_continuous continuous_subtype_val
      (fun t => ⟨t.property.1, t.property.2.trans haT⟩)
  have he : ∀ t : Set.Icc (0 : ℝ≥0) a,
      (fun ω => itoContinuousMod T hBmeas φ t ω) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    intro t
    have hzero := itoProcessCLM_eq_zero_of_vanishes_before hB T t
      (t.property.2.trans haT) hBmeas φ
      (by filter_upwards [hφ] with p hp hpt using hp (hpt.trans t.property.2))
    filter_upwards [itoContinuousMod_modification hB T hBmeas hBcont φ
      (t.property.2.trans haT), Lp.coeFn_zero ℝ 2 μ] with ω hmod hz
    rw [hmod, hzero]
    exact hz
  have hall := indistinguishable_of_modification hc
    (ae_of_all μ fun _ => (continuous_const : Continuous fun _ : Set.Icc (0 : ℝ≥0) a =>
      (0 : ℝ))) he
  filter_upwards [hall] with ω hω t hta
  exact hω ⟨t, zero_le, hta⟩

include hB in
/-- Common-event zero-before property of the actual restricted continuous process. -/
theorem itoContinuousMod_restrictAfter_zero_before (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a →
      itoContinuousMod T hBmeas (restrictAfterCLM T a hBmeas φ) t ω = 0 :=
  itoContinuousMod_zero_before hB T a haT hBmeas hBcont _
    (restrictAfter_vanishes_before T a hBmeas φ)

end ItoPort.TailItoBounds
