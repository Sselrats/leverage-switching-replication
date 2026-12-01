import ItoPort.CIRTimeBridge
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Homogeneous integral Grönwall for integrable energy functions

The energy function need only be integrable. In particular, continuity of an
expectation of squared process differences is not an extra hypothesis.

The proof integrates the energy twice. Its first primitive is continuous, so
the second primitive has a continuous derivative and satisfies mathlib's
differential Grönwall theorem. The almost-everywhere version concludes only
almost-everywhere vanishing; the pointwise version uses a pointwise integral
inequality to recover every time, including time zero.
-/

noncomputable section

namespace ItoPort.IntegralGronwall

open MeasureTheory Set Filter
open MathFin.ItoIntegralCLM
open scoped NNReal

/-- The primitive vanishes under an a.e. homogeneous integral inequality.
No continuity or differentiability of `f` is assumed. -/
theorem primitive_eq_zero_of_integral_le_ae_real
    (T K : ℝ) (hT : 0 ≤ T) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioc 0 T))
    (hnonneg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ f t)
    (hineq : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      f t ≤ K * ∫ s in 0..t, f s) :
    ∀ t ∈ Icc 0 T, (∫ s in 0..t, f s) = 0 := by
  let F : ℝ → ℝ := fun t => ∫ s in 0..t, f s
  let G : ℝ → ℝ := fun t => ∫ s in 0..t, F s
  have hfint : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hf
  have hFcont : ContinuousOn F (Icc 0 T) := by
    simpa only [F, uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hfint
        (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 T)
  have hFint : IntegrableOn F (Icc 0 T) :=
    hFcont.integrableOn_Icc
  have hGcont : ContinuousOn G (Icc 0 T) := by
    simpa only [G, uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (f := F)
        (μ := volume)
        (by simpa only [uIcc_of_le hT] using hFint)
  have hnn : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ f t := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hle : ∀ᵐ t ∂volume.restrict (Icc 0 T), f t ≤ K * F t := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hFnonneg (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ F t := by
    exact intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (hnn.filter_mono (ae_mono (Measure.restrict_mono
        (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  have hGnonneg (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ G t := by
    exact intervalIntegral.integral_nonneg ht.1
      (fun s hs => hFnonneg s ⟨hs.1, hs.2.trans ht.2⟩)
  have hFbound (t : ℝ) (ht : t ∈ Icc 0 T) : F t ≤ K * G t := by
    have hft : IntervalIntegrable f volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
        (hf.mono_set (Ioc_subset_Ioc_right ht.2))
    have hFt : IntervalIntegrable F volume 0 t := by
      apply IntegrableOn.intervalIntegrable
      simpa only [uIcc_of_le ht.1] using
        hFint.mono_set (Icc_subset_Icc le_rfl ht.2)
    have h := intervalIntegral.integral_mono_ae_restrict ht.1 hft (hFt.const_mul K)
      (hle.filter_mono (ae_mono (Measure.restrict_mono
        (Icc_subset_Icc le_rfl ht.2) le_rfl)))
    simpa only [F, G, intervalIntegral.integral_const_mul] using h
  have hGderiv (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt G (F t) (Ici t) t := by
    have htc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have : Fact (t ∈ Icc 0 T) := ⟨htc⟩
    have hFt : IntervalIntegrable F volume 0 t := by
      apply IntegrableOn.intervalIntegrable
      simpa only [uIcc_of_le htc.1] using
        hFint.mono_set (Icc_subset_Icc le_rfl htc.2)
    have hd : HasDerivWithinAt G (F t) (Icc 0 T) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hFt
        (hFcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hFcont t htc)
    exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hGzero : ∀ t ∈ Icc 0 T, G t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hGcont hGderiv
      (by simp [G]) (by
        intro t ht
        have htc := Ico_subset_Icc_self ht
        rw [Real.norm_of_nonneg (hFnonneg t htc),
          Real.norm_of_nonneg (hGnonneg t htc)]
        exact hFbound t htc)
  intro t ht
  apply le_antisymm _ (hFnonneg t ht)
  simpa only [hGzero t ht, mul_zero] using hFbound t ht

/-- The weak real-time conclusion: an a.e. nonnegative integrable function
satisfying the integral inequality a.e. vanishes a.e. -/
theorem ae_eq_zero_of_integral_le_real
    (T K : ℝ) (hT : 0 ≤ T) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioc 0 T))
    (hnonneg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ f t)
    (hineq : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      f t ≤ K * ∫ s in 0..t, f s) :
    f =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
  apply (integral_eq_zero_iff_of_nonneg_ae hnonneg hf).mp
  rw [← intervalIntegral.integral_of_le hT]
  exact primitive_eq_zero_of_integral_le_ae_real T K hT f hf hnonneg hineq
    T (right_mem_Icc.2 hT)

/-- Weak Grönwall on the actual finite-horizon nonnegative-real time measure
used by the Itô integral. -/
theorem ae_eq_zero_of_integral_le
    (T : ℝ≥0) (K : ℝ) (f : ℝ≥0 → ℝ)
    (hf : Integrable f (timeMeasure_T T))
    (hnonneg : ∀ᵐ t ∂timeMeasure_T T, 0 ≤ f t)
    (hineq : ∀ᵐ t ∂timeMeasure_T T,
      f t ≤ K * ∫ s, f s ∂timeMeasure_T t) :
    f =ᵐ[timeMeasure_T T] 0 := by
  let g : ℝ → ℝ := fun t => f t.toNNReal
  have hg : IntegrableOn g (Ioc 0 (T : ℝ)) := by
    apply (CIRTimeBridge.integrable_time_iff T g).2
    simpa only [g, Real.toNNReal_coe] using hf
  have hgn : ∀ᵐ t ∂volume.restrict (Ioc 0 (T : ℝ)), 0 ≤ g t := by
    apply (CIRTimeBridge.ae_time_iff T).2
    simpa only [g, Real.toNNReal_coe] using hnonneg
  have hgi : ∀ᵐ t ∂volume.restrict (Ioc 0 (T : ℝ)),
      g t ≤ K * ∫ s in 0..t, g s := by
    apply (CIRTimeBridge.ae_time_iff T).2
    filter_upwards [hineq] with t ht
    simpa only [CIRTimeBridge.intervalIntegral_eq, g, Real.toNNReal_coe] using ht
  have hz := ae_eq_zero_of_integral_le_real T K T.coe_nonneg g hg hgn hgi
  have := (CIRTimeBridge.ae_time_iff T).1 hz
  change ∀ᵐ t ∂timeMeasure_T T, f t = 0
  simpa only [g, Real.toNNReal_coe, Pi.zero_apply] using this

/-- A pointwise integral inequality upgrades the weak result to every time.
The energy is only required to be integrable, not continuous. -/
theorem eq_zero_of_integral_le
    (T : ℝ≥0) (K : ℝ) (f : ℝ≥0 → ℝ)
    (hf : Integrable f (timeMeasure_T T))
    (hnonneg : ∀ t ≤ T, 0 ≤ f t)
    (hineq : ∀ t ≤ T, f t ≤ K * ∫ s, f s ∂timeMeasure_T t) :
    ∀ t ≤ T, f t = 0 := by
  have htmem : ∀ᵐ t ∂timeMeasure_T T, t ∈ Ioc 0 T :=
    ae_restrict_mem measurableSet_Ioc
  have hz : f =ᵐ[timeMeasure_T T] 0 :=
    ae_eq_zero_of_integral_le T K f hf
      (htmem.mono fun t ht => hnonneg t ht.2)
      (htmem.mono fun t ht => hineq t ht.2)
  intro t ht
  have hzt : f =ᵐ[timeMeasure_T t] 0 :=
    hz.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl))
  have hi : (∫ s, f s ∂timeMeasure_T t) = 0 := by
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hzt
  exact le_antisymm (by simpa only [hi, mul_zero] using hineq t ht) (hnonneg t ht)

end ItoPort.IntegralGronwall
