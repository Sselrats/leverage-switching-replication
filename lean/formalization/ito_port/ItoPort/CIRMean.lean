import Switching.ExpectedBiasBoundary
import Switching.FiniteHorizonOccupation
import MathFin.Foundations.ItoIntegralProcessGeneral

/-!
# The normalized CIR mean from its integral equation

The deterministic Volterra equation is solved, rather than its exponential
solution assumed. Its regularity follows from local integrability when that
version is used. The stochastic adapter takes an actual decomposition with the
ported Itô integral and derives the expected equation by Fubini and centering.
It does not construct a CIR solution or prove the decomposition for one.
-/

noncomputable section

namespace ItoPort.CIRMean

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal

def meanCurve (x t : ℝ) : ℝ := 1 + (x - 1) * Real.exp (-t)

@[simp] theorem meanCurve_zero (x : ℝ) : meanCurve x 0 = x := by
  simp [meanCurve]

theorem meanCurve_continuous (x : ℝ) : Continuous (meanCurve x) := by
  unfold meanCurve
  fun_prop

theorem meanCurve_hasDerivAt (x t : ℝ) :
    HasDerivAt (meanCurve x) (1 - meanCurve x t) t := by
  convert (((hasDerivAt_id t).neg.exp).const_mul (x - 1)).const_add 1 using 1
  · rfl
  · dsimp [meanCurve]
    ring

theorem meanCurve_volterra (x t : ℝ) :
    meanCurve x t = x + ∫ s in 0..t, (1 - meanCurve x s) := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => meanCurve_hasDerivAt x s)
    ((continuous_const.sub (meanCurve_continuous x)).intervalIntegrable 0 t)
  rw [meanCurve_zero] at hi
  linarith

/-- Differentiating the actual integral equation at strictly positive times. -/
theorem hasDerivAt_of_volterra {m : ℝ → ℝ} {x t : ℝ}
    (hc : ContinuousOn m (Ici 0))
    (heq : ∀ s, 0 ≤ s → m s = x + ∫ r in 0..s, (1 - m r))
    (ht : 0 < t) : HasDerivAt m (1 - m t) t := by
  let f : ℝ → ℝ := fun s => 1 - m (max s 0)
  have hfc : Continuous f := continuous_const.sub
    (hc.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0))
  have he : ∀ s, 0 ≤ s → m s = x + ∫ r in 0..s, f r := by
    intro s hs
    rw [heq s hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    simp [f, max_eq_left hr.1]
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hfc.intervalIntegrable 0 t) hfc.aestronglyMeasurable.stronglyMeasurableAtFilter
    hfc.continuousAt).const_add x
  have hm : m =ᶠ[𝓝 t] (fun s => x + ∫ r in 0..s, f r) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact he s hs.le
  simpa [f, max_eq_left ht.le] using hd.congr_of_eventuallyEq hm

/-- The expected integral equation uniquely determines the normalized mean. -/
theorem eq_meanCurve_of_volterra {m : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousOn m (Ici 0))
    (heq : ∀ s, 0 ≤ s → m s = x + ∫ r in 0..s, (1 - m r))
    {t : ℝ} (ht : 0 ≤ t) : m t = meanCurve x t := by
  have hm0 : m 0 = x := by simpa using heq 0 le_rfl
  rcases ht.eq_or_lt with ht0 | htpos
  · subst t
    simpa using hm0
  let f : ℝ → ℝ := fun s => Real.exp s * (m s - 1)
  have hfc : ContinuousOn f (Icc 0 t) :=
    Real.continuous_exp.continuousOn.mul ((hc.mono Icc_subset_Ici_self).sub continuousOn_const)
  have hfd : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s := by
    intro s hs
    convert (Real.hasDerivAt_exp s).mul
      ((hasDerivAt_of_volterra hc heq hs.1).sub_const 1) using 1
    ring
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) htpos hfc hfd
  have hconst : f t = f 0 := by
    have := (div_eq_zero_iff).mp hs.symm
    rcases this with h | h
    · exact sub_eq_zero.mp h
    · exact (htpos.ne' (by simpa using h)).elim
  have he : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp
  have h := congrArg (fun z : ℝ => Real.exp (-t) * z) hconst
  dsimp [f] at h
  rw [← mul_assoc, he, one_mul, Real.exp_zero, one_mul, hm0] at h
  dsimp [meanCurve]
  nlinarith

/-- Local integrability of the drift makes the Volterra solution continuous;
continuity is not an extra stochastic conclusion hidden in the next theorem. -/
theorem continuousOn_of_volterra {m : ℝ → ℝ} {x : ℝ}
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable (fun s => 1 - m s) volume 0 T)
    (heq : ∀ s, 0 ≤ s → m s = x + ∫ r in 0..s, (1 - m r)) :
    ContinuousOn m (Ici 0) := by
  intro t ht
  change 0 ≤ t at ht
  have hT : 0 ≤ t + 1 := by linarith [ht]
  have hp := intervalIntegral.continuousOn_primitive_interval' (hint (t + 1) hT)
    (a := (0 : ℝ)) left_mem_uIcc
  rw [uIcc_of_le hT] at hp
  have hc : ContinuousOn m (Icc 0 (t + 1)) :=
    ((continuousOn_const (c := x)).add hp).congr (fun s hs => heq s hs.1)
  apply (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
  change Ici 0 ∩ Iic (t + 1) ∈ 𝓝[Ici 0] t
  exact inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))

theorem eq_meanCurve_of_integrable_volterra {m : ℝ → ℝ} {x : ℝ}
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable (fun s => 1 - m s) volume 0 T)
    (heq : ∀ s, 0 ≤ s → m s = x + ∫ r in 0..s, (1 - m r))
    {t : ℝ} (ht : 0 ≤ t) : m t = meanCurve x t :=
  eq_meanCurve_of_volterra (continuousOn_of_volterra hint heq) heq ht

theorem mean_le_of_integrable_volterra {m : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable (fun s => 1 - m s) volume 0 T)
    (heq : ∀ s, 0 ≤ s → m s = x + ∫ r in 0..s, (1 - m r))
    {t : ℝ} (ht : 0 ≤ t) : m t ≤ 1 + x := by
  rw [eq_meanCurve_of_integrable_volterra hint heq ht]
  exact Switching.ExpectedBiasBoundary.cir_mean_le hx ht

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def mean (X : ℝ → Ω → ℝ) (t : ℝ) : ℝ := ∫ ω, X t ω ∂μ

/-- Integrability is an actual product-measure assumption, not a condition on
a totalized iterated integral. It supplies Fubini and drift integrability. -/
theorem mean_drift_intervalIntegrable {X : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hslice : ∀ t, 0 ≤ t → Integrable (X t) μ)
    (hprod : Integrable (Function.uncurry X) (Switching.FiniteHorizonOccupation.source μ T)) :
    IntervalIntegrable (fun t => 1 - mean (μ := μ) X t) volume 0 T := by
  have hd : Integrable (fun z : ℝ × Ω => 1 - X z.1 z.2)
      ((volume.restrict (Ioc 0 T)).prod μ) := (integrable_const 1).sub hprod
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  apply hd.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [mean, integral_sub (integrable_const 1) (hslice t ht.1.le),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem path_drift_integrable {X : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hprod : Integrable (Function.uncurry X) (Switching.FiniteHorizonOccupation.source μ T)) :
    Integrable (fun ω => ∫ t in 0..T, (1 - X t ω)) μ := by
  have hd : Integrable (fun z : ℝ × Ω => 1 - X z.1 z.2)
      ((volume.restrict (Ioc 0 T)).prod μ) := (integrable_const 1).sub hprod
  simpa only [intervalIntegral.integral_of_le hT] using hd.integral_prod_right

theorem expected_path_drift {X : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hslice : ∀ t, 0 ≤ t → Integrable (X t) μ)
    (hprod : Integrable (Function.uncurry X) (Switching.FiniteHorizonOccupation.source μ T)) :
    ∫ ω, (∫ t in 0..T, (1 - X t ω)) ∂μ = ∫ t in 0..T, (1 - mean (μ := μ) X t) := by
  have hd : Integrable (Function.uncurry (fun t ω => 1 - X t ω))
      ((volume.restrict (uIoc 0 T)).prod μ) := by
    rw [uIoc_of_le hT]
    exact (integrable_const 1).sub hprod
  rw [← intervalIntegral_integral_swap hd]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  simp only [mean, integral_sub (integrable_const 1) (hslice t ht.1),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

open MathFin.ItoIntegralCLM MathFin.ItoIntegralProcessGeneral

/-- Centering the actual imported Itô integral derives the expected Volterra
equation from a state decomposition. The state decomposition remains explicit. -/
theorem mean_volterra_of_ito {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {X : ℝ → Ω → ℝ} {x : ℝ}
    (hslice : ∀ t, 0 ≤ t → Integrable (X t) μ)
    (hprod : ∀ T, 0 ≤ T → Integrable (Function.uncurry X)
      (Switching.FiniteHorizonOccupation.source μ T))
    (φ : (T : ℝ≥0) → Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hdecomp : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ,
      X T ω = x + (∫ t in 0..(T : ℝ), (1 - X t ω)) +
        itoIntegralCLM_T hB T hBmeas (φ T) ω)
    {T : ℝ} (hT : 0 ≤ T) :
    mean (μ := μ) X T = x + ∫ t in 0..T, (1 - mean (μ := μ) X t) := by
  let S : ℝ≥0 := ⟨T, hT⟩
  have hd := path_drift_integrable hT (hprod T hT)
  have hn := (Lp.memLp (itoIntegralCLM_T hB S hBmeas (φ S))).integrable (by norm_num)
  calc
    mean (μ := μ) X T = ∫ ω, x + (∫ t in 0..T, (1 - X t ω)) +
        itoIntegralCLM_T hB S hBmeas (φ S) ω ∂μ := integral_congr_ae (hdecomp S)
    _ = x + ∫ ω, (∫ t in 0..T, (1 - X t ω)) ∂μ := by
      have hsum : Integrable (fun ω => x + ∫ t in 0..T, (1 - X t ω)) μ :=
        (integrable_const x).add hd
      calc
        _ = (∫ ω, x + (∫ t in 0..T, (1 - X t ω)) ∂μ) +
            ∫ ω, itoIntegralCLM_T hB S hBmeas (φ S) ω ∂μ := integral_add hsum hn
        _ = x + ∫ ω, (∫ t in 0..T, (1 - X t ω)) ∂μ := by
          rw [integral_add (integrable_const x) hd, integral_itoIntegralCLM_T hB S hBmeas]
          simp
    _ = x + ∫ t in 0..T, (1 - mean (μ := μ) X t) := by
      rw [expected_path_drift hT hslice (hprod T hT)]

theorem mean_eq_of_ito {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {X : ℝ → Ω → ℝ} {x : ℝ}
    (hslice : ∀ t, 0 ≤ t → Integrable (X t) μ)
    (hprod : ∀ T, 0 ≤ T → Integrable (Function.uncurry X)
      (Switching.FiniteHorizonOccupation.source μ T))
    (φ : (T : ℝ≥0) → Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hdecomp : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ,
      X T ω = x + (∫ t in 0..(T : ℝ), (1 - X t ω)) +
        itoIntegralCLM_T hB T hBmeas (φ T) ω)
    {T : ℝ} (hT : 0 ≤ T) :
    mean (μ := μ) X T = 1 + (x - 1) * Real.exp (-T) := by
  exact eq_meanCurve_of_integrable_volterra
    (fun t ht => mean_drift_intervalIntegrable ht hslice (hprod t ht))
    (fun t ht => mean_volterra_of_ito hB hBmeas hslice hprod φ hdecomp ht) hT

theorem mean_le_of_ito {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {X : ℝ → Ω → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hslice : ∀ t, 0 ≤ t → Integrable (X t) μ)
    (hprod : ∀ T, 0 ≤ T → Integrable (Function.uncurry X)
      (Switching.FiniteHorizonOccupation.source μ T))
    (φ : (T : ℝ≥0) → Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hdecomp : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ,
      X T ω = x + (∫ t in 0..(T : ℝ), (1 - X t ω)) +
        itoIntegralCLM_T hB T hBmeas (φ T) ω)
    {T : ℝ} (hT : 0 ≤ T) : mean (μ := μ) X T ≤ 1 + x := by
  rw [mean_eq_of_ito hB hBmeas hslice hprod φ hdecomp hT]
  exact Switching.ExpectedBiasBoundary.cir_mean_le hx hT

end Expectation

end ItoPort.CIRMean
