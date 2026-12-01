import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From actual Cesàro limits and Markov expectations to invariance

This module is an explicit intermediate bridge. It derives the time-shift
error `2 t ‖f‖ / T` and then invariance of bounded continuous test integrals.
The process-specific Markov expectation identity and Cesàro convergence are
inputs, not conclusions claimed here. In particular this module alone does
not assert stationarity of a CIR process from its generator equation.
-/

noncomputable section
namespace ItoPort.CesaroInvariance
open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction

def average (g : ℝ → ℝ) (T : ℝ) : ℝ := (∫ s in 0..T, g s) / T

theorem shift_integral_sub {g : ℝ → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) (t T : ℝ) :
    (∫ s in 0..T, g (s + t)) - (∫ s in 0..T, g s) =
      (∫ s in T..(T + t), g s) - (∫ s in 0..t, g s) := by
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  exact intervalIntegral.integral_interval_sub_interval_comm'
    (hg t (T + t)) (hg 0 T) (hg t 0)

theorem shift_error_bound {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b)
    (hbound : ∀ s, ‖g s‖ ≤ C) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    ‖average (fun s => g (s + t)) T - average g T‖ ≤ (2 * t * C) / T := by
  have htail : ‖∫ s in T..(T + t), g s‖ ≤ C * t := by
    simpa only [add_sub_cancel_left, abs_of_nonneg ht] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := T) (b := T + t) (fun s _ => hbound s))
  have hhead : ‖∫ s in 0..t, g s‖ ≤ C * t := by
    simpa only [sub_zero, abs_of_nonneg ht] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t) (fun s _ => hbound s))
  have he : ‖(∫ s in 0..T, g (s + t)) - (∫ s in 0..T, g s)‖ ≤ 2 * t * C := by
    rw [shift_integral_sub hg]
    calc
      _ ≤ ‖∫ s in T..(T + t), g s‖ + ‖∫ s in 0..t, g s‖ := norm_sub_le _ _
      _ ≤ C * t + C * t := add_le_add htail hhead
      _ = 2 * t * C := by ring
  change ‖(∫ s in 0..T, g (s + t)) / T - (∫ s in 0..T, g s) / T‖ ≤ _
  rw [← sub_div, norm_div, Real.norm_of_nonneg hT.le]
  exact div_le_div_of_nonneg_right he hT.le

theorem shift_average_tendsto {g : ℝ → ℝ} {C l : ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b)
    (hbound : ∀ s, ‖g s‖ ≤ C) {t : ℝ} (ht : 0 ≤ t)
    (hlim : Tendsto (average g) atTop (𝓝 l)) :
    Tendsto (average (fun s => g (s + t))) atTop (𝓝 l) := by
  have hd : Tendsto (fun T => average (fun s => g (s + t)) T - average g T)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm'
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT => shift_error_bound hg hbound ht hT)
    exact (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop).const_div_atTop (2 * t * C)
  simpa only [sub_add_cancel, zero_add] using hd.add hlim

section BoundedTests
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (m : ℝ → Measure E) [∀ s, IsProbabilityMeasure (m s)]

def mean (f : E →ᵇ ℝ) (s : ℝ) : ℝ := ∫ x, f x ∂m s

theorem mean_norm_le (f : E →ᵇ ℝ) (s : ℝ) : ‖mean m f s‖ ≤ ‖f‖ :=
  f.norm_integral_le_norm (m s)

/-- The genuine Markov expectation identity plus convergence of the actual
Cesàro means identifies the invariant test integrals. `P` preserves bounded
continuous tests by its type; no invariance assumption occurs in the inputs.
The positive-state subtype can be used for `E`, avoiding any continuity claim
for a zero extension of a test function. -/
theorem integral_invariant
    (P : ℝ≥0 → (E →ᵇ ℝ) → (E →ᵇ ℝ)) (ν : Measure E)
    (hlocal : ∀ (f : E →ᵇ ℝ) a b, IntervalIntegrable (mean m f) volume a b)
    (hmarkov : ∀ (t : ℝ≥0) (f : E →ᵇ ℝ) (s : ℝ), 0 ≤ s →
      mean m (P t f) s = mean m f (s + (t : ℝ)))
    (hcesaro : ∀ f : E →ᵇ ℝ,
      Tendsto (average (mean m f)) atTop (𝓝 (∫ x, f x ∂ν)))
    (t : ℝ≥0) (f : E →ᵇ ℝ) :
    (∫ x, P t f x ∂ν) = ∫ x, f x ∂ν := by
  have hs := shift_average_tendsto (hlocal f) (mean_norm_le m f) t.coe_nonneg (hcesaro f)
  have he : average (mean m (P t f)) =ᶠ[atTop]
      average (fun s => mean m f (s + (t : ℝ))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold average
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hT.le] at hs
    exact hmarkov t f s hs.1
  exact tendsto_nhds_unique (hcesaro (P t f)) (hs.congr' he.symm)

end BoundedTests
end ItoPort.CesaroInvariance
