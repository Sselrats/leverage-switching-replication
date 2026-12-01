import MathFin.Foundations.ItoIntegralProcessLocalMartingaleGeneral
import BrownianMotion.Gaussian.BrownianMotion
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Brownian increments under a larger filtration

The filtration below is arbitrary. Its relation to Brownian motion is supplied
by `IsFilteredPreBrownian`, which includes independence of future increments
from the current filtration. Containment of the natural filtration follows
from actual adaptedness. Containment of the port's measurable-null augmentation
uses an explicit null-set completeness premise.

Conditional centering of a bounded past factor times an increment follows from
independence and the pull-out property; no stochastic integral for the larger
filtration is postulated.
-/

noncomputable section

namespace ItoPort.FilteredBrownianBridge

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralProcessLocalMartingaleGeneral
open MathFin.ItoLocalMartingale
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B 𝓕 μ)

include hB

omit [IsProbabilityMeasure μ] in
theorem measurable (t : ℝ≥0) : Measurable (B t) :=
  ((hB.stronglyAdapted t).mono (𝓕.le t)).measurable

omit [IsProbabilityMeasure μ] in
theorem natural_le (hBmeas : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    natFiltration hBmeas t ≤ 𝓕 t := by
  change (⨆ s ≤ t, MeasurableSpace.comap (B s) inferInstance) ≤ 𝓕 t
  exact iSup₂_le fun s hs => (hB.stronglyAdapted s).measurable.comap_le.trans (𝓕.mono hs)

omit [IsProbabilityMeasure μ] in
theorem augmented_le (hBmeas : ∀ t, Measurable (B t))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) (t : ℝ≥0) :
    augFiltration (μ := μ) hBmeas t ≤ 𝓕 t := by
  rw [augFiltration_apply]
  exact sup_le (natural_le hB hBmeas t) (hnull.trans (𝓕.mono bot_le))

omit hB [IsProbabilityMeasure μ] in
theorem nullsAlg_le_of_null_sets
    (hnull : ∀ s : Set Ω, MeasurableSet s → μ s = 0 → MeasurableSet[𝓕 0] s) :
    nullsAlg mΩ μ ≤ 𝓕 0 := by
  apply MeasurableSpace.generateFrom_le
  intro s hs
  exact hnull s hs.1 hs.2

/-- The conditional expectation of a future increment is zero in the supplied filtration. -/
theorem condExp_increment {s t : ℝ≥0} (hst : s ≤ t) :
    μ[(B t - B s) | 𝓕 s] =ᵐ[μ] 0 := by
  have he := condExp_indep_eq
    ((measurable hB t).sub (measurable hB s)).comap_le (𝓕.le s)
    (comap_measurable (B t - B s)).stronglyMeasurable (hB.indep s t hst)
  have hz : (∫ ω, (B t - B s) ω ∂μ) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hB.integrable_eval t) (hB.integrable_eval s)]
    simp only [hB.integral_eval, sub_self]
  simpa only [hz, Pi.zero_def] using he

/-- A bounded coefficient measurable in the current filtration can be pulled
outside conditional expectation without any natural-filtration restriction. -/
theorem condExp_bounded_mul_increment {s t : ℝ≥0} (hst : s ≤ t)
    {φ : Ω → ℝ} (hφ : StronglyMeasurable[𝓕 s] φ) {C : ℝ}
    (hC : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) :
    μ[(φ * (B t - B s)) | 𝓕 s] =ᵐ[μ] 0 := by
  have hp := condExp_stronglyMeasurable_mul_of_bound (𝓕.le s) hφ
    ((hB.integrable_eval t).sub (hB.integrable_eval s)) C hC
  filter_upwards [hp, condExp_increment hB hst] with ω hp hz
  simpa only [Pi.mul_apply, hz, Pi.zero_apply, mul_zero] using hp

omit [IsProbabilityMeasure μ] in
/-- The genuine product is integrable, by the actual deterministic coefficient bound. -/
theorem integrable_bounded_mul_increment {s t : ℝ≥0} {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[𝓕 s] φ) {C : ℝ}
    (hC : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) :
    Integrable (φ * (B t - B s)) μ := by
  exact ((hB.integrable_eval t).sub (hB.integrable_eval s)).bdd_smul C
    (hφ.mono (𝓕.le s)).aestronglyMeasurable hC

/-- The same conditional zero identity holds at every earlier conditioning time. -/
theorem condExp_bounded_mul_increment_of_le {r s t : ℝ≥0}
    (hrs : r ≤ s) (hst : s ≤ t) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[𝓕 s] φ) {C : ℝ}
    (hC : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) :
    μ[(φ * (B t - B s)) | 𝓕 r] =ᵐ[μ] 0 := by
  calc
    _ =ᵐ[μ] μ[μ[(φ * (B t - B s)) | 𝓕 s] | 𝓕 r] :=
      (condExp_condExp_of_le (𝓕.mono hrs) (𝓕.le s)).symm
    _ =ᵐ[μ] μ[(0 : Ω → ℝ) | 𝓕 r] :=
      condExp_congr_ae (condExp_bounded_mul_increment hB hst hφ hC)
    _ = 0 := condExp_zero

/-- Conditional projection of one bounded predictable step onto an arbitrary
Brownian filtration is its actual truncated increment. -/
theorem condExp_bounded_mul_increment_clamp {u v : ℝ≥0} (huv : u ≤ v)
    (r : ℝ≥0) {φ : Ω → ℝ} (hφ : StronglyMeasurable[𝓕 u] φ) {C : ℝ}
    (hC : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) :
    μ[(φ * (B v - B u)) | 𝓕 r]
      =ᵐ[μ] φ * (B (min v r) - B (min u r)) := by
  by_cases hru : r ≤ u
  · simpa only [min_eq_right hru, min_eq_right (hru.trans huv), sub_self, mul_zero]
      using condExp_bounded_mul_increment_of_le hB hru huv hφ hC
  have hur : u ≤ r := (not_le.mp hru).le
  have hφr : StronglyMeasurable[𝓕 r] φ := hφ.mono (𝓕.mono hur)
  by_cases hvr : v ≤ r
  · rw [min_eq_left hvr, min_eq_left hur]
    exact (condExp_of_stronglyMeasurable (𝓕.le r)
      (hφr.mul (((hB.stronglyAdapted v).mono (𝓕.mono hvr)).sub
        ((hB.stronglyAdapted u).mono (𝓕.mono hur))))
      (integrable_bounded_mul_increment hB hφ hC)).eventuallyEq
  have hrv : r ≤ v := (not_le.mp hvr).le
  rw [min_eq_right hrv, min_eq_left hur]
  have hsplit : φ * (B v - B u) = φ * (B v - B r) + φ * (B r - B u) := by
    ext ω
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsplit]
  have hbefore : μ[(φ * (B r - B u)) | 𝓕 r] = φ * (B r - B u) :=
    condExp_of_stronglyMeasurable (𝓕.le r)
      (hφr.mul ((hB.stronglyAdapted r).sub
        ((hB.stronglyAdapted u).mono (𝓕.mono hur))))
      (integrable_bounded_mul_increment hB hφ hC)
  have hadd := condExp_add (integrable_bounded_mul_increment hB (t := v) hφr hC)
    (integrable_bounded_mul_increment hB (t := r) hφ hC) (𝓕 r)
  filter_upwards [hadd, condExp_bounded_mul_increment hB hrv hφr hC] with ω ha hz
  simpa only [hbefore, Pi.add_apply, hz, Pi.zero_apply, zero_add] using ha

end ItoPort.FilteredBrownianBridge
