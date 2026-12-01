import ItoPort.SingletonOccupation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform interval occupation bounds from smooth barriers

The smooth absolute-value identity bounds curvature uniformly in its center.
On an interval of radius ε its curvature is at least 1/(8ε), so the same
identity controls masked occupation of whole intervals, not only singletons.
-/

noncomputable section
namespace ItoPort.BarrierOccupationBound
open MeasureTheory Set Filter
open SmoothAbsBarrier SingletonOccupation
open scoped Topology

theorem value_sub_le (c x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    value c ε y - value c ε x ≤ |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (s := (univ : Set ℝ))
    (fun z _ => (hasDerivAt_value c z hε).differentiableAt)
    (fun z _ => by simpa [deriv_value c z hε] using slope_abs_le_one c z hε)
    convex_univ (mem_univ x) (mem_univ y)
  exact (le_abs_self _).trans (by simpa using h)

theorem interval_le_curvature {c ε x : ℝ} (hε : 0 < ε)
    (hx : |x - c| ≤ ε) : 1 ≤ 8 * ε * curvature c ε x := by
  have hv := value_pos c x hε
  have hve : value c ε x ≤ 2 * ε :=
    (value_le_abs_add c x hε.le).trans (by linarith)
  have hp := pow_le_pow_left₀ hv.le hve 3
  unfold curvature
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hv 3)).2
  nlinarith

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {ν : Measure A} {μ : Measure Ω} [IsFiniteMeasure ν] [IsProbabilityMeasure μ]

/-- The curvature bound is independent of the center and smoothing radius. -/
theorem curvature_expectation_le (c x₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {X drift variance : A → ℝ} {Y : Ω → ℝ} {B Q R : ℝ}
    (hX : Measurable X) (hd : Measurable drift) (hq : Measurable variance)
    (hY : Measurable Y) (hdb : ∀ᵐ z ∂ν, |drift z| ≤ B)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q)
    (hYb : ∀ᵐ ω ∂μ, |Y ω - x₀| ≤ R)
    (hIto : (∫ ω, value c ε (Y ω) ∂μ) =
      value c ε x₀ + ∫ z, generator c ε X drift variance z ∂ν) :
    (∫ z, curvature c ε (X z) * variance z ∂ν) ≤
      2 * (R + B * ν.real univ) := by
  have hdi := drift_integrable c hε hX hd hdb
  have hqi := curvature_integrable c hε hX hq hqb
  have hYc : ∀ᵐ ω ∂μ, |Y ω - c| ≤ R + |x₀ - c| := by
    filter_upwards [hYb] with ω hω
    calc
      |Y ω - c| = |(Y ω - x₀) + (x₀ - c)| := by congr 1; ring
      _ ≤ |Y ω - x₀| + |x₀ - c| := abs_add_le _ _
      _ ≤ R + |x₀ - c| := by linarith
  have hupper : (∫ ω, value c ε (Y ω) ∂μ) ≤ value c ε x₀ + R := by
    calc
      _ ≤ ∫ _, value c ε x₀ + R ∂μ :=
        integral_mono_ae (terminal_integrable c hε hY hYc) (integrable_const _) (by
          filter_upwards [hYb] with ω hω
          have he := value_sub_le c x₀ (Y ω) hε
          linarith)
      _ = value c ε x₀ + R := by simp
  have hlower : -(B * ν.real univ) ≤ ∫ z, slope c ε (X z) * drift z ∂ν := by
    calc
      _ = ∫ _, -B ∂ν := by simp [integral_const, smul_eq_mul]; ring
      _ ≤ _ := integral_mono_ae (integrable_const _) hdi (by
        filter_upwards [hdb] with z hz
        have hbound : |slope c ε (X z) * drift z| ≤ B := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right (slope_abs_le_one c (X z) hε)
            (abs_nonneg (drift z))).trans (by simpa using hz)
        exact (abs_le.mp hbound).1)
  simp only [generator] at hIto
  rw [integral_add hdi (hqi.const_mul (1 / 2)), integral_const_mul] at hIto
  linarith

/-- The actual measure of any event lying in the radius-ε state interval. -/
theorem event_measure_le_curvature {c ε v Q : ℝ} (hε : 0 < ε)
    {X variance : A → ℝ} (hX : Measurable X) (hq : Measurable variance)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q)
    {E : Set A} (hE : MeasurableSet E)
    (hinterval : ∀ z ∈ E, |X z - c| ≤ ε)
    (hnd : ∀ᵐ z ∂ν, z ∈ E → v ≤ variance z) :
    v * ν.real E ≤ 8 * ε * ∫ z, curvature c ε (X z) * variance z ∂ν := by
  rw [← integral_indicator_one hE, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((integrable_const (1 : ℝ)).indicator hE |>.const_mul v)
    ((curvature_integrable c hε hX hq hqb).const_mul (8 * ε))
  filter_upwards [hqb, hnd] with z hqz hnz
  by_cases hz : z ∈ E
  · simp only [indicator_of_mem hz, mul_one]
    calc
      v ≤ variance z := hnz hz
      _ ≤ (8 * ε * curvature c ε (X z)) * variance z := by
        simpa using mul_le_mul_of_nonneg_right (interval_le_curvature hε (hinterval z hz)) hqz.1
      _ = 8 * ε * (curvature c ε (X z) * variance z) := by ring
  · simp only [indicator_of_notMem hz, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (curvature_nonneg _ _ _) hqz.1)

/-- A linear-radius occupation estimate obtained from the Itô identity. -/
theorem event_measure_le (c x₀ : ℝ) {ε v : ℝ} (hε : 0 < ε) (hv : 0 < v)
    {X drift variance : A → ℝ} {Y : Ω → ℝ} {B Q R : ℝ}
    (hX : Measurable X) (hd : Measurable drift) (hq : Measurable variance)
    (hY : Measurable Y) (hdb : ∀ᵐ z ∂ν, |drift z| ≤ B)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q)
    (hYb : ∀ᵐ ω ∂μ, |Y ω - x₀| ≤ R)
    (hIto : (∫ ω, value c ε (Y ω) ∂μ) =
      value c ε x₀ + ∫ z, generator c ε X drift variance z ∂ν)
    {E : Set A} (hE : MeasurableSet E)
    (hinterval : ∀ z ∈ E, |X z - c| ≤ ε)
    (hnd : ∀ᵐ z ∂ν, z ∈ E → v ≤ variance z) :
    ν.real E ≤ (16 * (R + B * ν.real univ) / v) * ε := by
  have he := event_measure_le_curvature hε hX hq hqb hE hinterval hnd
  have hb := curvature_expectation_le c x₀ hε hX hd hq hY hdb hqb hYb hIto
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 8 * ε by positivity)
  apply (mul_le_mul_iff_right₀ hv).mp
  calc
    v * ν.real E ≤ 8 * ε * (2 * (R + B * ν.real univ)) := he.trans hm
    _ = v * ((16 * (R + B * ν.real univ) / v) * ε) := by field_simp; ring

end ItoPort.BarrierOccupationBound
