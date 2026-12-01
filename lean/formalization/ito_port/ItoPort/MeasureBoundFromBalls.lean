import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Real

/-! # A linear ball bound implies absolute continuity on the real line

This deterministic measure lemma converts an actual occupation estimate
into domination by Lebesgue measure. No transition density is assumed.
-/

noncomputable section
namespace ItoPort.MeasureBoundFromBalls
open MeasureTheory Set Filter Metric EMetric
open scoped ENNReal Topology

theorem measure_le_diameter (μ : Measure ℝ) [IsFiniteMeasure μ]
    {C : ℝ} (hC : 0 ≤ C)
    (hball : ∀ c r : ℝ, 0 < r → μ.real (closedBall c r) ≤ C * r)
    (s : Set ℝ) (hs : ediam s ≠ ⊤) :
    μ s ≤ ENNReal.ofReal C * ediam s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp
  have hreal : μ.real s ≤ C * diam s := by
    have hcont : Continuous (fun ε : ℝ => C * (diam s + ε)) := by fun_prop
    have hl : Tendsto (fun ε : ℝ => C * (diam s + ε)) (𝓝[>] 0)
        (𝓝 (C * diam s)) := by
      simpa using (hcont.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have he : 0 < ε := hε
    have hin : s ⊆ closedBall c (diam s + ε) := by
      intro y hy
      exact mem_closedBall.mpr ((dist_le_diam_of_mem' hs hy hc).trans (by linarith))
    exact (measureReal_mono hin).trans (hball c (diam s + ε) (by
      have := diam_nonneg (s := s)
      linarith))
  have h := ENNReal.ofReal_le_ofReal hreal
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s),
    ENNReal.ofReal_mul hC, diam, ENNReal.ofReal_toReal hs] using h

/-- A finite measure with a uniform O(radius) bound has no Lebesgue-null mass. -/
theorem absolutelyContinuous (μ : Measure ℝ) [IsFiniteMeasure μ]
    {C : ℝ} (hC : 0 < C)
    (hball : ∀ c r : ℝ, 0 < r → μ.real (closedBall c r) ≤ C * r) :
    μ ≪ volume := by
  have hfirst : μ ≤ Measure.mkMetric (fun r => ENNReal.ofReal C * r) := by
    apply Measure.le_mkMetric _ μ 1 zero_lt_one
    intro s hs
    exact measure_le_diameter μ hC.le hball s (ne_top_of_le_ne_top (by simp) hs)
  have hsecond : (Measure.mkMetric (fun r => ENNReal.ofReal C * r) : Measure ℝ) ≤
      ENNReal.ofReal C • Measure.hausdorffMeasure 1 := by
    apply Measure.mkMetric_mono_smul ENNReal.ofReal_ne_top
      (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
    exact Eventually.of_forall (fun r => by simp [Pi.smul_apply, smul_eq_mul])
  apply Measure.absolutelyContinuous_of_le_smul
  simpa only [hausdorffMeasure_real] using hfirst.trans hsecond

end ItoPort.MeasureBoundFromBalls
