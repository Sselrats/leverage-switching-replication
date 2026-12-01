import Switching.CompactBalance
import Switching.SmoothCutoff
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Determining positive-state finite measures by the actual compact tests

For each open interval we construct smooth test functions supported in the
positive half-line, bounded between zero and one, and converging to its
indicator at every positive state. The endpoints themselves have value
zero, so no assumption that the measures are atomless is needed.

Dominated convergence then determines the measures of open intervals.
The rational-interval measure extensionality theorem gives equality of
the entire measures. No density, convolution, or unproved approximation
principle is assumed.
-/

noncomputable section

namespace Switching.CompactMeasureDetermination

open Set Filter MeasureTheory
open scoped Topology

/-- The cutoff supplies positive compact support; the other two factors
approximate the strict lower and upper interval inequalities. -/
def intervalApprox (a b : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  SmoothCutoff.cutoff N x *
    (SmoothCutoff.profile (SmoothCutoff.scale N * (x - a)) *
      SmoothCutoff.profile (SmoothCutoff.scale N * (b - x)))

theorem intervalApprox_smooth (a b : ℝ) (N : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (intervalApprox a b N) :=
  (SmoothCutoff.cutoff_smooth N).mul
    ((SmoothCutoff.profile_smooth.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      (SmoothCutoff.profile_smooth.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id))))

theorem intervalApprox_support (a b : ℝ) (N : ℕ) :
    tsupport (intervalApprox a b N) ⊆ tsupport (SmoothCutoff.cutoff N) :=
  tsupport_mul_subset_left

theorem intervalApprox_compact (a b : ℝ) (N : ℕ) :
    HasCompactSupport (intervalApprox a b N) :=
  (SmoothCutoff.cutoff_hasCompactSupport N).mul_right

theorem intervalApprox_positive_support (a b : ℝ) (N : ℕ) :
    tsupport (intervalApprox a b N) ⊆ Ioi 0 :=
  (intervalApprox_support a b N).trans (SmoothCutoff.cutoff_support_positive N)

/-- Every member is an actual test accepted by `CompactBalance.Satisfies`. -/
def intervalTest (a b : ℝ) (N : ℕ) : CompactBalance.TestFunction where
  toFun := intervalApprox a b N
  smooth := intervalApprox_smooth a b N
  compact := intervalApprox_compact a b N
  positive := intervalApprox_positive_support a b N

theorem intervalApprox_nonneg (a b : ℝ) (N : ℕ) (x : ℝ) :
    0 ≤ intervalApprox a b N x :=
  mul_nonneg (SmoothCutoff.cutoff_nonneg N x)
    (mul_nonneg (SmoothCutoff.profile_nonneg _) (SmoothCutoff.profile_nonneg _))

theorem intervalApprox_le_one (a b : ℝ) (N : ℕ) (x : ℝ) :
    intervalApprox a b N x ≤ 1 := by
  have hp : SmoothCutoff.profile (SmoothCutoff.scale N * (x - a)) *
      SmoothCutoff.profile (SmoothCutoff.scale N * (b - x)) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (SmoothCutoff.profile_le_one _)
      (SmoothCutoff.profile_le_one _) (SmoothCutoff.profile_nonneg _) zero_le_one
  exact (mul_le_mul_of_nonneg_left hp (SmoothCutoff.cutoff_nonneg N x)).trans
    (by simpa only [mul_one] using SmoothCutoff.cutoff_le_one N x)

theorem intervalApprox_abs_le_one (a b : ℝ) (N : ℕ) (x : ℝ) :
    |intervalApprox a b N x| ≤ 1 := by
  rw [abs_of_nonneg (intervalApprox_nonneg a b N x)]
  exact intervalApprox_le_one a b N x

theorem profile_scaled_eventually_one {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N in atTop, SmoothCutoff.profile (SmoothCutoff.scale N * r) = 1 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / r)
  filter_upwards [eventually_ge_atTop K] with N hN
  have hs : 2 / r < SmoothCutoff.scale N := by
    have hcast : (K : ℝ) ≤ N := by exact_mod_cast hN
    unfold SmoothCutoff.scale
    linarith
  apply SmoothCutoff.profile_one
  have := (div_lt_iff₀ hr).mp hs
  nlinarith

theorem profile_scaled_tendsto_one {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N => SmoothCutoff.profile (SmoothCutoff.scale N * r)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [profile_scaled_eventually_one hr] with N hN
  exact hN.symm

/-- In particular this includes the interval endpoints, even when either
endpoint carries an atom of the measure. -/
theorem intervalApprox_zero_of_not_mem (a b : ℝ) (N : ℕ) {x : ℝ}
    (hx : x ∉ Ioo a b) : intervalApprox a b N x = 0 := by
  have hcases : x ≤ a ∨ b ≤ x := by simpa only [mem_Ioo, not_and_or, not_lt] using hx
  rcases hcases with hl | hu
  · have hzero : SmoothCutoff.profile (SmoothCutoff.scale N * (x - a)) = 0 := by
      apply SmoothCutoff.profile_zero
      have hs := SmoothCutoff.scale_pos N
      nlinarith
    simp [intervalApprox, hzero]
  · have hzero : SmoothCutoff.profile (SmoothCutoff.scale N * (b - x)) = 0 := by
      apply SmoothCutoff.profile_zero
      have hs := SmoothCutoff.scale_pos N
      nlinarith
    simp [intervalApprox, hzero]

theorem intervalApprox_tendsto (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N => intervalApprox a b N x) atTop
      (𝓝 ((Ioo a b).indicator (fun _ : ℝ => (1 : ℝ)) x)) := by
  by_cases hmem : x ∈ Ioo a b
  · rw [indicator_of_mem hmem]
    have hleft := profile_scaled_tendsto_one (sub_pos.mpr hmem.1)
    have hright := profile_scaled_tendsto_one (sub_pos.mpr hmem.2)
    simpa only [intervalApprox, mul_one] using
      (SmoothCutoff.tendsto_cutoff hx).mul (hleft.mul hright)
  · rw [indicator_of_notMem hmem]
    simpa only [intervalApprox_zero_of_not_mem a b _ hmem] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))

/-- Finite-measure dominated convergence recovers the real-valued mass of
each interval from the smooth compact tests. -/
theorem integral_intervalApprox_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) (a b : ℝ) :
    Tendsto (fun N => ∫ x, intervalApprox a b N x ∂μ) atTop (𝓝 (μ.real (Ioo a b))) := by
  rw [← integral_indicator_one (μ := μ) measurableSet_Ioo]
  apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    (fun N => (intervalApprox_smooth a b N (n := 0)).continuous.aestronglyMeasurable)
    (integrable_const 1)
  · intro N
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using intervalApprox_abs_le_one a b N x
  · filter_upwards [hpos] with x hx
    exact intervalApprox_tendsto a b hx

theorem measure_Ioo_eq_of_compact_tests {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (htest : ∀ φ : CompactBalance.TestFunction, (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν)
    (a b : ℝ) : μ (Ioo a b) = ν (Ioo a b) := by
  have heq : (fun N => ∫ x, intervalApprox a b N x ∂μ) =
      (fun N => ∫ x, intervalApprox a b N x ∂ν) := by
    funext N
    exact htest (intervalTest a b N)
  have hlim := integral_intervalApprox_tendsto μ hμ a b
  rw [heq] at hlim
  have hreal := tendsto_nhds_unique hlim (integral_intervalApprox_tendsto ν hν a b)
  exact (measureReal_eq_measureReal_iff (μ := μ) (ν := ν)).mp hreal

/-- The manuscript's actual positive compact C2 tests determine a finite
measure supported on the positive half-line. -/
theorem measure_eq_of_compact_tests {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (htest : ∀ φ : CompactBalance.TestFunction, (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) : μ = ν := by
  apply Real.measure_ext_Ioo_rat
  intro a b
  exact measure_Ioo_eq_of_compact_tests hμ hν htest a b

end Switching.CompactMeasureDetermination

end
