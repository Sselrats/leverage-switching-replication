import Switching.SmoothPositivePart
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth approximation of a matched pair of slopes

The entrance slope is globally C1 and the tail slope is C1 on the positive
half-line. They agree at a positive joining point. An explicit smooth
transition produces C2 primitives without evaluating tail regularity at
the origin. Away from the joining point the slopes eventually agree on
a neighborhood, including their derivatives.
-/

noncomputable section
namespace Switching.SmoothGlue
open MeasureTheory Set Filter
open scoped Topology

def slope (A B : ℝ → ℝ) (r x : ℝ) : ℝ := if x ≤ r then A x else B x
def primitive (A B : ℝ → ℝ) (r x : ℝ) : ℝ := ∫ y in 0..x, slope A B r y
def approxSlope (M : ℕ) (A B : ℝ → ℝ) (r x : ℝ) : ℝ :=
  A x + (B x - A x) * SmoothCutoff.profile (SmoothCutoff.scale M * (x - r))
def approxPrimitive (M : ℕ) (A B : ℝ → ℝ) (r x : ℝ) : ℝ :=
  ∫ y in 0..x, approxSlope M A B r y

theorem approxSlope_eq_left {r x : ℝ} (M : ℕ) (A B : ℝ → ℝ) (hx : x ≤ r) :
    approxSlope M A B r x = A x := by
  have hz : SmoothCutoff.scale M * (x - r) ≤ 1 :=
    (mul_nonpos_of_nonneg_of_nonpos (SmoothCutoff.scale_pos M).le (sub_nonpos.mpr hx)).trans
      zero_le_one
  simp only [approxSlope, SmoothCutoff.profile_zero hz, mul_zero, add_zero]

theorem approxSlope_eq_right {r x : ℝ} (M : ℕ) (A B : ℝ → ℝ)
    (hx : r + 2 / SmoothCutoff.scale M ≤ x) : approxSlope M A B r x = B x := by
  have hz : 2 ≤ SmoothCutoff.scale M * (x - r) := by
    have h := (div_le_iff₀ (SmoothCutoff.scale_pos M)).mp
      (show 2 / SmoothCutoff.scale M ≤ x - r by linarith)
    nlinarith
  rw [approxSlope, SmoothCutoff.profile_one hz]
  ring

theorem slope_continuous {A B : ℝ → ℝ} {r : ℝ}
    (hA : Continuous A) (hB : ContinuousOn B (Ioi 0)) (hr : 0 < r) (hab : A r = B r) :
    Continuous (slope A B r) := by
  apply continuous_if
  · intro x hx
    have hx' : x = r := by simpa only [show {x : ℝ | x ≤ r} = Iic r from rfl,
      frontier_Iic, mem_singleton_iff] using hx
    simpa only [hx'] using hab
  · exact hA.continuousOn
  · have heq : {x : ℝ | ¬ x ≤ r} = Ioi r := by ext x; simp
    rw [heq, closure_Ioi]
    exact hB.mono fun _ hx => hr.trans_le hx

theorem primitive_hasDerivAt {A B : ℝ → ℝ} {r : ℝ}
    (hA : Continuous A) (hB : ContinuousOn B (Ioi 0)) (hr : 0 < r) (hab : A r = B r)
    (x : ℝ) : HasDerivAt (primitive A B r) (slope A B r x) x := by
  have hc := slope_continuous hA hB hr hab
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_deriv {A B : ℝ → ℝ} {r : ℝ}
    (hA : Continuous A) (hB : ContinuousOn B (Ioi 0)) (hr : 0 < r) (hab : A r = B r) :
    deriv (primitive A B r) = slope A B r :=
  funext fun x => (primitive_hasDerivAt hA hB hr hab x).deriv

theorem approxSlope_contDiffAt {A B : ℝ → ℝ} {r x : ℝ}
    (M : ℕ) (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) : ContDiffAt ℝ 1 (approxSlope M A B r) x := by
  by_cases hx : 0 < x
  · exact hA.contDiffAt.add (((hB.contDiffAt (isOpen_Ioi.mem_nhds hx)).sub hA.contDiffAt).mul
      (SmoothCutoff.profile_smooth.contDiffAt.comp x
        (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))))
  · apply hA.contDiffAt.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (lt_of_le_of_lt (le_of_not_gt hx) hr)] with y hy
    exact approxSlope_eq_left M A B hy.le

theorem approxSlope_contDiff {A B : ℝ → ℝ} {r : ℝ}
    (M : ℕ) (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r) :
    ContDiff ℝ 1 (approxSlope M A B r) :=
  contDiff_iff_contDiffAt.mpr fun _ => approxSlope_contDiffAt M hA hB hr

theorem approxPrimitive_hasDerivAt {A B : ℝ → ℝ} {r : ℝ}
    (M : ℕ) (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r)
    (x : ℝ) : HasDerivAt (approxPrimitive M A B r) (approxSlope M A B r x) x := by
  have hc := (approxSlope_contDiff M hA hB hr).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem approxPrimitive_deriv {A B : ℝ → ℝ} {r : ℝ}
    (M : ℕ) (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r) :
    deriv (approxPrimitive M A B r) = approxSlope M A B r :=
  funext fun x => (approxPrimitive_hasDerivAt M hA hB hr x).deriv

theorem approxPrimitive_contDiff_two {A B : ℝ → ℝ} {r : ℝ}
    (M : ℕ) (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r) :
    ContDiff ℝ 2 (approxPrimitive M A B r) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (approxPrimitive_hasDerivAt M hA hB hr x).differentiableAt, by norm_num, ?_⟩
  rw [approxPrimitive_deriv M hA hB hr]
  exact approxSlope_contDiff M hA hB hr

theorem eventually_locally_eq {r x : ℝ} (A B : ℝ → ℝ) (hne : x ≠ r) :
    ∀ᶠ M : ℕ in atTop, approxSlope M A B r =ᶠ[𝓝 x] slope A B r := by
  rcases lt_or_gt_of_ne hne with hxr | hrx
  · apply Eventually.of_forall
    intro M
    filter_upwards [eventually_lt_nhds hxr] with y hy
    rw [approxSlope_eq_left M A B hy.le, slope, ite_eq_left hy.le]
  · obtain ⟨K, hK⟩ := exists_nat_gt (2 / (x - r))
    filter_upwards [eventually_ge_atTop K] with M hM
    have ht : 2 / (x - r) < SmoothCutoff.scale M := by
      have hc : (K : ℝ) ≤ M := by exact_mod_cast hM
      unfold SmoothCutoff.scale
      linarith
    have hxM : r + 2 / SmoothCutoff.scale M < x := by
      have hh := (div_lt_iff₀ (sub_pos.mpr hrx)).mp ht
      have : 2 / SmoothCutoff.scale M < x - r :=
        (div_lt_iff₀ (SmoothCutoff.scale_pos M)).mpr (by nlinarith)
      linarith
    filter_upwards [eventually_gt_nhds hxM] with y hy
    have hry : r < y := by
      have := div_pos (by norm_num : (0 : ℝ) < 2) (SmoothCutoff.scale_pos M)
      linarith
    rw [approxSlope_eq_right M A B hy.le, slope, ite_eq_right (not_le_of_gt hry)]

theorem approxSlope_tendsto (A B : ℝ → ℝ) (r x : ℝ) :
    Tendsto (fun M => approxSlope M A B r x) atTop (𝓝 (slope A B r x)) := by
  by_cases hx : x = r
  · subst x
    simpa only [approxSlope_eq_left (hx := le_rfl), slope, ite_eq_left le_rfl] using
      (tendsto_const_nhds (x := A r) (f := atTop))
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_locally_eq A B hx] with M hM
    exact hM.self_of_nhds.symm

theorem approxSlope_eq_using_slope (M : ℕ) (A B : ℝ → ℝ) (r x : ℝ) :
    approxSlope M A B r x = A x + (slope A B r x - A x) *
      SmoothCutoff.profile (SmoothCutoff.scale M * (x - r)) := by
  by_cases hx : x ≤ r
  · rw [approxSlope_eq_left M A B hx, slope, ite_eq_left hx, sub_self, zero_mul, add_zero]
  · rw [slope, ite_eq_right hx]
    rfl

theorem approxSlope_abs_le (M : ℕ) (A B : ℝ → ℝ) (r x : ℝ) :
    |approxSlope M A B r x| ≤ 2 * |A x| + |slope A B r x| := by
  rw [approxSlope_eq_using_slope]
  apply (abs_add_le _ _).trans
  have hp : |SmoothCutoff.profile (SmoothCutoff.scale M * (x - r))| ≤ 1 := by
    rw [abs_of_nonneg (SmoothCutoff.profile_nonneg _)]
    exact SmoothCutoff.profile_le_one _
  have hm := mul_le_mul_of_nonneg_left hp (abs_nonneg (slope A B r x - A x))
  rw [← abs_mul, mul_one] at hm
  have hd := abs_sub_le (slope A B r x) 0 (A x)
  simp only [sub_zero, zero_sub, abs_neg] at hd
  linarith

theorem approxPrimitive_tendsto {A B : ℝ → ℝ} {r : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r)
    (hab : A r = B r) (x : ℝ) :
    Tendsto (fun M => approxPrimitive M A B r x) atTop (𝓝 (primitive A B r x)) := by
  have hc := slope_continuous hA.continuous hB.continuousOn hr hab
  have hD : ∀ a b, Tendsto (fun M => ∫ y in Ioc a b, approxSlope M A B r y) atTop
      (𝓝 (∫ y in Ioc a b, slope A B r y)) := by
    intro a b
    apply tendsto_integral_of_dominated_convergence (fun y => 2 * |A y| + |slope A B r y|)
    · intro M
      exact (approxSlope_contDiff M hA hB hr).continuous.aestronglyMeasurable
    · exact (((continuous_const.mul hA.continuous.abs).add hc.abs).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · intro M
      exact Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs] using approxSlope_abs_le M A B r y
    · exact Eventually.of_forall (approxSlope_tendsto A B r)
  by_cases hx : 0 ≤ x
  · simpa only [approxPrimitive, primitive, intervalIntegral.integral_of_le hx] using hD 0 x
  · simpa only [approxPrimitive, primitive, intervalIntegral.integral_of_ge (le_of_not_ge hx)] using
      (hD x 0).neg

theorem eventually_second_deriv_eq {A B : ℝ → ℝ} {r x : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r)
    (hab : A r = B r) (hne : x ≠ r) :
    ∀ᶠ M : ℕ in atTop,
      deriv (deriv (approxPrimitive M A B r)) x = deriv (deriv (primitive A B r)) x := by
  filter_upwards [eventually_locally_eq A B hne] with M hM
  rw [approxPrimitive_deriv M hA hB hr, primitive_deriv hA.continuous hB.continuousOn hr hab]
  exact hM.deriv_eq

end Switching.SmoothGlue
end
