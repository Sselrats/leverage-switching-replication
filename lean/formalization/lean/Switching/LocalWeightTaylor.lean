import Switching.ParabolicWeightExpansion
import Switching.PairCurveSmooth

/-!
# A quadratic weight remainder from local C2 regularity

The Taylor remainder estimate is proved from `ContDiffAt` rather than
assumed. A local first-order bound on the actual derivative, followed by
the mean-value estimate, yields a quadratic remainder. Odd cancellation
in the symmetric parabolic integral then gives an explicit fifth-order
bound and a one-sided `IsBigO` statement.
-/

noncomputable section
namespace Switching.LocalWeightTaylor
open Set Filter MeasureTheory
open scoped Topology Asymptotics

def taylorRemainder (k : ℝ → ℝ) (x : ℝ) : ℝ := k x - k 0 - deriv k 0 * x

@[simp] theorem taylorRemainder_zero (k : ℝ → ℝ) : taylorRemainder k 0 = 0 := by
  simp [taylorRemainder]

theorem taylorRemainder_hasDerivAt {k : ℝ → ℝ} {x : ℝ} (hk : DifferentiableAt ℝ k x) :
    HasDerivAt (taylorRemainder k) (deriv k x - deriv k 0) x := by
  convert hk.hasDerivAt.sub_const (k 0) |>.sub ((hasDerivAt_id x).const_mul (deriv k 0)) using 1
  · rfl
  · simp

/-- C2 regularity gives a local linear bound on the increment of the
actual first derivative. Only differentiability of that derivative at zero
is used for this estimate. -/
theorem eventually_deriv_increment_bound {k : ℝ → ℝ} (hk : ContDiffAt ℝ 2 k 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), |deriv k x - deriv k 0| ≤ (|deriv (deriv k) 0| + 1) * |x| := by
  have hd : ContDiffAt ℝ 1 (deriv k) 0 := hk.derivWithin (by norm_num)
  have hsmall := hd.differentiableAt_one.hasDerivAt.isLittleO.bound (by norm_num : (0 : ℝ) < 1)
  simp only [Real.norm_eq_abs, sub_zero, smul_eq_mul, one_mul] at hsmall
  filter_upwards [hsmall] with x hx
  calc
    |deriv k x - deriv k 0| = |(deriv k x - deriv k 0 - x * deriv (deriv k) 0) +
        x * deriv (deriv k) 0| := by ring_nf
    _ ≤ |deriv k x - deriv k 0 - x * deriv (deriv k) 0| + |x * deriv (deriv k) 0| := abs_add_le _ _
    _ ≤ |x| + |x| * |deriv (deriv k) 0| := by rw [abs_mul]; exact add_le_add hx le_rfl
    _ = _ := by ring

/-- A closed neighborhood has both continuity and a proved quadratic
Taylor remainder. The coefficient is nonnegative and the slope is the
actual derivative at zero. -/
theorem exists_quadratic_taylor_bound {k : ℝ → ℝ} (hk : ContDiffAt ℝ 2 k 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ContinuousOn k (Icc (-r) r) ∧
      ∀ x : ℝ, |x| ≤ r → |k x - k 0 - deriv k 0 * x| ≤ C * x ^ 2 := by
  have hdiff : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ k x :=
    (hk.eventually (by norm_num)).mono fun _ hh => hh.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp
    (hdiff.and (eventually_deriv_increment_bound hk))
  let r := δ / 2
  let B := |deriv (deriv k) 0| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hloc {x : ℝ} (hx : |x| ≤ r) : DifferentiableAt ℝ k x ∧
      |deriv k x - deriv k 0| ≤ B * |x| := by
    apply hlocal
    simp only [Real.dist_eq, sub_zero]
    exact hx.trans_lt (by dsimp [r]; linarith)
  refine ⟨r, B / 2, hr, by positivity, ?_, ?_⟩
  · intro x hx
    exact (hloc (abs_le.mpr hx)).1.continuousAt.continuousWithinAt
  · intro x hx
    have hybound {y : ℝ} (hy : y ∈ uIcc (0 : ℝ) x) : |y| ≤ r := by
      have hy' : |y| ≤ |x| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hy
      exact hy'.trans hx
    have hRdiff : DifferentiableOn ℝ (taylorRemainder k) (uIcc 0 x) := fun y hy =>
      (taylorRemainder_hasDerivAt (hloc (hybound hy)).1).differentiableAt.differentiableWithinAt
    have hcontrol : ∀ y ∈ uIcc (0 : ℝ) x,
        |deriv (taylorRemainder k) y| ≤ B * |y - 0| := by
      intro y hy
      rw [(taylorRemainder_hasDerivAt (hloc (hybound hy)).1).deriv, sub_zero]
      exact (hloc (hybound hy)).2
    have hrem := PairCurveSmooth.abs_sub_le_quadratic_of_derivative_control hRdiff hcontrol
    simpa only [taylorRemainder_zero, sub_zero, taylorRemainder, mul_zero, sub_self, div_mul_eq_mul_div] using hrem

/-- Every smaller nonnegative symmetric width obeys the explicit fifth
order remainder, with the odd first-order Taylor term integrated out. -/
theorem exists_weighted_integral_bound {k : ℝ → ℝ} (hk : ContDiffAt ℝ 2 k 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ w : ℝ, 0 ≤ w → w ≤ r →
      |(∫ x in (-w)..w, (w ^ 2 - x ^ 2) * k x) - (4 / 3 : ℝ) * k 0 * w ^ 3| ≤
        (4 / 15 : ℝ) * C * w ^ 5 := by
  obtain ⟨r, C, hr, hC, hc, hrem⟩ := exists_quadratic_taylor_bound hk
  refine ⟨r, C, hr, hC, fun w hw hwr => ?_⟩
  apply ParabolicWeightExpansion.integral_remainder_bound (c₁ := deriv k 0) hw
    (hc.mono (Icc_subset_Icc (by linarith) hwr))
  intro x hx
  exact hrem x ((abs_le.mpr hx).trans hwr)

theorem weighted_integral_remainder_isBigO {k : ℝ → ℝ} (hk : ContDiffAt ℝ 2 k 0) :
    (fun w : ℝ => (∫ x in (-w)..w, (w ^ 2 - x ^ 2) * k x) - (4 / 3 : ℝ) * k 0 * w ^ 3)
      =O[𝓝[≥] 0] (fun w : ℝ => w ^ 5) := by
  obtain ⟨r, C, hr, _, hbound⟩ := exists_weighted_integral_bound hk
  apply Asymptotics.IsBigO.of_bound ((4 / 15 : ℝ) * C)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with w hw hwr
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (show 0 ≤ w from hw) 5)] using hbound w hw hwr.le

end Switching.LocalWeightTaylor
end
