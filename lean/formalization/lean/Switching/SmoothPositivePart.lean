import Switching.SmoothCutoff

/-!
# Smooth approximation of the positive part

The approximation `r * profile ((M+2)*r)` is used to extend the compact
C2 test identities to the manuscript's C1,1 integral biases. It does not
change the definition of those biases or the manuscript's control problem.

The value error is uniformly at most `2/(M+2)`, all first derivatives
have a common finite bound, and away from zero the approximations are
eventually locally identical to the positive part. These statements
construct the approximation and its convergence, rather than postulating
an approximating sequence or its properties.
-/

noncomputable section

namespace Switching.SmoothPositivePart

open Set Filter
open scoped Topology

def approx (M : ℕ) (r : ℝ) : ℝ :=
  r * SmoothCutoff.profile (SmoothCutoff.scale M * r)

theorem approx_smooth (M : ℕ) {n : ℕ∞} : ContDiff ℝ n (approx M) :=
  contDiff_id.mul (SmoothCutoff.profile_smooth.comp (contDiff_const.mul contDiff_id))

theorem approx_continuous (M : ℕ) : Continuous (approx M) :=
  (approx_smooth M (n := 0)).continuous

@[simp] theorem approx_zero (M : ℕ) : approx M 0 = 0 := by simp [approx]

theorem approx_eq_zero_of_le {M : ℕ} {r : ℝ}
    (hr : r ≤ 1 / SmoothCutoff.scale M) : approx M r = 0 := by
  have hs := (le_div_iff₀ (SmoothCutoff.scale_pos M)).mp hr
  simp [approx, SmoothCutoff.profile_zero (by nlinarith : SmoothCutoff.scale M * r ≤ 1)]

theorem approx_eq_zero_of_nonpos (M : ℕ) {r : ℝ} (hr : r ≤ 0) : approx M r = 0 :=
  approx_eq_zero_of_le (hr.trans (div_nonneg zero_le_one (SmoothCutoff.scale_pos M).le))

theorem approx_eq_self_of_le {M : ℕ} {r : ℝ}
    (hr : 2 / SmoothCutoff.scale M ≤ r) : approx M r = r := by
  have hs := (div_le_iff₀ (SmoothCutoff.scale_pos M)).mp hr
  simp [approx, SmoothCutoff.profile_one (by nlinarith : 2 ≤ SmoothCutoff.scale M * r)]

theorem approx_nonneg (M : ℕ) (r : ℝ) : 0 ≤ approx M r := by
  by_cases hr : 0 ≤ r
  · exact mul_nonneg hr (SmoothCutoff.profile_nonneg _)
  · rw [approx_eq_zero_of_nonpos M (le_of_not_ge hr)]

theorem approx_le_positivePart (M : ℕ) (r : ℝ) : approx M r ≤ max r 0 := by
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
    exact (mul_le_mul_of_nonneg_left (SmoothCutoff.profile_le_one _) hr).trans_eq (mul_one r)
  · rw [approx_eq_zero_of_nonpos M (le_of_not_ge hr)]
    exact le_max_right _ _

/-- Global uniform error, including at the clipping point. -/
theorem approx_abs_sub_le (M : ℕ) (r : ℝ) :
    |approx M r - max r 0| ≤ 2 / SmoothCutoff.scale M := by
  have herr : 0 ≤ 2 / SmoothCutoff.scale M :=
    div_nonneg (by norm_num) (SmoothCutoff.scale_pos M).le
  by_cases hr : r ≤ 0
  · simpa only [approx_eq_zero_of_nonpos M hr, max_eq_right hr, sub_self, abs_zero] using herr
  · have hrpos : 0 < r := lt_of_not_ge hr
    by_cases hlarge : 2 / SmoothCutoff.scale M ≤ r
    · simpa only [approx_eq_self_of_le hlarge, max_eq_left hrpos.le, sub_self, abs_zero] using herr
    · rw [abs_of_nonpos (sub_nonpos.mpr (approx_le_positivePart M r)), max_eq_left hrpos.le]
      have hsmall := le_of_not_ge hlarge
      have hp := approx_nonneg M r
      linarith

theorem approx_hasDerivAt (M : ℕ) (r : ℝ) :
    HasDerivAt (approx M)
      (SmoothCutoff.profile (SmoothCutoff.scale M * r) +
        (SmoothCutoff.scale M * r) * deriv SmoothCutoff.profile (SmoothCutoff.scale M * r)) r := by
  have hp := ((SmoothCutoff.profile_smooth (n := 1)).differentiable (by norm_num)
    (SmoothCutoff.scale M * r)).hasDerivAt
  have hc := hp.comp r ((hasDerivAt_id r).const_mul (SmoothCutoff.scale M))
  convert (hasDerivAt_id r).mul hc using 1
  · rfl
  · dsimp
    ring

/-- The same weighted profile bound gives a bound independent of M. -/
theorem approx_deriv_abs_le {B : ℝ}
    (hB : ∀ r : ℝ, |r * deriv SmoothCutoff.profile r| ≤ B) (M : ℕ) (r : ℝ) :
    |deriv (approx M) r| ≤ 1 + B := by
  rw [(approx_hasDerivAt M r).deriv]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (hB _)
  rw [abs_of_nonneg (SmoothCutoff.profile_nonneg _)]
  exact SmoothCutoff.profile_le_one _

theorem exists_derivative_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ M r, |deriv (approx M) r| ≤ C := by
  obtain ⟨B, hB, hd, _⟩ := SmoothCutoff.exists_profile_derivative_bound
  exact ⟨1 + B, by positivity, approx_deriv_abs_le hd⟩

/-- Outside the clipping point, the approximations eventually agree on a
whole neighborhood, so their local derivative behavior agrees as well. -/
theorem eventually_locally_eq_positivePart {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ M in atTop, approx M =ᶠ[𝓝 r] (fun y => max y 0) := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · apply Eventually.of_forall
    intro M
    filter_upwards [eventually_lt_nhds hneg] with y hy
    rw [approx_eq_zero_of_nonpos M hy.le, max_eq_right hy.le]
  · obtain ⟨K, hK⟩ := exists_nat_gt (2 / r)
    filter_upwards [eventually_ge_atTop K] with M hM
    have ht : 2 / r < SmoothCutoff.scale M := by
      have hcast : (K : ℝ) ≤ M := by exact_mod_cast hM
      unfold SmoothCutoff.scale
      linarith
    have hthreshold : 2 / SmoothCutoff.scale M < r := by
      apply (div_lt_iff₀ (SmoothCutoff.scale_pos M)).mpr
      have := (div_lt_iff₀ hpos).mp ht
      nlinarith
    filter_upwards [eventually_gt_nhds hthreshold] with y hy
    have hypos : 0 < y := (div_pos (by norm_num) (SmoothCutoff.scale_pos M)).trans hy
    rw [approx_eq_self_of_le hy.le, max_eq_left hypos.le]

theorem approx_tendsto (r : ℝ) :
    Tendsto (fun M => approx M r) atTop (𝓝 (max r 0)) := by
  by_cases hr : r = 0
  · subst r
    simpa only [approx_zero, max_self] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_locally_eq_positivePart hr] with M hM
    exact hM.self_of_nhds.symm

theorem eventually_deriv_eq_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ M in atTop, deriv (approx M) r = deriv (fun y : ℝ => max y 0) r := by
  filter_upwards [eventually_locally_eq_positivePart hr] with M hM
  exact hM.deriv_eq

theorem deriv_tendsto_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun M => deriv (approx M) r) atTop
      (𝓝 (deriv (fun y : ℝ => max y 0) r)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_deriv_eq_of_ne_zero hr] with M hM
  exact hM.symm

end Switching.SmoothPositivePart

end
