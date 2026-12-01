import Switching.SwitchingCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Concrete smooth cutoffs of the positive half-line

The cutoff is constructed from mathlib's smooth transition, rather than
postulated. It is zero outside `[1/t,2*t]` and one on `[2/t,t]`, where
`t=N+2`. On every positive state it is eventually locally one; thus both
derivatives eventually vanish. The bounds on its weighted derivatives are
uniform in `N`, as required by the Gamma-weighted generator-error argument.
-/

noncomputable section
namespace Switching.SmoothCutoff
open Set Filter MeasureTheory
open scoped Topology

def profile (x : ℝ) : ℝ := Real.smoothTransition (x - 1)

theorem profile_smooth {n : ℕ∞} : ContDiff ℝ n profile :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem profile_nonneg (x : ℝ) : 0 ≤ profile x := Real.smoothTransition.nonneg _
theorem profile_le_one (x : ℝ) : profile x ≤ 1 := Real.smoothTransition.le_one _

theorem profile_zero {x : ℝ} (hx : x ≤ 1) : profile x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem profile_one {x : ℝ} (hx : 2 ≤ x) : profile x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def scale (N : ℕ) : ℝ := N + 2
def cutoff (N : ℕ) (x : ℝ) : ℝ :=
  profile (scale N * x) * (1 - profile (x / scale N))

theorem scale_pos (N : ℕ) : 0 < scale N := by unfold scale; positivity

theorem cutoff_smooth (N : ℕ) {n : ℕ∞} : ContDiff ℝ n (cutoff N) :=
  (profile_smooth.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_const.sub (profile_smooth.comp (contDiff_id.div_const _)))

theorem cutoff_nonneg (N : ℕ) (x : ℝ) : 0 ≤ cutoff N x :=
  mul_nonneg (profile_nonneg _) (sub_nonneg.mpr (profile_le_one _))

theorem cutoff_le_one (N : ℕ) (x : ℝ) : cutoff N x ≤ 1 := by
  apply (mul_le_mul_of_nonneg_right (profile_le_one _) (sub_nonneg.mpr (profile_le_one _))).trans
  simp only [one_mul]
  linarith [profile_nonneg (x / scale N)]

theorem cutoff_abs_le_one (N : ℕ) (x : ℝ) : |cutoff N x| ≤ 1 := by
  rw [abs_of_nonneg (cutoff_nonneg N x)]
  exact cutoff_le_one N x

theorem cutoff_zero_left {N : ℕ} {x : ℝ} (hx : x ≤ 1 / scale N) : cutoff N x = 0 := by
  have h := (le_div_iff₀ (scale_pos N)).mp hx
  simp [cutoff, profile_zero (by nlinarith : scale N * x ≤ 1)]

theorem cutoff_zero_right {N : ℕ} {x : ℝ} (hx : 2 * scale N ≤ x) : cutoff N x = 0 := by
  simp [cutoff, profile_one ((le_div_iff₀ (scale_pos N)).mpr hx)]

theorem cutoff_one {N : ℕ} {x : ℝ}
    (hl : 2 / scale N ≤ x) (hu : x ≤ scale N) : cutoff N x = 1 := by
  have hl' := (div_le_iff₀ (scale_pos N)).mp hl
  have hu' : x / scale N ≤ 1 := (div_le_one (scale_pos N)).mpr hu
  simp [cutoff, profile_one (by nlinarith : 2 ≤ scale N * x), profile_zero hu']

theorem cutoff_support (N : ℕ) : tsupport (cutoff N) ⊆ Icc (1 / scale N) (2 * scale N) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor
  · by_contra h
    exact hx (cutoff_zero_left (le_of_not_ge h))
  · by_contra h
    exact hx (cutoff_zero_right (le_of_not_ge h))

theorem cutoff_hasCompactSupport (N : ℕ) : HasCompactSupport (cutoff N) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_trans (subset_closure) (cutoff_support N))

theorem cutoff_support_positive (N : ℕ) : tsupport (cutoff N) ⊆ Ioi 0 :=
  fun _ hx => lt_of_lt_of_le (div_pos zero_lt_one (scale_pos N)) ((cutoff_support N hx).1)

theorem eventually_locally_one {x : ℝ} (hx : 0 < x) :
    ∀ᶠ N in atTop, cutoff N =ᶠ[𝓝 x] (fun _ => 1) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 / x) x)
  filter_upwards [eventually_ge_atTop K] with N hN
  have hn : max (2 / x) x < scale N := by
    have hcast : (K : ℝ) ≤ N := by exact_mod_cast hN
    unfold scale
    linarith
  have hl : 2 / scale N < x := by
    apply (div_lt_iff₀ (scale_pos N)).mpr
    have := (div_lt_iff₀ hx).mp (lt_of_le_of_lt (le_max_left _ _) hn)
    nlinarith
  have hu : x < scale N := lt_of_le_of_lt (le_max_right _ _) hn
  filter_upwards [Ioo_mem_nhds hl hu] with y hy
  exact cutoff_one hy.1.le hy.2.le

theorem tendsto_cutoff {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N => cutoff N x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_locally_one hx] with N hN
  exact hN.self_of_nhds.symm

theorem eventually_derivatives_zero {x : ℝ} (hx : 0 < x) :
    ∀ᶠ N in atTop, deriv (cutoff N) x = 0 ∧ deriv (deriv (cutoff N)) x = 0 := by
  filter_upwards [eventually_locally_one hx] with N hN
  constructor
  · simpa only [deriv_const] using hN.deriv_eq
  · simpa only [deriv_const, deriv_const'] using hN.deriv.deriv_eq

theorem profile_deriv_support : tsupport (deriv profile) ⊆ Icc (1 : ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  have hz : deriv profile x = 0 := by
    simp only [mem_Icc, not_and_or, not_le] at hn
    rcases hn with hl | hu
    · have h : profile =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [eventually_lt_nhds hl] with y hy
        exact profile_zero hy.le
      simpa only [deriv_const] using h.deriv_eq
    · have h : profile =ᶠ[𝓝 x] (fun _ => 1) := by
        filter_upwards [eventually_gt_nhds hu] with y hy
        exact profile_one hy.le
      simpa only [deriv_const] using h.deriv_eq
  exact hx hz

theorem profile_deriv_hasCompactSupport : HasCompactSupport (deriv profile) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_trans subset_closure profile_deriv_support)

/-- A single finite constant bounds both weighted profile derivatives everywhere. -/
theorem exists_profile_derivative_bound : ∃ C : ℝ, 0 ≤ C ∧
    (∀ x : ℝ, |x * deriv profile x| ≤ C) ∧
    (∀ x : ℝ, |x ^ 2 * deriv (deriv profile) x| ≤ C) := by
  have hc1 : Continuous (deriv profile) := (profile_smooth (n := 1)).continuous_deriv le_rfl
  have hc2 : Continuous (deriv (deriv profile)) :=
    ((profile_smooth (n := 2)).deriv').continuous_deriv le_rfl
  obtain ⟨C₁, hC₁⟩ := (profile_deriv_hasCompactSupport.mul_left
    (f := fun x : ℝ => x)).exists_bound_of_continuous (continuous_id.mul hc1)
  obtain ⟨C₂, hC₂⟩ := (profile_deriv_hasCompactSupport.deriv.mul_left
    (f := fun x : ℝ => x ^ 2)).exists_bound_of_continuous ((continuous_id.pow 2).mul hc2)
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, ?_, ?_⟩
  · intro x
    exact (hC₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro x
    exact (hC₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem cutoff_hasDerivAt (N : ℕ) (x : ℝ) :
    HasDerivAt (cutoff N)
      (scale N * deriv profile (scale N * x) * (1 - profile (x / scale N)) -
        profile (scale N * x) * deriv profile (x / scale N) / scale N) x := by
  have hp (y : ℝ) := ((profile_smooth (n := 1)).differentiable (by norm_num) y).hasDerivAt
  have hl := (hp (scale N * x)).comp x ((hasDerivAt_id x).const_mul (scale N))
  have hr := (hp (x / scale N)).comp x ((hasDerivAt_id x).div_const (scale N))
  convert hl.mul ((hasDerivAt_const x (1 : ℝ)).sub hr) using 1
  · rfl
  · dsimp; ring

theorem cutoff_deriv (N : ℕ) : deriv (cutoff N) = fun x =>
    scale N * deriv profile (scale N * x) * (1 - profile (x / scale N)) -
      profile (scale N * x) * deriv profile (x / scale N) / scale N :=
  funext fun x => (cutoff_hasDerivAt N x).deriv

theorem cutoff_second_hasDerivAt (N : ℕ) (x : ℝ) :
    HasDerivAt (deriv (cutoff N))
      (scale N ^ 2 * deriv (deriv profile) (scale N * x) *
          (1 - profile (x / scale N)) -
        2 * deriv profile (scale N * x) * deriv profile (x / scale N) -
        profile (scale N * x) * deriv (deriv profile) (x / scale N) / scale N ^ 2) x := by
  have hp (y : ℝ) := ((profile_smooth (n := 1)).differentiable (by norm_num) y).hasDerivAt
  have hdC : ContDiff ℝ 1 (deriv profile) := (profile_smooth (n := 2)).deriv'
  have hd (y : ℝ) := (hdC.differentiable (by norm_num) y).hasDerivAt
  have hl := (hp (scale N * x)).comp x ((hasDerivAt_id x).const_mul (scale N))
  have hr := (hp (x / scale N)).comp x ((hasDerivAt_id x).div_const (scale N))
  have hdl := (hd (scale N * x)).comp x ((hasDerivAt_id x).const_mul (scale N))
  have hdr := (hd (x / scale N)).comp x ((hasDerivAt_id x).div_const (scale N))
  rw [cutoff_deriv]
  convert ((hdl.const_mul (scale N)).mul ((hasDerivAt_const x (1 : ℝ)).sub hr)).sub
    ((hl.mul hdr).div_const (scale N)) using 1
  · rfl
  · dsimp
    field_simp [(scale_pos N).ne']
    ring

private theorem profile_abs (x : ℝ) : |profile x| ≤ 1 := by
  rw [abs_of_nonneg (profile_nonneg x)]
  exact profile_le_one x

private theorem one_sub_profile_abs (x : ℝ) : |1 - profile x| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (profile_le_one x))]
  linarith [profile_nonneg x]

/-- Scale-invariant derivative bounds, valid uniformly in the cutoff index. -/
theorem exists_weighted_derivative_bound : ∃ C : ℝ, 0 ≤ C ∧
    (∀ N x, |x * deriv (cutoff N) x| ≤ C) ∧
    (∀ N x, |x ^ 2 * deriv (deriv (cutoff N)) x| ≤ C) := by
  obtain ⟨B, hB, hB₁, hB₂⟩ := exists_profile_derivative_bound
  refine ⟨2 * B + 2 * B ^ 2, by positivity, ?_, ?_⟩
  · intro N x
    have heq : x * deriv (cutoff N) x =
        (scale N * x * deriv profile (scale N * x)) * (1 - profile (x / scale N)) -
        profile (scale N * x) * (x / scale N * deriv profile (x / scale N)) := by
      rw [cutoff_deriv]
      ring
    rw [heq]
    have ha : |(scale N * x * deriv profile (scale N * x)) *
        (1 - profile (x / scale N))| ≤ B := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hB₁ (scale N * x))
        (one_sub_profile_abs (x / scale N)) (abs_nonneg _) hB
    have hb : |profile (scale N * x) *
        (x / scale N * deriv profile (x / scale N))| ≤ B := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (profile_abs (scale N * x))
        (hB₁ (x / scale N)) (abs_nonneg _) zero_le_one
    have ht := abs_sub
      ((scale N * x * deriv profile (scale N * x)) * (1 - profile (x / scale N)))
      (profile (scale N * x) * (x / scale N * deriv profile (x / scale N)))
    nlinarith [sq_nonneg B]
  · intro N x
    have heq : x ^ 2 * deriv (deriv (cutoff N)) x =
        ((scale N * x) ^ 2 * deriv (deriv profile) (scale N * x)) *
          (1 - profile (x / scale N)) -
        2 * (scale N * x * deriv profile (scale N * x)) *
          (x / scale N * deriv profile (x / scale N)) -
        profile (scale N * x) * ((x / scale N) ^ 2 * deriv (deriv profile) (x / scale N)) := by
      rw [(cutoff_second_hasDerivAt N x).deriv]
      field_simp [(scale_pos N).ne']
    rw [heq]
    have ha : |((scale N * x) ^ 2 * deriv (deriv profile) (scale N * x)) *
        (1 - profile (x / scale N))| ≤ B := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hB₂ (scale N * x))
        (one_sub_profile_abs (x / scale N)) (abs_nonneg _) hB
    have hb : |2 * (scale N * x * deriv profile (scale N * x)) *
        (x / scale N * deriv profile (x / scale N))| ≤ 2 * B ^ 2 := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      have h := mul_le_mul (hB₁ (scale N * x)) (hB₁ (x / scale N)) (abs_nonneg _) hB
      nlinarith
    have hc : |profile (scale N * x) *
        ((x / scale N) ^ 2 * deriv (deriv profile) (x / scale N))| ≤ B := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (profile_abs (scale N * x))
        (hB₂ (x / scale N)) (abs_nonneg _) zero_le_one
    apply (abs_sub _ _).trans
    have h := add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) hc
    linarith

end Switching.SmoothCutoff
end
