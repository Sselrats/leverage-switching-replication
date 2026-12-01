import Switching.SmoothGlue

/-!
# Uniform bounds for the matched-slope smoothing

Matching at the joining point cancels the transition's increasing scale.
The mean value theorem bounds the slope discrepancy by distance to the
join; the weighted smooth-profile derivative bound then gives a single
bound for all second derivatives on each positive compact interval.
-/

noncomputable section
namespace Switching.SmoothGlueBounds
open MeasureTheory Set Filter SmoothGlue
open scoped Topology

theorem approxSlope_locally_left {r x : ℝ} (M : ℕ) (A B : ℝ → ℝ) (hx : x ≤ r) :
    approxSlope M A B r =ᶠ[𝓝 x] A := by
  have hb : x < r + 1 / SmoothCutoff.scale M := by
    have := div_pos zero_lt_one (SmoothCutoff.scale_pos M)
    linarith
  filter_upwards [eventually_lt_nhds hb] with y hy
  have hs : SmoothCutoff.scale M * (y - r) ≤ 1 := by
    have h := (le_div_iff₀ (SmoothCutoff.scale_pos M)).mp
      (show y - r ≤ 1 / SmoothCutoff.scale M by linarith)
    nlinarith
  simp only [approxSlope, SmoothCutoff.profile_zero hs, mul_zero, add_zero]

theorem approxSlope_deriv_of_le {r x : ℝ} (M : ℕ) (A B : ℝ → ℝ) (hx : x ≤ r) :
    deriv (approxSlope M A B r) x = deriv A x :=
  (approxSlope_locally_left M A B hx).deriv_eq

theorem approxSlope_hasDerivAt {A B : ℝ → ℝ} {x : ℝ}
    (M : ℕ) (r : ℝ) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    HasDerivAt (approxSlope M A B r)
      (deriv A x + (deriv B x - deriv A x) *
        SmoothCutoff.profile (SmoothCutoff.scale M * (x - r)) +
        (B x - A x) * SmoothCutoff.scale M *
          deriv SmoothCutoff.profile (SmoothCutoff.scale M * (x - r))) x := by
  have hp := ((SmoothCutoff.profile_smooth (n := 1)).differentiable (by norm_num)
    (SmoothCutoff.scale M * (x - r))).hasDerivAt.comp x
      (((hasDerivAt_id x).sub_const r).const_mul (SmoothCutoff.scale M))
  convert hA.hasDerivAt.add ((hB.hasDerivAt.sub hA.hasDerivAt).mul hp) using 1
  · rfl
  · dsimp
    ring

theorem approxSlope_deriv_abs_le {A B : ℝ → ℝ} {r x K H : ℝ}
    (M : ℕ) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hK : 0 ≤ K) (ha : |deriv A x| ≤ K) (hb : |deriv B x| ≤ K)
    (hd : |B x - A x| ≤ 2 * K * |x - r|)
    (hH : ∀ t, |t * deriv SmoothCutoff.profile t| ≤ H) :
    |deriv (approxSlope M A B r) x| ≤ 3 * K + 2 * K * H := by
  rw [(approxSlope_hasDerivAt M r hA hB).deriv]
  let s := SmoothCutoff.scale M
  have hs : 0 ≤ s := (SmoothCutoff.scale_pos M).le
  have hp : |SmoothCutoff.profile (s * (x - r))| ≤ 1 := by
    rw [abs_of_nonneg (SmoothCutoff.profile_nonneg _)]
    exact SmoothCutoff.profile_le_one _
  have hba : |deriv B x - deriv A x| ≤ 2 * K := by
    have h := abs_sub_le (deriv B x) 0 (deriv A x)
    simp only [sub_zero, zero_sub, abs_neg] at h
    linarith
  have ht : |(deriv B x - deriv A x) * SmoothCutoff.profile (s * (x - r))| ≤ 2 * K := by
    rw [abs_mul]
    exact (mul_le_mul hba hp (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have he : |(B x - A x) * s * deriv SmoothCutoff.profile (s * (x - r))| ≤ 2 * K * H := by
    calc
      _ = |B x - A x| * s * |deriv SmoothCutoff.profile (s * (x - r))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs]
      _ ≤ (2 * K * |x - r|) * s * |deriv SmoothCutoff.profile (s * (x - r))| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hs) (abs_nonneg _)
      _ = 2 * K * |(s * (x - r)) * deriv SmoothCutoff.profile (s * (x - r))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs]
        ring
      _ ≤ 2 * K * H := mul_le_mul_of_nonneg_left (hH _) (by positivity)
  have hsum := abs_add_le (deriv A x)
    ((deriv B x - deriv A x) * SmoothCutoff.profile (s * (x - r)))
  have hsum2 := abs_add_le
    (deriv A x + (deriv B x - deriv A x) * SmoothCutoff.profile (s * (x - r)))
    ((B x - A x) * s * deriv SmoothCutoff.profile (s * (x - r)))
  dsimp only [s] at ht he hsum hsum2
  linarith

theorem exists_second_deriv_bound {A B : ℝ → ℝ} {r a : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r)
    (hab : A r = B r) (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M x, x ∈ Icc a b →
      |deriv (deriv (approxPrimitive M A B r)) x| ≤ C := by
  let Z := Icc (min a r) (max b r)
  have hZ : Z ⊆ Ioi (0 : ℝ) := fun _ hx => (lt_min ha hr).trans_le hx.1
  have hc : ContinuousOn (fun x => |deriv A x| + |deriv B x|) Z :=
    (hA.continuous_deriv le_rfl).abs.continuousOn.add
      ((hB.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).abs.mono hZ)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hd : ∀ x ∈ Z, |deriv A x| ≤ K ∧ |deriv B x| ≤ K := by
    intro x hx
    have h := (hC ⟨x, hx, rfl⟩).trans (le_max_left C 0)
    exact ⟨by linarith [abs_nonneg (deriv B x)], by linarith [abs_nonneg (deriv A x)]⟩
  have hdA : ∀ x, DifferentiableAt ℝ A x := hA.differentiable (by norm_num)
  have hdB : ∀ x ∈ Z, DifferentiableAt ℝ B x := fun x hx =>
    (hB.contDiffAt (isOpen_Ioi.mem_nhds (hZ hx))).differentiableAt (by norm_num)
  obtain ⟨H, hH, hw, _⟩ := SmoothCutoff.exists_profile_derivative_bound
  refine ⟨3 * K + 2 * K * H, by positivity, ?_⟩
  intro M x hx
  have hxZ : x ∈ Z := ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
  rw [approxPrimitive_deriv M hA hB hr]
  by_cases hxr : x ≤ r
  · rw [approxSlope_deriv_of_le M A B hxr]
    have hdAx := (hd x hxZ).1
    nlinarith
  · apply approxSlope_deriv_abs_le M (hdA x) (hdB x hxZ) hK (hd x hxZ).1 (hd x hxZ).2 _ hw
    have hdiff : ∀ y ∈ Z, DifferentiableAt ℝ (fun t => B t - A t) y :=
      fun y hy => (hdB y hy).sub (hdA y)
    have hdiffbound : ∀ y ∈ Z, ‖deriv (fun t => B t - A t) y‖ ≤ 2 * K := by
      intro y hy
      change ‖deriv (B - A) y‖ ≤ 2 * K
      rw [deriv_sub (hdB y hy) (hdA y), Real.norm_eq_abs]
      have h := abs_sub_le (deriv B y) 0 (deriv A y)
      simp only [sub_zero, zero_sub, abs_neg] at h
      linarith [(hd y hy).1, (hd y hy).2]
    have hv := (convex_Icc (min a r) (max b r)).norm_image_sub_le_of_norm_deriv_le
      hdiff hdiffbound (show r ∈ Z from ⟨min_le_right _ _, le_max_right _ _⟩) hxZ
    simpa only [hab, sub_self, sub_zero, Real.norm_eq_abs] using hv

theorem exists_value_deriv_bound {A B : ℝ → ℝ} {r a : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r)
    (hab : A r = B r) (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M x, x ∈ Icc a b →
      |approxPrimitive M A B r x| ≤ C ∧ |deriv (approxPrimitive M A B r) x| ≤ C := by
  have hc := slope_continuous hA.continuous hB.continuousOn hr hab
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image
    ((hA.continuous.abs.add hc.abs).continuousOn (s := Icc 0 (max b 0)))
  let V := max D 0
  have hV : 0 ≤ V := le_max_right _ _
  have hv : ∀ M y, y ∈ Icc 0 (max b 0) → |approxSlope M A B r y| ≤ 3 * V := by
    intro M y hy
    have h := (hD ⟨y, hy, rfl⟩).trans (le_max_left D 0)
    change |A y| + |slope A B r y| ≤ max D 0 at h
    have he := approxSlope_abs_le M A B r y
    dsimp only [V]
    linarith [abs_nonneg (A y), abs_nonneg (slope A B r y)]
  refine ⟨max (3 * V * max b 0) (3 * V), le_trans (by positivity) (le_max_right _ _), ?_⟩
  intro M x hx
  have hx0 := ha.trans_le hx.1
  have hxb : x ≤ max b 0 := hx.2.trans (le_max_left _ _)
  constructor
  · have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := x) (C := 3 * V)
      (f := approxSlope M A B r) (fun y hy => by
        have hy' : y ∈ Ioc 0 x := (uIoc_of_le hx0.le) ▸ hy
        simpa only [Real.norm_eq_abs] using hv M y ⟨hy'.1.le, hy'.2.trans hxb⟩)
    have hi' : |approxPrimitive M A B r x| ≤ 3 * V * x := by
      simpa only [approxPrimitive, Real.norm_eq_abs, sub_zero, abs_of_pos hx0] using hi
    exact (hi'.trans (mul_le_mul_of_nonneg_left hxb (by positivity))).trans (le_max_left _ _)
  · rw [approxPrimitive_deriv M hA hB hr]
    exact (hv M x ⟨hx0.le, hxb⟩).trans (le_max_right _ _)

/-- All three quantities required by the compact-test limiting theorem
have a common bound independent of the smoothing scale. -/
theorem exists_c2_bound {A B : ℝ → ℝ} {r a : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r)
    (hab : A r = B r) (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M x, x ∈ Icc a b →
      |approxPrimitive M A B r x| ≤ C ∧
      |deriv (approxPrimitive M A B r) x| ≤ C ∧
      |deriv (deriv (approxPrimitive M A B r)) x| ≤ C := by
  obtain ⟨C, hC, hc⟩ := exists_value_deriv_bound hA hB hr hab ha b
  obtain ⟨D, hD, hd⟩ := exists_second_deriv_bound hA hB hr hab ha b
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro M x hx
  exact ⟨(hc M x hx).1.trans (le_add_of_nonneg_right hD),
    (hc M x hx).2.trans (le_add_of_nonneg_right hD),
    (hd M x hx).trans (le_add_of_nonneg_left hC)⟩

end Switching.SmoothGlueBounds
end
