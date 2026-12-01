import Switching.SmoothPositivePart
import Switching.HuberPositivePart

/-!
# Explicit C2 approximation of the manuscript's Huber function

The positive-part square is smoothed by the existing compact transition
profile. Its second derivatives have a common bound because the two
weighted derivatives of that profile are bounded. Taking the difference
of two translated squares gives the actual Huber function in the limit.
No approximation, differentiability, or balance conclusion is assumed.
-/

noncomputable section
namespace Switching.SmoothHuberApproximation
open Set Filter
open scoped Topology

def square (M : ℕ) (t : ℝ) : ℝ :=
  t ^ 2 * SmoothCutoff.profile (SmoothCutoff.scale M * t)

def approx (M : ℕ) (cost t : ℝ) : ℝ :=
  (square M (t + HuberPositivePart.epsilon cost) -
    square M (t - HuberPositivePart.epsilon cost)) / (2 * cost)

theorem square_smooth (M : ℕ) {n : ℕ∞} : ContDiff ℝ n (square M) :=
  (contDiff_id.pow 2).mul
    (SmoothCutoff.profile_smooth.comp (contDiff_const.mul contDiff_id))

theorem approx_smooth (M : ℕ) (cost : ℝ) {n : ℕ∞} : ContDiff ℝ n (approx M cost) :=
  (((square_smooth M).comp (contDiff_id.add contDiff_const)).sub
    ((square_smooth M).comp (contDiff_id.sub contDiff_const))).div_const _

theorem square_hasDerivAt (M : ℕ) (t : ℝ) : HasDerivAt (square M)
    (t * (2 * SmoothCutoff.profile (SmoothCutoff.scale M * t) +
      (SmoothCutoff.scale M * t) * deriv SmoothCutoff.profile (SmoothCutoff.scale M * t))) t := by
  have hp := ((SmoothCutoff.profile_smooth (n := 1)).differentiable (by norm_num)
    (SmoothCutoff.scale M * t)).hasDerivAt
  have hd := ((hasDerivAt_id t).fun_pow 2).mul
    (hp.comp t ((hasDerivAt_id t).const_mul (SmoothCutoff.scale M)))
  convert hd using 1
  · rfl
  · dsimp
    ring

theorem square_deriv (M : ℕ) : deriv (square M) = fun t =>
    t * (2 * SmoothCutoff.profile (SmoothCutoff.scale M * t) +
      (SmoothCutoff.scale M * t) * deriv SmoothCutoff.profile (SmoothCutoff.scale M * t)) :=
  funext fun t => (square_hasDerivAt M t).deriv

theorem square_second_hasDerivAt (M : ℕ) (t : ℝ) : HasDerivAt (deriv (square M))
    (2 * SmoothCutoff.profile (SmoothCutoff.scale M * t) +
      4 * ((SmoothCutoff.scale M * t) * deriv SmoothCutoff.profile (SmoothCutoff.scale M * t)) +
      (SmoothCutoff.scale M * t) ^ 2 * deriv (deriv SmoothCutoff.profile) (SmoothCutoff.scale M * t)) t := by
  have hp := ((SmoothCutoff.profile_smooth (n := 1)).differentiable (by norm_num)
    (SmoothCutoff.scale M * t)).hasDerivAt
  have hpd : ContDiff ℝ 1 (deriv SmoothCutoff.profile) :=
    (SmoothCutoff.profile_smooth (n := 2)).deriv'
  have hp' := (hpd.differentiable (by norm_num) (SmoothCutoff.scale M * t)).hasDerivAt
  have hl := (hasDerivAt_id t).const_mul (SmoothCutoff.scale M)
  have hd := (hasDerivAt_id t).mul (((hp.comp t hl).const_mul 2).add (hl.mul (hp'.comp t hl)))
  rw [square_deriv]
  convert hd using 1
  · rfl
  · dsimp
    ring

theorem square_abs_le (M : ℕ) (t : ℝ) : |square M t| ≤ t ^ 2 := by
  rw [square, abs_mul, abs_of_nonneg (sq_nonneg t),
    abs_of_nonneg (SmoothCutoff.profile_nonneg _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (SmoothCutoff.profile_le_one _)
    (sq_nonneg t)

theorem exists_square_derivative_bounds : ∃ C : ℝ, 0 ≤ C ∧
    ∀ M t, |deriv (square M) t| ≤ C * |t| ∧ |deriv (deriv (square M)) t| ≤ C := by
  obtain ⟨B, hB, hd, hdd⟩ := SmoothCutoff.exists_profile_derivative_bound
  refine ⟨2 + 5 * B, by positivity, fun M t => ?_⟩
  have hp : |SmoothCutoff.profile (SmoothCutoff.scale M * t)| ≤ 1 := by
    rw [abs_of_nonneg (SmoothCutoff.profile_nonneg _)]
    exact SmoothCutoff.profile_le_one _
  have hp2 : |2 * SmoothCutoff.profile (SmoothCutoff.scale M * t)| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  constructor
  · rw [square_deriv, abs_mul]
    have hb := (abs_add_le _ _).trans (add_le_add hp2 (hd (SmoothCutoff.scale M * t)))
    calc
      _ ≤ |t| * (2 + B) := mul_le_mul_of_nonneg_left hb (abs_nonneg t)
      _ ≤ (2 + 5 * B) * |t| := by nlinarith [abs_nonneg t]
  · rw [(square_second_hasDerivAt M t).deriv]
    have h4 : |4 * ((SmoothCutoff.scale M * t) *
        deriv SmoothCutoff.profile (SmoothCutoff.scale M * t))| ≤ 4 * B := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left (hd _) (by norm_num)
    exact ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hp2 h4)) (hdd _))).trans_eq (by ring)

theorem square_eq_mul_approx (M : ℕ) (t : ℝ) :
    square M t = t * SmoothPositivePart.approx M t := by
  unfold square SmoothPositivePart.approx
  ring

theorem square_tendsto (t : ℝ) :
    Tendsto (fun M => square M t) atTop (𝓝 ((max t 0) ^ 2)) := by
  have h := (SmoothPositivePart.approx_tendsto t).const_mul t
  have heq : t * max t 0 = (max t 0) ^ 2 := by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht]; ring
    · rw [max_eq_left ht]; ring
  simpa only [← square_eq_mul_approx, heq] using h

theorem psi_eq_squares {cost : ℝ} (hc : 0 < cost) (t : ℝ) :
    HuberPositivePart.psi cost t =
      ((max (t + HuberPositivePart.epsilon cost) 0) ^ 2 -
        (max (t - HuberPositivePart.epsilon cost) 0) ^ 2) / (2 * cost) := by
  have he := HuberPositivePart.epsilon_pos hc
  by_cases hl : t ≤ -HuberPositivePart.epsilon cost
  · rw [HuberPositivePart.psi_of_le_neg hl, max_eq_right (by linarith),
      max_eq_right (by linarith)]
    simp
  · by_cases hr : HuberPositivePart.epsilon cost ≤ t
    · rw [HuberPositivePart.psi_of_ge hc hr, max_eq_left (by linarith),
        max_eq_left (by linarith)]
      unfold HuberPositivePart.epsilon
      field_simp
      ring
    · rw [HuberPositivePart.psi_of_mem ⟨le_of_not_ge hl, le_of_not_ge hr⟩,
        max_eq_left (by linarith), max_eq_right (by linarith)]
      unfold HuberPositivePart.epsilon
      ring

theorem approx_tendsto {cost : ℝ} (hc : 0 < cost) (t : ℝ) :
    Tendsto (fun M => approx M cost t) atTop (𝓝 (HuberPositivePart.psi cost t)) := by
  rw [psi_eq_squares hc]
  exact ((square_tendsto _).sub (square_tendsto _)).div_const _

theorem square_locally_eq_zero (M : ℕ) {t : ℝ} (ht : t < 0) :
    square M =ᶠ[𝓝 t] (fun _ => 0) := by
  filter_upwards [eventually_lt_nhds ht] with s hs
  rw [square_eq_mul_approx, SmoothPositivePart.approx_eq_zero_of_nonpos M hs.le, mul_zero]

theorem square_locally_eq_sq {M : ℕ} {t : ℝ}
    (ht : 2 / SmoothCutoff.scale M < t) : square M =ᶠ[𝓝 t] (fun s => s ^ 2) := by
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [square_eq_mul_approx, SmoothPositivePart.approx_eq_self_of_le hs.le]
  ring

/-- The point may move with the approximation index. A fixed nonzero
limit supplies a common branch, which is essential when composing smoothings. -/
theorem square_eventually_locally_eq {v : ℕ → ℝ} {t : ℝ}
    (hv : Tendsto v atTop (𝓝 t)) (ht : t ≠ 0) :
    ∀ᶠ M in atTop, square M =ᶠ[𝓝 (v M)] (fun s => (max s 0) ^ 2) := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · filter_upwards [hv.eventually (eventually_lt_nhds ht)] with M hM
    filter_upwards [square_locally_eq_zero M hM, eventually_lt_nhds hM] with s hs hs0
    rw [hs, max_eq_right hs0.le]
    ring
  · obtain ⟨K, hK⟩ := exists_nat_gt (4 / t)
    filter_upwards [eventually_ge_atTop K,
      hv.eventually (eventually_gt_nhds (show t / 2 < t by linarith))] with M hM hvM
    have hscale : 4 / t < SmoothCutoff.scale M := by
      have hc : (K : ℝ) ≤ M := by exact_mod_cast hM
      unfold SmoothCutoff.scale
      linarith
    have hthreshold : 2 / SmoothCutoff.scale M < v M := by
      have ha := (div_lt_iff₀ ht).mp hscale
      apply (div_lt_iff₀ (SmoothCutoff.scale_pos M)).mpr
      nlinarith [SmoothCutoff.scale_pos M]
    have hvpos : 0 < v M := by linarith
    filter_upwards [square_locally_eq_sq hthreshold, eventually_gt_nhds hvpos] with s hs hs0
    rw [hs, max_eq_left hs0.le]

theorem square_joint_tendsto {v : ℕ → ℝ} {t : ℝ} (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun M => square M (v M)) atTop (𝓝 ((max t 0) ^ 2)) := by
  by_cases ht : t = 0
  · subst t
    simp only [max_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    apply squeeze_zero_norm (fun M => ?_) (by simpa using hv.pow 2)
    simpa only [Real.norm_eq_abs] using square_abs_le M (v M)
  · apply (((hv.max tendsto_const_nhds).pow 2)).congr'
    filter_upwards [square_eventually_locally_eq hv ht] with M hM
    exact hM.self_of_nhds.symm

theorem approx_joint_tendsto {cost : ℝ} (hc : 0 < cost)
    {v : ℕ → ℝ} {t : ℝ} (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun M => approx M cost (v M)) atTop (𝓝 (HuberPositivePart.psi cost t)) := by
  rw [psi_eq_squares hc]
  exact ((square_joint_tendsto (hv.add_const _)).sub
    (square_joint_tendsto (hv.sub_const _))).div_const _

theorem approx_eventually_locally_eq {cost : ℝ} (hc : 0 < cost)
    {v : ℕ → ℝ} {t : ℝ} (hv : Tendsto v atTop (𝓝 t))
    (hl : t ≠ -HuberPositivePart.epsilon cost) (hr : t ≠ HuberPositivePart.epsilon cost) :
    ∀ᶠ M in atTop, approx M cost =ᶠ[𝓝 (v M)] HuberPositivePart.psi cost := by
  have hleft : t + HuberPositivePart.epsilon cost ≠ 0 := by exact fun h => hl (by linarith)
  have hright : t - HuberPositivePart.epsilon cost ≠ 0 := sub_ne_zero.mpr hr
  filter_upwards [square_eventually_locally_eq (hv.add_const _) hleft,
    square_eventually_locally_eq (hv.sub_const _) hright] with M hMleft hMright
  have hL := hMleft.comp_tendsto
    ((continuous_id.add continuous_const).continuousAt (x := v M))
  have hR := hMright.comp_tendsto
    ((continuous_id.sub continuous_const).continuousAt (x := v M))
  filter_upwards [hL, hR] with s hsL hsR
  dsimp only [Function.comp_def, Pi.add_apply, Pi.sub_apply, id_eq] at hsL hsR
  rw [approx, hsL, hsR, psi_eq_squares hc]

theorem psi_contDiffAt_of_ne {cost t : ℝ} (hc : 0 < cost)
    (hl : t ≠ -HuberPositivePart.epsilon cost) (hr : t ≠ HuberPositivePart.epsilon cost) :
    ContDiffAt ℝ 3 (HuberPositivePart.psi cost) t := by
  obtain ⟨M, hM⟩ := (approx_eventually_locally_eq hc
    (tendsto_const_nhds (x := t) (f := atTop)) hl hr).exists
  exact (approx_smooth M cost).contDiffAt.congr_of_eventuallyEq hM.symm

theorem approx_deriv_joint_tendsto {cost : ℝ} (hc : 0 < cost)
    {v : ℕ → ℝ} {t : ℝ} (hv : Tendsto v atTop (𝓝 t))
    (hl : t ≠ -HuberPositivePart.epsilon cost) (hr : t ≠ HuberPositivePart.epsilon cost) :
    Tendsto (fun M => deriv (approx M cost) (v M)) atTop
      (𝓝 (deriv (HuberPositivePart.psi cost) t)) := by
  have hs := (psi_contDiffAt_of_ne hc hl hr).derivWithin (m := 2) (by norm_num)
  apply (hs.continuousAt.tendsto.comp hv).congr'
  filter_upwards [approx_eventually_locally_eq hc hv hl hr] with M hM
  exact hM.deriv_eq.symm

theorem approx_second_deriv_joint_tendsto {cost : ℝ} (hc : 0 < cost)
    {v : ℕ → ℝ} {t : ℝ} (hv : Tendsto v atTop (𝓝 t))
    (hl : t ≠ -HuberPositivePart.epsilon cost) (hr : t ≠ HuberPositivePart.epsilon cost) :
    Tendsto (fun M => deriv (deriv (approx M cost)) (v M)) atTop
      (𝓝 (deriv (deriv (HuberPositivePart.psi cost)) t)) := by
  have hs := ((psi_contDiffAt_of_ne hc hl hr).derivWithin (m := 2) (by norm_num)).derivWithin
    (m := 1) (by norm_num)
  apply (hs.continuousAt.tendsto.comp hv).congr'
  filter_upwards [approx_eventually_locally_eq hc hv hl hr] with M hM
  exact hM.deriv.deriv_eq.symm

theorem approx_hasDerivAt (M : ℕ) (cost t : ℝ) : HasDerivAt (approx M cost)
    ((deriv (square M) (t + HuberPositivePart.epsilon cost) -
      deriv (square M) (t - HuberPositivePart.epsilon cost)) / (2 * cost)) t := by
  change HasDerivAt (fun s : ℝ =>
    (square M (s + HuberPositivePart.epsilon cost) -
      square M (s - HuberPositivePart.epsilon cost)) / (2 * cost)) _ t
  have hd (s : ℝ) := ((square_smooth M (n := 1)).differentiable (by norm_num) s).hasDerivAt
  simpa only [mul_one, id_eq, Function.comp_def, Pi.sub_apply, approx] using
    (((hd _).comp t ((hasDerivAt_id t).add_const _)).sub
      ((hd _).comp t ((hasDerivAt_id t).sub_const _))).div_const (2 * cost)

theorem approx_deriv (M : ℕ) (cost : ℝ) : deriv (approx M cost) = fun t =>
    (deriv (square M) (t + HuberPositivePart.epsilon cost) -
      deriv (square M) (t - HuberPositivePart.epsilon cost)) / (2 * cost) :=
  funext fun t => (approx_hasDerivAt M cost t).deriv

theorem approx_second_hasDerivAt (M : ℕ) (cost t : ℝ) : HasDerivAt (deriv (approx M cost))
    ((deriv (deriv (square M)) (t + HuberPositivePart.epsilon cost) -
      deriv (deriv (square M)) (t - HuberPositivePart.epsilon cost)) / (2 * cost)) t := by
  rw [approx_deriv]
  have hsq : ContDiff ℝ 1 (deriv (square M)) := (square_smooth M (n := 2)).deriv'
  have hd (s : ℝ) := (hsq.differentiable (by norm_num) s).hasDerivAt
  simpa only [mul_one, id_eq, Function.comp_def, Pi.sub_apply] using
    (((hd _).comp t ((hasDerivAt_id t).add_const _)).sub
      ((hd _).comp t ((hasDerivAt_id t).sub_const _))).div_const (2 * cost)

theorem exists_c2_bound {cost : ℝ} (hc : 0 < cost) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M t, |t| ≤ K →
      |approx M cost t| ≤ C ∧ |deriv (approx M cost) t| ≤ C ∧
      |deriv (deriv (approx M cost)) t| ≤ C := by
  obtain ⟨B, hB, hb⟩ := exists_square_derivative_bounds
  let R := |K| + |HuberPositivePart.epsilon cost|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let C := (2 * R ^ 2 + 2 * B * R + 2 * B) / (2 * cost)
  refine ⟨C, by dsimp [C]; positivity, fun M t ht => ?_⟩
  have hL : |t + HuberPositivePart.epsilon cost| ≤ R :=
    (abs_add_le _ _).trans (add_le_add (ht.trans (le_abs_self K)) le_rfl)
  have hU : |t - HuberPositivePart.epsilon cost| ≤ R :=
    (abs_sub _ _).trans (add_le_add (ht.trans (le_abs_self K)) le_rfl)
  have hsqL : (t + HuberPositivePart.epsilon cost) ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hR).mpr hL
  have hsqU : (t - HuberPositivePart.epsilon cost) ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hR).mpr hU
  have hden : 0 < 2 * cost := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [approx, abs_div, abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    have h := (abs_sub _ _).trans (add_le_add
      ((square_abs_le M _).trans hsqL) ((square_abs_le M _).trans hsqU))
    change _ ≤ 2 * R ^ 2 + 2 * B * R + 2 * B
    nlinarith
  · rw [approx_deriv, abs_div, abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    have h := (abs_sub _ _).trans (add_le_add
      ((hb M _).1.trans (mul_le_mul_of_nonneg_left hL hB))
      ((hb M _).1.trans (mul_le_mul_of_nonneg_left hU hB)))
    change _ ≤ 2 * R ^ 2 + 2 * B * R + 2 * B
    nlinarith
  · rw [(approx_second_hasDerivAt M cost t).deriv, abs_div, abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    have h := (abs_sub _ _).trans (add_le_add
      (hb M (t + HuberPositivePart.epsilon cost)).2
      (hb M (t - HuberPositivePart.epsilon cost)).2)
    change _ ≤ 2 * R ^ 2 + 2 * B * R + 2 * B
    nlinarith

end Switching.SmoothHuberApproximation
end
