import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The manuscript's Huber smoothing of the positive part

For `lam > 0`, the transition width is `epsilon = lam/2`. The function
is exactly zero on the left, the identity on the right, and the stated
quadratic between them. Its derivative is the continuous clamp into `[0,1]`.

The second-derivative formulas are pointwise away from the two knots and
almost everywhere for Lebesgue measure. An almost-everywhere assertion in
the scalar argument is not, by itself, an almost-everywhere chain rule for
composition with another function; knot preimages require a separate proof.
-/

noncomputable section
namespace Switching.HuberPositivePart

open MeasureTheory Set Filter
open scoped Topology

def epsilon (lam : ℝ) : ℝ := lam / 2

def psi (lam t : ℝ) : ℝ :=
  if t ≤ -epsilon lam then 0
  else if t ≤ epsilon lam then (t + epsilon lam) ^ 2 / (4 * epsilon lam)
  else t

def slope (lam t : ℝ) : ℝ := min 1 (max 0 ((t + epsilon lam) / lam))

theorem epsilon_pos {lam : ℝ} (hlam : 0 < lam) : 0 < epsilon lam := by
  unfold epsilon
  positivity

theorem psi_of_le_neg {lam t : ℝ} (ht : t ≤ -epsilon lam) : psi lam t = 0 :=
  ite_eq_left ht

theorem psi_of_mem {lam t : ℝ} (ht : t ∈ Icc (-epsilon lam) (epsilon lam)) :
    psi lam t = (t + epsilon lam) ^ 2 / (4 * epsilon lam) := by
  by_cases hl : t ≤ -epsilon lam
  · have heq : t = -epsilon lam := le_antisymm hl ht.1
    subst t
    simp [psi]
  · simp only [psi, ite_eq_right hl, ite_eq_left ht.2]

theorem psi_of_ge {lam t : ℝ} (hlam : 0 < lam) (ht : epsilon lam ≤ t) : psi lam t = t := by
  have he := epsilon_pos hlam
  by_cases hu : t ≤ epsilon lam
  · have ht' : t = epsilon lam := le_antisymm hu ht
    subst t
    rw [psi_of_mem (show epsilon lam ∈ Icc (-epsilon lam) (epsilon lam) by constructor <;> linarith)]
    field_simp
    ring
  · have hl : ¬t ≤ -epsilon lam := by linarith
    simp only [psi, ite_eq_right hl, ite_eq_right hu]

theorem slope_continuous (lam : ℝ) : Continuous (slope lam) :=
  continuous_const.min (continuous_const.max ((continuous_id.add continuous_const).div_const lam))

theorem slope_nonneg (lam t : ℝ) : 0 ≤ slope lam t := le_min zero_le_one (le_max_left _ _)

theorem slope_le_one (lam t : ℝ) : slope lam t ≤ 1 := min_le_left _ _

theorem slope_of_le_neg {lam t : ℝ} (hlam : 0 < lam) (ht : t ≤ -epsilon lam) :
    slope lam t = 0 := by
  have hq : (t + epsilon lam) / lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le
  simp only [slope, max_eq_left hq, min_eq_right zero_le_one]

theorem slope_of_mem {lam t : ℝ} (hlam : 0 < lam)
    (ht : t ∈ Icc (-epsilon lam) (epsilon lam)) : slope lam t = (t + epsilon lam) / lam := by
  have hq0 : 0 ≤ (t + epsilon lam) / lam := div_nonneg (by linarith [ht.1]) hlam.le
  have hq1 : (t + epsilon lam) / lam ≤ 1 := by
    apply (div_le_iff₀ hlam).2
    dsimp [epsilon] at *
    linarith [ht.2]
  simp only [slope, max_eq_right hq0, min_eq_right hq1]

theorem slope_of_ge {lam t : ℝ} (hlam : 0 < lam) (ht : epsilon lam ≤ t) : slope lam t = 1 := by
  have hq : 1 ≤ (t + epsilon lam) / lam := by
    apply (le_div_iff₀ hlam).2
    dsimp [epsilon] at *
    linarith
  exact min_eq_left (hq.trans (le_max_right _ _))

private theorem quadratic_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s + epsilon lam) ^ 2 / (4 * epsilon lam))
      ((t + epsilon lam) / lam) t := by
  have hd : HasDerivAt (fun s : ℝ => (s + epsilon lam) ^ 2 / (4 * epsilon lam))
      (2 * (t + epsilon lam) / (4 * epsilon lam)) t := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (((hasDerivAt_id t).add_const (epsilon lam)).fun_pow 2).div_const (4 * epsilon lam)
  apply hd.congr_deriv
  unfold epsilon
  field_simp
  ring

private theorem integral_slope_left {lam t : ℝ} (hlam : 0 < lam) (ht : t ≤ -epsilon lam) :
    (∫ s in (-epsilon lam)..t, slope lam s) = 0 := by
  calc
    (∫ s in (-epsilon lam)..t, slope lam s) = ∫ _ in (-epsilon lam)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_ge ht] at hs
      exact slope_of_le_neg hlam hs.2
    _ = 0 := by simp

private theorem integral_slope_middle {lam t : ℝ} (hlam : 0 < lam)
    (ht : t ∈ Icc (-epsilon lam) (epsilon lam)) :
    (∫ s in (-epsilon lam)..t, slope lam s) = (t + epsilon lam) ^ 2 / (4 * epsilon lam) := by
  have heq : (∫ s in (-epsilon lam)..t, slope lam s) =
      ∫ s in (-epsilon lam)..t, (s + epsilon lam) / lam := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact slope_of_mem hlam ⟨hs.1, hs.2.trans ht.2⟩
  rw [heq]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (-epsilon lam) t) => quadratic_hasDerivAt hlam s)
    (((continuous_id.add continuous_const).div_const lam).intervalIntegrable (-epsilon lam) t)
  simpa only [neg_add_cancel, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, sub_zero] using hFTC

private theorem integral_slope_right {lam t : ℝ} (hlam : 0 < lam) (ht : epsilon lam ≤ t) :
    (∫ s in (-epsilon lam)..t, slope lam s) = t := by
  have he := epsilon_pos hlam
  have hmiddle := integral_slope_middle hlam
    (show epsilon lam ∈ Icc (-epsilon lam) (epsilon lam) by constructor <;> linarith)
  have hright : (∫ s in (epsilon lam)..t, slope lam s) = t - epsilon lam := by
    calc
      (∫ s in (epsilon lam)..t, slope lam s) = ∫ _ in (epsilon lam)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        exact slope_of_ge hlam hs.1
      _ = t - epsilon lam := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((slope_continuous lam).intervalIntegrable (-epsilon lam) (epsilon lam))
    ((slope_continuous lam).intervalIntegrable (epsilon lam) t), hmiddle, hright]
  field_simp
  ring

/-- The explicit piecewise formula is the actual primitive of the clamp. -/
theorem psi_eq_integral {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    psi lam t = ∫ s in (-epsilon lam)..t, slope lam s := by
  by_cases hl : t ≤ -epsilon lam
  · rw [psi_of_le_neg hl, integral_slope_left hlam hl]
  · by_cases hu : t ≤ epsilon lam
    · rw [psi_of_mem ⟨(le_of_not_ge hl), hu⟩, integral_slope_middle hlam ⟨(le_of_not_ge hl), hu⟩]
    · rw [psi_of_ge hlam (le_of_not_ge hu), integral_slope_right hlam (le_of_not_ge hu)]

theorem psi_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt (psi lam) (slope lam t) t := by
  have heq : psi lam = fun t => ∫ s in (-epsilon lam)..t, slope lam s := funext (psi_eq_integral hlam)
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right
    ((slope_continuous lam).intervalIntegrable (-epsilon lam) t)
    (slope_continuous lam).aestronglyMeasurable.stronglyMeasurableAtFilter
    (slope_continuous lam).continuousAt

theorem psi_deriv {lam : ℝ} (hlam : 0 < lam) : deriv (psi lam) = slope lam :=
  funext fun t => (psi_hasDerivAt hlam t).deriv

theorem psi_contDiff_one {lam : ℝ} (hlam : 0 < lam) : ContDiff ℝ 1 (psi lam) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (psi_hasDerivAt hlam t).differentiableAt, ?_⟩
  rw [psi_deriv hlam]
  exact slope_continuous lam

theorem psi_deriv_mem_Icc {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    deriv (psi lam) t ∈ Icc 0 1 := by
  rw [psi_deriv hlam]
  exact ⟨slope_nonneg lam t, slope_le_one lam t⟩

/-- The first derivative is globally `1/lam`-Lipschitz, including across
the knots. This supplies the quantitative C1,1 property. -/
theorem slope_lipschitz {lam : ℝ} (hlam : 0 < lam) :
    LipschitzWith ⟨1 / lam, (one_div_pos.mpr hlam).le⟩ (slope lam) := by
  have hlin : LipschitzWith ⟨1 / lam, (one_div_pos.mpr hlam).le⟩
      (fun t : ℝ => (t + epsilon lam) / lam) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change |(a + epsilon lam) / lam - (b + epsilon lam) / lam| ≤ (1 / lam) * |a - b|
    rw [← sub_div, abs_div, abs_of_pos hlam]
    rw [show a + epsilon lam - (b + epsilon lam) = a - b by ring]
    exact le_of_eq (by ring)
  exact (hlin.const_max 0).const_min 1

theorem psi_deriv_lipschitz {lam : ℝ} (hlam : 0 < lam) :
    LipschitzWith ⟨1 / lam, (one_div_pos.mpr hlam).le⟩ (deriv (psi lam)) := by
  rw [psi_deriv hlam]
  exact slope_lipschitz hlam

theorem psi_lipschitz {lam : ℝ} (hlam : 0 < lam) : LipschitzWith 1 (psi lam) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (psi_hasDerivAt hlam t).differentiableAt)
  intro t
  rw [← NNReal.coe_le_coe]
  change |deriv (psi lam) t| ≤ 1
  rw [abs_of_nonneg (psi_deriv_mem_Icc hlam t).1]
  exact (psi_deriv_mem_Icc hlam t).2

theorem slope_hasDerivAt_left {lam t : ℝ} (hlam : 0 < lam) (ht : t < -epsilon lam) :
    HasDerivAt (slope lam) 0 t := by
  apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds ht] with s hs
  exact slope_of_le_neg hlam hs.le

theorem slope_hasDerivAt_middle {lam t : ℝ} (hlam : 0 < lam)
    (ht : t ∈ Ioo (-epsilon lam) (epsilon lam)) :
    HasDerivAt (slope lam) (1 / lam) t := by
  apply (((hasDerivAt_id t).add_const (epsilon lam)).div_const lam).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact slope_of_mem hlam ⟨hs.1.le, hs.2.le⟩

theorem slope_hasDerivAt_right {lam t : ℝ} (hlam : 0 < lam) (ht : epsilon lam < t) :
    HasDerivAt (slope lam) 0 t := by
  apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact slope_of_ge hlam hs.le

theorem psi_second_deriv_left {lam t : ℝ} (hlam : 0 < lam) (ht : t < -epsilon lam) :
    deriv (deriv (psi lam)) t = 0 := by
  rw [psi_deriv hlam]
  exact (slope_hasDerivAt_left hlam ht).deriv

theorem psi_second_deriv_middle {lam t : ℝ} (hlam : 0 < lam)
    (ht : t ∈ Ioo (-epsilon lam) (epsilon lam)) :
    deriv (deriv (psi lam)) t = 1 / lam := by
  rw [psi_deriv hlam]
  exact (slope_hasDerivAt_middle hlam ht).deriv

theorem psi_second_deriv_right {lam t : ℝ} (hlam : 0 < lam) (ht : epsilon lam < t) :
    deriv (deriv (psi lam)) t = 0 := by
  rw [psi_deriv hlam]
  exact (slope_hasDerivAt_right hlam ht).deriv

theorem psi_second_deriv_mem_Icc_of_ne {lam t : ℝ} (hlam : 0 < lam)
    (hleft : t ≠ -epsilon lam) (hright : t ≠ epsilon lam) :
    deriv (deriv (psi lam)) t ∈ Icc 0 (1 / lam) := by
  rcases lt_or_gt_of_ne hleft with hl | hl
  · rw [psi_second_deriv_left hlam hl]
    exact ⟨le_rfl, (one_div_pos.mpr hlam).le⟩
  · rcases lt_or_gt_of_ne hright with hr | hr
    · rw [psi_second_deriv_middle hlam ⟨hl, hr⟩]
      exact ⟨(one_div_pos.mpr hlam).le, le_rfl⟩
    · rw [psi_second_deriv_right hlam hr]
      exact ⟨le_rfl, (one_div_pos.mpr hlam).le⟩

theorem psi_second_deriv_mem_Icc_ae {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ t : ℝ, deriv (deriv (psi lam)) t ∈ Icc 0 (1 / lam) := by
  filter_upwards [volume.ae_ne (-epsilon lam), volume.ae_ne (epsilon lam)] with t hl hr
  exact psi_second_deriv_mem_Icc_of_ne hlam hl hr

/-- The one-sided approximation error is at most `epsilon/4 = lam/8`. -/
theorem psi_sub_positivePart_mem_Icc {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    psi lam t - max t 0 ∈ Icc 0 (lam / 8) := by
  have he := epsilon_pos hlam
  have hden : 0 < 4 * epsilon lam := by positivity
  by_cases hl : t ≤ -epsilon lam
  · rw [psi_of_le_neg hl, max_eq_right (show t ≤ 0 by linarith), sub_zero]
    exact ⟨le_rfl, by positivity⟩
  · by_cases hr : epsilon lam ≤ t
    · rw [psi_of_ge hlam hr, max_eq_left (show 0 ≤ t by linarith), sub_self]
      exact ⟨le_rfl, by positivity⟩
    · have ht : t ∈ Icc (-epsilon lam) (epsilon lam) := ⟨le_of_not_ge hl, le_of_not_ge hr⟩
      rw [psi_of_mem ht]
      by_cases hsign : t ≤ 0
      · rw [max_eq_right hsign, sub_zero]
        constructor
        · exact div_nonneg (sq_nonneg _) hden.le
        · apply (div_le_iff₀ hden).2
          have hsq : (t + epsilon lam) ^ 2 ≤ (epsilon lam) ^ 2 := by
            nlinarith [mul_nonneg (show 0 ≤ t + epsilon lam by linarith [ht.1]) (neg_nonneg.mpr hsign)]
          dsimp [epsilon] at *
          nlinarith
      · have ht0 : 0 ≤ t := le_of_not_ge hsign
        rw [max_eq_left ht0]
        have heq : (t + epsilon lam) ^ 2 / (4 * epsilon lam) - t =
            (epsilon lam - t) ^ 2 / (4 * epsilon lam) := by
          field_simp
          ring
        rw [heq]
        constructor
        · exact div_nonneg (sq_nonneg _) hden.le
        · apply (div_le_iff₀ hden).2
          have hsq : (epsilon lam - t) ^ 2 ≤ (epsilon lam) ^ 2 := by
            nlinarith [mul_nonneg ht0 (show 0 ≤ epsilon lam - t by linarith [ht.2])]
          dsimp [epsilon] at *
          nlinarith

theorem positivePart_le_psi {lam : ℝ} (hlam : 0 < lam) (t : ℝ) : max t 0 ≤ psi lam t :=
  sub_nonneg.mp (psi_sub_positivePart_mem_Icc hlam t).1

theorem psi_abs_sub_positivePart_le {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    |psi lam t - max t 0| ≤ lam / 8 := by
  rw [abs_of_nonneg (psi_sub_positivePart_mem_Icc hlam t).1]
  exact (psi_sub_positivePart_mem_Icc hlam t).2

end Switching.HuberPositivePart
end
