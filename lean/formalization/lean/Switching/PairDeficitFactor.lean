import Switching.PairCurveSmooth
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# An actual smooth quadratic factor for the pair deficit

The factor is an integral of the explicit Gamma density along the segment
from the peak. Its factorization follows from the actual curve derivative
and the fundamental theorem of calculus. Repeated differentiation under the
fixed integral proves smoothness, including at the peak, where the naive
quotient by the squared displacement would be undefined.

These are local analytic identities, with no stochastic realization claim.
-/

noncomputable section
namespace Switching.PairDeficitFactor
open Set Filter MeasureTheory
open scoped Topology ContDiff

def factor (F eta i j h : ℝ) : ℝ :=
  ((j - i) * ((i + j) / 2)) *
    ∫ s in (0 : ℝ)..1, s * GammaMeasure.density F (PairArea.peak eta i j + s * h)

private theorem segment_mem {p h s : ℝ} (hh : |h| ≤ p / 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    p + s * h ∈ Icc (p / 2) (3 * p / 2) := by
  have hm : |s * h| ≤ p / 2 := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg h)).trans (by simpa using hh)
  have ht := abs_le.mp hm
  constructor <;> linarith

private theorem segment_pos {p h s : ℝ} (hp : 0 < p) (hh : |h| ≤ p / 2)
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < p + s * h :=
  (by linarith : 0 < p / 2).trans_le (segment_mem hh hs).1

theorem factor_zero (F eta i j : ℝ) :
    factor F eta i j 0 = PairCurveSmooth.peakCurvature F eta i j / 2 := by
  simp only [factor, mul_zero, add_zero, intervalIntegral.integral_mul_const,
    integral_id]
  unfold PairCurveSmooth.peakCurvature
  ring

theorem factor_pos_at_zero {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) : 0 < factor F eta i j 0 := by
  rw [factor_zero]
  exact div_pos (PairCurveSmooth.peakCurvature_pos hF heta hi hij) (by norm_num)

/-- Exact quadratic factorization on a fixed positive neighborhood of the peak. -/
theorem deficit_eq_sq_mul_factor {F eta i j h : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hh : |h| ≤ PairArea.peak eta i j / 2) :
    PairArea.curve F eta i j (PairArea.peak eta i j) -
      PairArea.curve F eta i j (PairArea.peak eta i j + h) =
        h ^ 2 * factor F eta i j h := by
  let p := PairArea.peak eta i j
  let C := (j - i) * ((i + j) / 2)
  have hp : 0 < p := PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)
  have he : eta = (i + j) / 2 * p := by
    dsimp [p, PairArea.peak]
    exact (mul_div_cancel₀ eta (ne_of_gt (PairCurveSmooth.midpoint_pos hi hij))).symm
  have hc : ContinuousOn (fun s : ℝ => s * GammaMeasure.density F (p + s * h))
      (Icc (0 : ℝ) 1) := by
    apply continuousOn_id.mul
    apply (PairCurveSmooth.density_contDiffOn F).continuousOn.comp
      (continuous_const.add (continuous_id.mul_const h)).continuousOn
    intro s hs
    exact segment_pos hp hh hs
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => PairArea.curve F eta i j (p + t * h))
        ((-h ^ 2 * C) * (s * GammaMeasure.density F (p + s * h))) s := by
    have ht := (PairArea.curve_hasDerivAt hF (segment_pos hp hh hs) eta i j).comp s
      (((hasDerivAt_id s).mul_const h).const_add p)
    convert ht using 1
    · rfl
    · dsimp [C]
      rw [he]
      ring
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun s hs => hd s (by simpa using hs))
    ((by simpa only [uIcc_of_le zero_le_one] using hc.const_mul (-h ^ 2 * C) :
      ContinuousOn (fun s => (-h ^ 2 * C) * (s * GammaMeasure.density F (p + s * h)))
        (uIcc (0 : ℝ) 1)).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at ht
  simp only [zero_mul, add_zero, one_mul] at ht
  change PairArea.curve F eta i j p - PairArea.curve F eta i j (p + h) = _
  unfold factor
  change _ = h ^ 2 * (C * ∫ s in (0 : ℝ)..1, s * GammaMeasure.density F (p + s * h))
  nlinarith [ht]

private def densityDerivative (F : ℝ) (n : ℕ) : ℝ → ℝ :=
  deriv^[n] (GammaMeasure.density F)

private theorem densityDerivative_succ (F : ℝ) (n : ℕ) :
    densityDerivative F (n + 1) = deriv (densityDerivative F n) := by
  simp only [densityDerivative, Function.iterate_succ_apply']

private theorem densityDerivative_smooth (F : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (densityDerivative F n) (Ioi 0) := by
  induction n with
  | zero => exact PairCurveSmooth.density_contDiffOn F
  | succ n ih =>
    rw [densityDerivative_succ]
    exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

private def kernel (F p : ℝ) (n : ℕ) (h s : ℝ) : ℝ :=
  s ^ (n + 1) * densityDerivative F n (p + s * h)

private def average (F p : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, kernel F p n h s

private theorem kernel_continuousOn (F : ℝ) {p h : ℝ} (hp : 0 < p)
    (hh : |h| ≤ p / 2) (n : ℕ) : ContinuousOn (kernel F p n h) (Icc (0 : ℝ) 1) := by
  apply (continuousOn_id.pow _).mul
  apply (densityDerivative_smooth F n).continuousOn.comp
    (continuous_const.add (continuous_id.mul_const h)).continuousOn
  intro s hs
  exact segment_pos hp hh hs

private theorem kernel_joint_continuousOn (F : ℝ) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => kernel F p n z.1 z.2)
      (Icc (-p / 2) (p / 2) ×ˢ Icc (0 : ℝ) 1) := by
  apply (continuous_snd.pow _).continuousOn.mul
  apply (densityDerivative_smooth F n).continuousOn.comp
    (continuous_const.add (continuous_snd.mul continuous_fst)).continuousOn
  intro z hz
  exact segment_pos hp (abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩) hz.2

private theorem kernel_hasDerivAt (F : ℝ) {p h s : ℝ} (hp : 0 < p)
    (hh : |h| ≤ p / 2) (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    HasDerivAt (fun y => kernel F p n y s) (kernel F p (n + 1) h s) h := by
  have hd := ((densityDerivative_smooth F n).contDiffAt
    (isOpen_Ioi.mem_nhds (segment_pos hp hh hs))).differentiableAt (by simp)
  have ht := (hd.hasDerivAt.comp h
    (((hasDerivAt_id h).const_mul s).const_add p)).const_mul (s ^ (n + 1))
  convert ht using 1
  · rfl
  · simp only [kernel, densityDerivative_succ, pow_succ]
    ring

private theorem average_hasDerivAt (F : ℝ) {p h : ℝ} (hp : 0 < p)
    (hh : h ∈ Ioo (-p / 2) (p / 2)) (n : ℕ) :
    HasDerivAt (average F p n) (average F p (n + 1) h) h := by
  have hh' : |h| ≤ p / 2 := abs_le.mpr ⟨by linarith [hh.1], hh.2.le⟩
  have hm (y : ℝ) (hy : y ∈ Ioo (-p / 2) (p / 2)) : |y| ≤ p / 2 :=
    abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
  have hc := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (kernel_joint_continuousOn F hp (n + 1)).norm
  obtain ⟨M, hM⟩ := hc
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel F p n) (F' := kernel F p (n + 1)) (x₀ := h)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume) (s := Ioo (-p / 2) (p / 2))
    (bound := fun _ : ℝ => M) (Ioo_mem_nhds hh.1 hh.2)
    (by
      filter_upwards [Ioo_mem_nhds hh.1 hh.2] with y hy
      exact ((kernel_continuousOn F hp (hm y hy) n).mono
        (by simp only [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
    ((by simpa only [uIcc_of_le zero_le_one] using kernel_continuousOn F hp hh' n :
      ContinuousOn (kernel F p n h) (uIcc (0 : ℝ) 1)).intervalIntegrable)
    (((kernel_continuousOn F hp hh' (n + 1)).mono
        (by simp only [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
    (by
      apply Eventually.of_forall
      intro s hs y hy
      have hs' : s ∈ Icc (0 : ℝ) 1 := by
        exact Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using hs)
      exact hM (mem_image_of_mem
        (fun z : ℝ × ℝ => ‖kernel F p (n + 1) z.1 z.2‖)
        (show (y, s) ∈ Icc (-p / 2) (p / 2) ×ˢ Icc (0 : ℝ) 1 from
          ⟨⟨hy.1.le, hy.2.le⟩, hs'⟩)))
    (continuous_const.intervalIntegrable 0 1)
    (by
      apply Eventually.of_forall
      intro s hs y hy
      exact kernel_hasDerivAt F hp (hm y hy)
        (Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using hs)) n)
  exact hd.2

private theorem average_contDiffOn_nat (F : ℝ) {p : ℝ} (hp : 0 < p) (k n : ℕ) :
    ContDiffOn ℝ k (average F p n) (Ioo (-p / 2) (p / 2)) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    intro h hh
    exact (average_hasDerivAt F hp hh n).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun h hh => (average_hasDerivAt F hp hh n).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (n + 1)).congr fun h hh => (average_hasDerivAt F hp hh n).deriv

/-- All orders of regularity are obtained from the actual density derivative chain. -/
theorem factor_contDiffOn {eta i j : ℝ} (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (F : ℝ) : ContDiffOn ℝ ∞ (factor F eta i j)
      (Ioo (-PairArea.peak eta i j / 2) (PairArea.peak eta i j / 2)) := by
  have hp := PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)
  have hs : ContDiffOn ℝ ∞ (average F (PairArea.peak eta i j) 0)
      (Ioo (-PairArea.peak eta i j / 2) (PairArea.peak eta i j / 2)) :=
    contDiffOn_infty.mpr fun k => average_contDiffOn_nat F hp k 0
  have heq : factor F eta i j =
      fun h => ((j - i) * ((i + j) / 2)) * average F (PairArea.peak eta i j) 0 h := by
    funext h
    simp only [factor, average, kernel, densityDerivative, Function.iterate_zero_apply,
      zero_add, pow_one]
  rw [heq]
  exact contDiffOn_const.mul hs

theorem factor_contDiffAt_infty {eta i j : ℝ} (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (F : ℝ) : ContDiffAt ℝ ∞ (factor F eta i j) 0 := by
  have hp := PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)
  exact (factor_contDiffOn heta hi hij F).contDiffAt
    (Ioo_mem_nhds (by linarith) (by linarith))

theorem factor_contDiffAt {eta i j : ℝ} (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (F : ℝ) : ContDiffAt ℝ 3 (factor F eta i j) 0 :=
  (factor_contDiffAt_infty heta hi hij F).of_le (by simp)

/-- The actual integral factor remains strictly positive on the closed neighborhood. -/
theorem factor_pos {F eta i j h : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hh : |h| ≤ PairArea.peak eta i j / 2) :
    0 < factor F eta i j h := by
  have hp := PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)
  unfold factor
  apply mul_pos (mul_pos (sub_pos.mpr hij) (PairCurveSmooth.midpoint_pos hi hij))
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
  · exact (kernel_continuousOn F hp hh 0).congr fun s _ => by
      simp only [kernel, densityDerivative, Function.iterate_zero_apply, zero_add, pow_one]
  · intro s hs
    exact mul_nonneg hs.1.le (GammaMeasure.density_pos hF
      (segment_pos hp hh ⟨hs.1.le, hs.2⟩)).le
  · refine ⟨1 / 2, by norm_num, ?_⟩
    exact mul_pos (by norm_num) (GammaMeasure.density_pos hF
      (segment_pos hp hh (by norm_num)))

theorem deficit_eventually_eq_sq_mul_factor {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ h in 𝓝 (0 : ℝ),
      PairArea.curve F eta i j (PairArea.peak eta i j) -
        PairArea.curve F eta i j (PairArea.peak eta i j + h) =
          h ^ 2 * factor F eta i j h := by
  have hp := PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)
  filter_upwards [Ioo_mem_nhds (show -PairArea.peak eta i j / 2 < 0 by linarith)
    (show 0 < PairArea.peak eta i j / 2 by linarith)] with h hh
  exact deficit_eq_sq_mul_factor hF heta hi hij
    (abs_le.mpr ⟨by linarith [hh.1], hh.2.le⟩)

end Switching.PairDeficitFactor
