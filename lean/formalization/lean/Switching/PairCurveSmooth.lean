import Switching.PairArea
import Switching.PremiumCurvature
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smoothness and quadratic peak geometry of the actual pair curve

All functions are the explicit Gamma density, flux, and pair curve already
used by the band-area construction. Smoothness is restricted to positive
states. The peak curvature and local quadratic deficit estimates are
derived from actual derivatives, rather than supplied as Taylor hypotheses.
-/

noncomputable section
namespace Switching.PairCurveSmooth
open Set Filter
open scoped Topology ContDiff

def peakCurvature (F eta i j : ℝ) : ℝ :=
  GammaMeasure.density F (PairArea.peak eta i j) * (j - i) * ((i + j) / 2)

theorem midpoint_pos {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) : 0 < (i + j) / 2 := by
  linarith

theorem density_contDiffAt (F : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (GammaMeasure.density F) x := by
  unfold GammaMeasure.density CIRRatio.density
  exact (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).mul
    (contDiffAt_const.mul contDiffAt_id).exp

theorem density_contDiffOn (F : ℝ) :
    ContDiffOn ℝ ∞ (GammaMeasure.density F) (Ioi 0) :=
  fun _ hx => (density_contDiffAt F hx).contDiffWithinAt

theorem flux_contDiffAt (F : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (GreenPoisson.flux F) x := by
  exact (contDiffAt_id.mul (density_contDiffAt F hx)).div_const F

theorem flux_contDiffOn (F : ℝ) : ContDiffOn ℝ ∞ (GreenPoisson.flux F) (Ioi 0) :=
  fun _ hx => (flux_contDiffAt F hx).contDiffWithinAt

theorem reciprocalFlux_contDiffAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun y => (GreenPoisson.flux F y)⁻¹) x :=
  (flux_contDiffAt F hx).inv (GreenPoisson.flux_pos hF hx).ne'

theorem curve_deriv_contDiffOn {F : ℝ} (hF : 1 < F) (eta i j : ℝ) :
    ContDiffOn ℝ ∞ (deriv (PairArea.curve F eta i j)) (Ioi 0) := by
  have h : ContDiffOn ℝ ∞ (fun x =>
      GammaMeasure.density F x * (j - i) * (eta - (i + j) / 2 * x)) (Ioi 0) :=
    ((density_contDiffOn F).mul contDiffOn_const).mul
      (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
  exact h.congr fun x hx => (PairArea.curve_hasDerivAt hF hx eta i j).deriv

theorem curve_contDiffOn {F : ℝ} (hF : 1 < F) (eta i j : ℝ) :
    ContDiffOn ℝ ∞ (PairArea.curve F eta i j) (Ioi 0) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
  exact ⟨fun x hx => (PairArea.curve_hasDerivAt hF hx eta i j).differentiableAt.differentiableWithinAt,
    curve_deriv_contDiffOn hF eta i j⟩

theorem curve_contDiffAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j : ℝ) :
    ContDiffAt ℝ ∞ (PairArea.curve F eta i j) x :=
  (curve_contDiffOn hF eta i j).contDiffAt (isOpen_Ioi.mem_nhds hx)

theorem curve_second_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j : ℝ) :
    HasDerivAt (deriv (PairArea.curve F eta i j))
      (deriv (GammaMeasure.density F) x * (j - i) * (eta - (i + j) / 2 * x) -
        GammaMeasure.density F x * (j - i) * ((i + j) / 2)) x := by
  have hd := ((density_contDiffAt F hx).differentiableAt (by simp)).hasDerivAt
  have h := (hd.mul_const (j - i)).mul
    (((hasDerivAt_id x).const_mul ((i + j) / 2)).const_sub eta)
  have h' : HasDerivAt (fun y =>
      GammaMeasure.density F y * (j - i) * (eta - (i + j) / 2 * y))
      (deriv (GammaMeasure.density F) x * (j - i) * (eta - (i + j) / 2 * x) -
        GammaMeasure.density F x * (j - i) * ((i + j) / 2)) x := by
    convert h using 1
    · rfl
    · dsimp
      ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact (PairArea.curve_hasDerivAt hF hy eta i j).deriv

theorem curve_hasDerivAt_peak {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : 0 < (i + j) / 2) :
    HasDerivAt (PairArea.curve F eta i j) 0 (PairArea.peak eta i j) := by
  have hz : eta - (i + j) / 2 * PairArea.peak eta i j = 0 := by
    unfold PairArea.peak
    field_simp [show i + j ≠ 0 by linarith]
    ring
  simpa only [hz, mul_zero] using
    PairArea.curve_hasDerivAt hF (PairArea.peak_pos heta hm) eta i j

theorem curve_second_hasDerivAt_peak {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : 0 < (i + j) / 2) :
    HasDerivAt (deriv (PairArea.curve F eta i j)) (-peakCurvature F eta i j)
      (PairArea.peak eta i j) := by
  have hz : eta - (i + j) / 2 * PairArea.peak eta i j = 0 := by
    unfold PairArea.peak
    field_simp [show i + j ≠ 0 by linarith]
    ring
  simpa only [hz, mul_zero, zero_sub, peakCurvature] using
    curve_second_hasDerivAt hF (PairArea.peak_pos heta hm) eta i j

theorem curve_deriv_peak {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : 0 < (i + j) / 2) :
    deriv (PairArea.curve F eta i j) (PairArea.peak eta i j) = 0 :=
  (curve_hasDerivAt_peak hF heta hm).deriv

theorem curve_second_deriv_peak {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : 0 < (i + j) / 2) :
    deriv (deriv (PairArea.curve F eta i j)) (PairArea.peak eta i j) =
      -GammaMeasure.density F (PairArea.peak eta i j) * (j - i) * (i + j) / 2 := by
  rw [(curve_second_hasDerivAt_peak hF heta hm).deriv]
  unfold peakCurvature
  ring

theorem peakCurvature_pos {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) : 0 < peakCurvature F eta i j := by
  exact mul_pos (mul_pos (GammaMeasure.density_pos hF
    (PairArea.peak_pos heta (midpoint_pos hi hij))) (sub_pos.mpr hij)) (midpoint_pos hi hij)

theorem curve_second_deriv_peak_neg {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    deriv (deriv (PairArea.curve F eta i j)) (PairArea.peak eta i j) < 0 := by
  rw [(curve_second_hasDerivAt_peak hF heta (midpoint_pos hi hij)).deriv]
  exact neg_neg_of_pos (peakCurvature_pos hF heta hi hij)

/-- The two mean-value estimates are applied to both signs of the same
function; this bound includes both orders and coincident endpoints. -/
theorem abs_sub_le_quadratic_of_derivative_control {f : ℝ → ℝ} {p x C : ℝ}
    (hd : DifferentiableOn ℝ f (uIcc p x))
    (hc : ∀ y ∈ uIcc p x, |deriv f y| ≤ C * |y - p|) :
    |f x - f p| ≤ C * (x - p) ^ 2 / 2 := by
  have hup := PremiumCurvature.regret_le_quadratic_of_derivative_control
    (value := f) (leverage := 0) hd (by simpa only [sub_zero] using hc)
  have hlow := PremiumCurvature.regret_le_quadratic_of_derivative_control
    (value := fun y => -f y) (leverage := 0) hd.neg
    (by simpa only [deriv.fun_neg, sub_zero, abs_neg] using hc)
  simp only [Premium.regret, zero_mul, sub_zero] at hup hlow
  exact abs_le.mpr ⟨by linarith, hup⟩

def deficitRemainder (f : ℝ → ℝ) (p A x : ℝ) : ℝ :=
  f p - f x - A * (x - p) ^ 2 / 2

theorem deficitRemainder_hasDerivAt {f : ℝ → ℝ} {x : ℝ}
    (hd : DifferentiableAt ℝ f x) (p A : ℝ) :
    HasDerivAt (deficitRemainder f p A) (-deriv f x - A * (x - p)) x := by
  have ht := hd.hasDerivAt.const_sub (f p) |>.sub
    ((((hasDerivAt_id x).sub_const p).fun_pow 2).const_mul A |>.div_const 2)
  convert ht using 1
  · rfl
  · dsimp
    ring

/-- An explicit positive radius gives the quadratic deficit sandwich on
the whole closed interval. No ordering between the state and peak is needed. -/
theorem exists_quadratic_deficit_bounds {F eta i j ε : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < PairArea.peak eta i j ∧
      ∀ x : ℝ, |x - PairArea.peak eta i j| ≤ r →
        (peakCurvature F eta i j / 2 - ε) * (x - PairArea.peak eta i j) ^ 2 ≤
          PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j x ∧
        PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j x ≤
          (peakCurvature F eta i j / 2 + ε) * (x - PairArea.peak eta i j) ^ 2 := by
  let p := PairArea.peak eta i j
  let A := peakCurvature F eta i j
  let f := PairArea.curve F eta i j
  have hm := midpoint_pos hi hij
  have hp : 0 < p := PairArea.peak_pos heta hm
  have hz : deriv f p = 0 := curve_deriv_peak hF heta hm
  have hs : HasDerivAt (deriv f) (-A) p := curve_second_hasDerivAt_peak hF heta hm
  have hevent := hs.isLittleO.bound (show 0 < 2 * ε by positivity)
  simp only [Real.norm_eq_abs, smul_eq_mul, hz, sub_zero, mul_neg, sub_neg_eq_add] at hevent
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hevent
  let r := min (p / 2) (δ / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrp : r < p := (min_le_left _ _).trans_lt (by linarith)
  have hrδ : r < δ := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨r, hr, hrp, fun x hx => ?_⟩
  have hybound {y : ℝ} (hy : y ∈ uIcc p x) : |y - p| ≤ r :=
    (abs_sub_left_of_mem_uIcc hy).trans hx
  have hypos {y : ℝ} (hy : y ∈ uIcc p x) : 0 < y := by
    have h := (abs_le.mp (hybound hy)).1
    linarith
  have hdiff {y : ℝ} (hy : y ∈ uIcc p x) : DifferentiableAt ℝ f y :=
    (PairArea.curve_hasDerivAt hF (hypos hy) eta i j).differentiableAt
  have hcontrol {y : ℝ} (hy : y ∈ uIcc p x) :
      |deriv f y + (y - p) * A| ≤ 2 * ε * |y - p| :=
    hδbound (by simpa only [Real.dist_eq] using (hybound hy).trans_lt hrδ)
  have hE := abs_sub_le_quadratic_of_derivative_control
    (f := deficitRemainder f p A) (p := p) (x := x) (C := 2 * ε)
    (fun y hy => (deficitRemainder_hasDerivAt (hdiff hy) p A).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [(deficitRemainder_hasDerivAt (hdiff hy) p A).deriv,
        show -deriv f y - A * (y - p) = -(deriv f y + (y - p) * A) by ring, abs_neg]
      exact hcontrol hy)
  have hEzero : deficitRemainder f p A p = 0 := by simp [deficitRemainder]
  rw [hEzero, sub_zero] at hE
  have hE' := abs_le.mp hE
  dsimp [deficitRemainder] at hE'
  change (A / 2 - ε) * (x - p) ^ 2 ≤ f p - f x ∧
    f p - f x ≤ (A / 2 + ε) * (x - p) ^ 2
  constructor <;> nlinarith

/-- The same local estimate in interval-membership form. -/
theorem exists_quadratic_deficit_bounds_Icc {F eta i j ε : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < PairArea.peak eta i j ∧
      ∀ x ∈ Icc (PairArea.peak eta i j - r) (PairArea.peak eta i j + r),
        (peakCurvature F eta i j / 2 - ε) * (x - PairArea.peak eta i j) ^ 2 ≤
          PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j x ∧
        PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j x ≤
          (peakCurvature F eta i j / 2 + ε) * (x - PairArea.peak eta i j) ^ 2 := by
  obtain ⟨r, hr, hrp, hb⟩ := exists_quadratic_deficit_bounds hF heta hi hij hε
  exact ⟨r, hr, hrp, fun x hx => hb x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)⟩

/-- Quadratic geometry and flux continuity hold on one common closed
positive neighborhood, with independent tolerances. -/
theorem exists_quadratic_flux_bounds {F eta i j ε ρ : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r < PairArea.peak eta i j ∧
      ∀ x : ℝ, |x - PairArea.peak eta i j| ≤ r →
        ((peakCurvature F eta i j / 2 - ε) * (x - PairArea.peak eta i j) ^ 2 ≤
          PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j x ∧
        PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j x ≤
          (peakCurvature F eta i j / 2 + ε) * (x - PairArea.peak eta i j) ^ 2) ∧
        |GreenPoisson.flux F x - GreenPoisson.flux F (PairArea.peak eta i j)| ≤ ρ := by
  obtain ⟨r₀, hr₀, hr₀p, hb⟩ := exists_quadratic_deficit_bounds hF heta hi hij hε
  have hc := (flux_contDiffAt F (PairArea.peak_pos heta (midpoint_pos hi hij))).continuousAt
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.mp hc ρ hρ
  refine ⟨min r₀ (δ / 2), lt_min hr₀ (by positivity),
    (min_le_left _ _).trans_lt hr₀p, fun x hx => ⟨hb x (hx.trans (min_le_left _ _)), ?_⟩⟩
  apply le_of_lt
  have hxd : dist x (PairArea.peak eta i j) < δ := by
    rw [Real.dist_eq]
    exact (hx.trans (min_le_right _ _)).trans_lt (by linarith)
  simpa only [Real.dist_eq] using hδb hxd

end Switching.PairCurveSmooth
end
