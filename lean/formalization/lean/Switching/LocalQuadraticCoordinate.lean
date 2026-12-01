import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smooth quadratic coordinate and its actual local inverse

For a C3 factor H with H(0)=a>0, the coordinate h sqrt(H(h)/a)
has derivative one at zero. The inverse function theorem constructs a
local C3 inverse, rather than requiring one among the hypotheses.
All identities and regularity assertions are local; H need not remain
positive, or smooth, outside a neighborhood of zero.
-/

noncomputable section
namespace Switching.LocalQuadraticCoordinate
open Set Filter
open scoped Topology

def coordinate (H : ℝ → ℝ) (a h : ℝ) : ℝ := h * Real.sqrt (H h / a)

@[simp] theorem coordinate_zero (H : ℝ → ℝ) (a : ℝ) : coordinate H a 0 = 0 := by
  simp [coordinate]

theorem coordinate_contDiffAt {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    ContDiffAt ℝ 3 (coordinate H a) 0 := by
  exact contDiffAt_id.mul ((hH.div_const a).sqrt (by rw [h0, div_self ha.ne']; norm_num))

theorem coordinate_hasDerivAt_zero {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    HasDerivAt (coordinate H a) 1 0 := by
  change HasDerivAt (fun h : ℝ => h * Real.sqrt (H h / a)) 1 0
  have hne : H 0 / a ≠ 0 := by rw [h0, div_self ha.ne']; norm_num
  have hd := (hasDerivAt_id (0 : ℝ)).mul
    (((hH.differentiableAt (by norm_num)).hasDerivAt.div_const a).sqrt hne)
  simpa only [Pi.mul_def, id_eq, h0, div_self ha.ne', Real.sqrt_one,
    one_mul, zero_mul, add_zero] using hd

theorem coordinate_deriv_zero {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    deriv (coordinate H a) 0 = 1 :=
  (coordinate_hasDerivAt_zero hH ha h0).deriv

theorem coordinate_hasFDerivAt_zero {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    HasFDerivAt (coordinate H a) (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) 0 := by
  convert (coordinate_hasDerivAt_zero hH ha h0).hasFDerivAt using 1
  ext
  simp

/-- The inverse is the function constructed by the inverse function theorem. -/
def inverse {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) : ℝ → ℝ :=
  (coordinate_contDiffAt hH ha h0).localInverse
    (coordinate_hasFDerivAt_zero hH ha h0) (by norm_num)

theorem inverse_zero {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    inverse hH ha h0 0 = 0 := by
  unfold inverse
  simpa only [coordinate_zero] using
    (coordinate_contDiffAt hH ha h0).localInverse_apply_image
      (coordinate_hasFDerivAt_zero hH ha h0) (by norm_num)

theorem inverse_contDiffAt {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    ContDiffAt ℝ 3 (inverse hH ha h0) 0 := by
  unfold inverse
  simpa only [coordinate_zero] using
    (coordinate_contDiffAt hH ha h0).to_localInverse
      (coordinate_hasFDerivAt_zero hH ha h0) (by norm_num)

theorem eventually_inverse_coordinate {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    ∀ᶠ h in 𝓝 (0 : ℝ), inverse hH ha h0 (coordinate H a h) = h := by
  exact ((coordinate_contDiffAt hH ha h0).hasStrictFDerivAt'
    (coordinate_hasFDerivAt_zero hH ha h0) (by norm_num)).eventually_left_inverse

theorem eventually_coordinate_inverse {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), coordinate H a (inverse hH ha h0 t) = t := by
  unfold inverse ContDiffAt.localInverse
  simpa only [coordinate_zero] using
    ((coordinate_contDiffAt hH ha h0).hasStrictFDerivAt'
      (coordinate_hasFDerivAt_zero hH ha h0) (by norm_num)).eventually_right_inverse

theorem inverse_hasDerivAt_zero {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    HasDerivAt (inverse hH ha h0) 1 0 := by
  have hc := (inverse_contDiffAt hH ha h0).continuousAt
  have hf : HasDerivAt (coordinate H a) 1 (inverse hH ha h0 0) := by
    rw [inverse_zero hH ha h0]
    exact coordinate_hasDerivAt_zero hH ha h0
  simpa only [inv_one] using hf.of_local_left_inverse hc one_ne_zero
    (eventually_coordinate_inverse hH ha h0)

theorem inverse_deriv_zero {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    deriv (inverse hH ha h0) 0 = 1 :=
  (inverse_hasDerivAt_zero hH ha h0).deriv

theorem factor_eventually_pos {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    ∀ᶠ h in 𝓝 (0 : ℝ), 0 < H h := by
  exact hH.continuousAt.eventually (eventually_gt_nhds (h0 ▸ ha))

/-- The smooth coordinate represents the factorized deficit exactly where
the factor is nonnegative. -/
theorem coordinate_sq {H : ℝ → ℝ} {a h : ℝ} (ha : 0 < a) (hH : 0 ≤ H h) :
    a * coordinate H a h ^ 2 = h ^ 2 * H h := by
  rw [coordinate, mul_pow, Real.sq_sqrt (div_nonneg hH ha.le)]
  field_simp

theorem eventually_coordinate_sq {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    ∀ᶠ h in 𝓝 (0 : ℝ), a * coordinate H a h ^ 2 = h ^ 2 * H h :=
  (factor_eventually_pos hH ha h0).mono fun _ hh => coordinate_sq ha hh.le

theorem inverse_tendsto_zero {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    Tendsto (inverse hH ha h0) (𝓝 0) (𝓝 0) := by
  simpa only [inverse_zero hH ha h0] using (inverse_contDiffAt hH ha h0).continuousAt.tendsto

theorem eventually_inverse_sq {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (inverse hH ha h0 t) ^ 2 * H (inverse hH ha h0 t) = a * t ^ 2 := by
  filter_upwards [(inverse_tendsto_zero hH ha h0).eventually (eventually_coordinate_sq hH ha h0),
    eventually_coordinate_inverse hH ha h0] with t hs hi
  rw [hi] at hs
  exact hs.symm

/-- Continuity of the derivative turns its positive value at the origin
into a genuine closed interval of positive derivatives and strict increase. -/
theorem exists_strictMonoOn_interval {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hd : deriv f 0 = 1) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 3 f (Icc (-r) r) ∧
      (∀ x ∈ Icc (-r) r, 0 < deriv f x) ∧ StrictMonoOn f (Icc (-r) r) := by
  have hderiv : ContDiffAt ℝ 2 (deriv f) 0 := hf.derivWithin (by norm_num)
  have hp : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < deriv f x :=
    hderiv.continuousAt.eventually (eventually_gt_nhds (by rw [hd]; norm_num))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp (hp.and (hf.eventually (by norm_num)))
  have hmem {x : ℝ} (hx : x ∈ Icc (-(δ / 2)) (δ / 2)) :
      0 < deriv f x ∧ ContDiffAt ℝ 3 f x := by
    apply hδb
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hx).trans_lt (by linarith)
  have hs : ContDiffOn ℝ 3 f (Icc (-(δ / 2)) (δ / 2)) :=
    fun _ hx => (hmem hx).2.contDiffWithinAt
  refine ⟨δ / 2, by positivity, hs, fun _ hx => (hmem hx).1, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hs.continuousOn
  intro x hx
  exact (hmem (interior_subset hx)).1

theorem coordinate_exists_strictMonoOn_interval {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 3 (coordinate H a) (Icc (-r) r) ∧
      (∀ h ∈ Icc (-r) r, 0 < deriv (coordinate H a) h) ∧
      StrictMonoOn (coordinate H a) (Icc (-r) r) :=
  exists_strictMonoOn_interval (coordinate_contDiffAt hH ha h0) (coordinate_deriv_zero hH ha h0)

theorem inverse_exists_strictMonoOn_interval {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 3 (inverse hH ha h0) (Icc (-r) r) ∧
      (∀ t ∈ Icc (-r) r, 0 < deriv (inverse hH ha h0) t) ∧
      StrictMonoOn (inverse hH ha h0) (Icc (-r) r) :=
  exists_strictMonoOn_interval (inverse_contDiffAt hH ha h0) (inverse_deriv_zero hH ha h0)

/-- A proof-independent existential statement of the constructed inverse
and both local composition identities. -/
theorem exists_inverse {H : ℝ → ℝ} {a : ℝ}
    (hH : ContDiffAt ℝ 3 H 0) (ha : 0 < a) (h0 : H 0 = a) :
    ∃ z : ℝ → ℝ, z 0 = 0 ∧ HasDerivAt z 1 0 ∧ ContDiffAt ℝ 3 z 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), coordinate H a (z t) = t) ∧
      (∀ᶠ h in 𝓝 (0 : ℝ), z (coordinate H a h) = h) ∧
      ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 3 z (Icc (-r) r) ∧
        (∀ t ∈ Icc (-r) r, 0 < deriv z t) ∧ StrictMonoOn z (Icc (-r) r) :=
  ⟨inverse hH ha h0, inverse_zero hH ha h0, inverse_hasDerivAt_zero hH ha h0,
    inverse_contDiffAt hH ha h0, eventually_coordinate_inverse hH ha h0,
    eventually_inverse_coordinate hH ha h0, inverse_exists_strictMonoOn_interval hH ha h0⟩

end Switching.LocalQuadraticCoordinate
end
