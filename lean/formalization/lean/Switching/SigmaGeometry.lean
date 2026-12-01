import Switching.EdgeCeiling
import Mathlib.Analysis.Convex.Function

/-!
# Geometry of the actual sigma integral

The function studied here is `EdgeCeiling.sigma`, the integral of the
positive part of the affine residual over the nonnegative half-line.
Convexity is inherited from the integrand. Strict decrease and strict
convexity are established by strict integral comparison on a common finite
support interval, with crossing points supplied by `EdgeCeiling`.

No monotonicity or convexity property of sigma is assumed. The continuity,
monotonicity, value at zero, and strict tangent inequality for Theta remain
explicit assumptions; their verification for the CIR/Kummer ratio is not
part of this module. No differentiability of Theta or sigma is assumed.
-/

noncomputable section

open Set MeasureTheory
open Switching.EdgeCeiling

namespace Switching.SigmaGeometry

lemma residual_affine (Theta : ℝ → ℝ) (eta m₁ m₂ a b x : ℝ)
    (hab : a + b = 1) :
    residual Theta eta (a * m₁ + b * m₂) x =
      a * residual Theta eta m₁ x + b * residual Theta eta m₂ x := by
  have he := congrArg (fun t : ℝ => t * (eta * Theta x)) hab
  unfold EdgeCeiling.residual
  nlinarith

lemma positiveResidual_jensen (Theta : ℝ → ℝ) (eta m₁ m₂ a b x : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    positiveResidual Theta eta (a * m₁ + b * m₂) x ≤
      a * positiveResidual Theta eta m₁ x + b * positiveResidual Theta eta m₂ x := by
  unfold positiveResidual
  rw [residual_affine Theta eta m₁ m₂ a b x hab]
  apply max_le
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _))

lemma positiveResidual_convexOn (Theta : ℝ → ℝ) (eta x : ℝ) :
    ConvexOn ℝ (Ioi eta) (fun m => positiveResidual Theta eta m x) := by
  refine ⟨convex_Ioi eta, ?_⟩
  intro m₁ _ m₂ _ a b ha hb hab
  simpa only [smul_eq_mul] using positiveResidual_jensen Theta eta m₁ m₂ a b x ha hb hab

/-- Convexity of the half-line integral, with integrability discharged by
the previously proved finite-support theorem. -/
theorem sigma_convexOn (Theta : ℝ → ℝ) (eta k : ℝ)
    (heta : 0 < eta) (hk : 0 < k)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    ConvexOn ℝ (Ioi eta) (sigma Theta eta) := by
  exact integral_convexOn_of_integrand_ae (convex_Ioi eta)
    (Filter.Eventually.of_forall fun x => positiveResidual_convexOn Theta eta x)
    (fun m hm => sigma_integrable Theta eta k m heta hk hm hcont hzero hmono htangent)

lemma theta_ge_one (Theta : ℝ → ℝ) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0)) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Theta x := by
  rw [← hzero]
  exact hmono (by simp) hx hx

lemma theta_gt_one (Theta : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x)
    {x : ℝ} (hx : 0 < x) : 1 < Theta x := by
  have ht := htangent x hx
  nlinarith [mul_pos hk hx]

lemma residual_antitone_at (Theta : ℝ → ℝ) (eta m₁ m₂ x : ℝ)
    (hTheta : 1 ≤ Theta x) (hm : m₁ ≤ m₂) :
    residual Theta eta m₂ x ≤ residual Theta eta m₁ x := by
  unfold EdgeCeiling.residual
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hTheta)]

lemma residual_strictAnti_at (Theta : ℝ → ℝ) (eta m₁ m₂ x : ℝ)
    (hTheta : 1 < Theta x) (hm : m₁ < m₂) :
    residual Theta eta m₂ x < residual Theta eta m₁ x := by
  unfold EdgeCeiling.residual
  nlinarith [mul_pos (sub_pos.mpr hm) (sub_pos.mpr hTheta)]

lemma positiveResidual_antitone_at (Theta : ℝ → ℝ) (eta m₁ m₂ x : ℝ)
    (hTheta : 1 ≤ Theta x) (hm : m₁ ≤ m₂) :
    positiveResidual Theta eta m₂ x ≤ positiveResidual Theta eta m₁ x := by
  exact max_le_max (residual_antitone_at Theta eta m₁ m₂ x hTheta hm) le_rfl

lemma residual_eq_zero_at_crossing (Theta : ℝ → ℝ) (eta m z : ℝ)
    (hm : eta < m) (hcross : Theta z = m / (m - eta)) :
    residual Theta eta m z = 0 := by
  unfold EdgeCeiling.residual
  rw [hcross]
  field_simp [ne_of_gt (sub_pos.mpr hm)]
  ring

lemma positiveResidual_continuousOn (Theta : ℝ → ℝ) (eta m R : ℝ)
    (hcont : ContinuousOn Theta (Ici 0)) :
    ContinuousOn (positiveResidual Theta eta m) (Icc 0 R) := by
  have hr : ContinuousOn (residual Theta eta m) (Icc 0 R) :=
    continuousOn_const.sub (continuousOn_const.mul (hcont.mono (fun _ hx => hx.1)))
  intro x hx
  exact Filter.Tendsto.max (hr x hx) continuousWithinAt_const

/-- The crossing for a smaller parameter cuts off all larger-parameter
positive-part residuals as well. -/
lemma positiveResidual_zero_after_le_crossing (Theta : ℝ → ℝ)
    (eta m₀ m R x : ℝ) (hm₀ : eta < m₀) (hm : m₀ ≤ m) (hR : 0 ≤ R) (hx : R ≤ x)
    (hzero : Theta 0 = 1) (hmono : MonotoneOn Theta (Ici 0))
    (hcross : Theta R = m₀ / (m₀ - eta)) :
    positiveResidual Theta eta m x = 0 := by
  have hle := positiveResidual_antitone_at Theta eta m₀ m x
    (theta_ge_one Theta hzero hmono (hR.trans hx)) hm
  rw [positiveResidual_eq_zero_after Theta eta m₀ R x hm₀ hR hx hmono hcross] at hle
  exact le_antisymm hle (le_max_right _ _)

/-- A common finite interval represents sigma for every parameter above
the parameter defining its right-hand crossing. -/
lemma sigma_eq_interval_of_le_crossing (Theta : ℝ → ℝ) (eta m₀ m R : ℝ)
    (hm₀ : eta < m₀) (hm : m₀ ≤ m) (hR : 0 ≤ R)
    (hzero : Theta 0 = 1) (hmono : MonotoneOn Theta (Ici 0))
    (hcross : Theta R = m₀ / (m₀ - eta)) :
    sigma Theta eta m = ∫ x in 0..R, positiveResidual Theta eta m x := by
  unfold sigma
  calc
    (∫ x in Ici 0, positiveResidual Theta eta m x) =
        ∫ x in Icc 0 R, positiveResidual Theta eta m x := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
        (fun _ hx => hx.1)
      intro x hx
      have hRx : R ≤ x := by
        have hnot : ¬ x ≤ R := fun hxR => hx.2 ⟨hx.1, hxR⟩
        exact le_of_lt (lt_of_not_ge hnot)
      exact positiveResidual_zero_after_le_crossing Theta eta m₀ m R x
        hm₀ hm hR hRx hzero hmono hcross
    _ = ∫ x in 0..R, positiveResidual Theta eta m x := by
      rw [intervalIntegral.integral_of_le hR, integral_Icc_eq_integral_Ioc]

/-- A positive residual must occur before a crossing. -/
lemma lt_crossing_of_residual_pos (Theta : ℝ → ℝ) (eta m R x : ℝ)
    (hm : eta < m) (hR : 0 ≤ R) (hmono : MonotoneOn Theta (Ici 0))
    (hcross : Theta R = m / (m - eta)) (hpos : 0 < residual Theta eta m x) : x < R := by
  by_contra h
  have hnonpos := residual_nonpos_after Theta eta m R x hm hR (le_of_not_gt h) hmono hcross
  linarith

/-- Strict decrease is witnessed at the larger parameter's crossing,
where its residual is zero and the smaller parameter's is positive. -/
theorem sigma_strictAntiOn (Theta : ℝ → ℝ) (eta k : ℝ)
    (heta : 0 < eta) (hk : 0 < k)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    StrictAntiOn (sigma Theta eta) (Ioi eta) := by
  intro m₁ hm₁ m₂ hm₂ hm
  obtain ⟨R, hR, _, hcrossR⟩ :=
    exists_positive_crossing Theta eta k m₁ heta hk hm₁ hcont hzero htangent
  obtain ⟨z, hz, _, hcrossz⟩ :=
    exists_positive_crossing Theta eta k m₂ heta hk hm₂ hcont hzero htangent
  have hresz := residual_eq_zero_at_crossing Theta eta m₂ z hm₂ hcrossz
  have hstrict := residual_strictAnti_at Theta eta m₁ m₂ z
    (theta_gt_one Theta k hk htangent hz) hm
  have hpos : 0 < residual Theta eta m₁ z := by linarith
  have hzR := lt_crossing_of_residual_pos Theta eta m₁ R z hm₁ hR.le hmono hcrossR hpos
  have hwitness : positiveResidual Theta eta m₂ z < positiveResidual Theta eta m₁ z := by
    unfold positiveResidual
    rw [hresz, max_self, max_eq_left hpos.le]
    exact hpos
  rw [sigma_eq_interval_of_le_crossing Theta eta m₁ m₂ R hm₁ hm.le hR.le hzero hmono hcrossR,
    sigma_eq_interval_of_le_crossing Theta eta m₁ m₁ R hm₁ le_rfl hR.le hzero hmono hcrossR]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR
    (positiveResidual_continuousOn Theta eta m₂ R hcont)
    (positiveResidual_continuousOn Theta eta m₁ R hcont)
  · intro x hx
    exact positiveResidual_antitone_at Theta eta m₁ m₂ x
      (theta_ge_one Theta hzero hmono hx.1.le) hm.le
  · exact ⟨z, ⟨hz.le, hzR.le⟩, hwitness⟩

lemma weighted_mean_between (m₁ m₂ a b : ℝ) (hm : m₁ < m₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    m₁ < a * m₁ + b * m₂ ∧ a * m₁ + b * m₂ < m₂ := by
  have he₁ := congrArg (fun t : ℝ => t * m₁) hab
  have he₂ := congrArg (fun t : ℝ => t * m₂) hab
  constructor
  · nlinarith [mul_pos hb (sub_pos.mpr hm)]
  · nlinarith [mul_pos ha (sub_pos.mpr hm)]

/-- Strict Jensen inequality for the integral. At the mixed parameter's
crossing the mixed residual vanishes, while the lower-parameter residual
is positive and the higher-parameter residual is negative. Continuity
turns that strict pointwise gap into a strict integral inequality. -/
theorem sigma_strict_jensen (Theta : ℝ → ℝ) (eta k m₁ m₂ a b : ℝ)
    (heta : 0 < eta) (hk : 0 < k) (hm₁ : eta < m₁) (hm : m₁ < m₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    sigma Theta eta (a * m₁ + b * m₂) <
      a * sigma Theta eta m₁ + b * sigma Theta eta m₂ := by
  let m := a * m₁ + b * m₂
  have hbetween := weighted_mean_between m₁ m₂ a b hm ha hb hab
  have hm₁m : m₁ < m := hbetween.1
  have hmm₂ : m < m₂ := hbetween.2
  have hmeta : eta < m := hm₁.trans hm₁m
  obtain ⟨R, hR, _, hcrossR⟩ :=
    exists_positive_crossing Theta eta k m₁ heta hk hm₁ hcont hzero htangent
  obtain ⟨z, hz, _, hcrossz⟩ :=
    exists_positive_crossing Theta eta k m heta hk hmeta hcont hzero htangent
  have hTheta : 1 < Theta z := theta_gt_one Theta k hk htangent hz
  have hresz := residual_eq_zero_at_crossing Theta eta m z hmeta hcrossz
  have hlo := residual_strictAnti_at Theta eta m₁ m z hTheta hm₁m
  have hhi := residual_strictAnti_at Theta eta m m₂ z hTheta hmm₂
  have hpos : 0 < residual Theta eta m₁ z := by linarith
  have hneg : residual Theta eta m₂ z < 0 := by linarith
  have hzR := lt_crossing_of_residual_pos Theta eta m₁ R z hm₁ hR.le hmono hcrossR hpos
  have hwitness : positiveResidual Theta eta m z <
      a * positiveResidual Theta eta m₁ z + b * positiveResidual Theta eta m₂ z := by
    unfold positiveResidual
    rw [hresz, max_self, max_eq_left hpos.le, max_eq_right hneg.le]
    simpa only [mul_zero, add_zero] using mul_pos ha hpos
  have hc₁ := positiveResidual_continuousOn Theta eta m₁ R hcont
  have hc₂ := positiveResidual_continuousOn Theta eta m₂ R hcont
  have hcm := positiveResidual_continuousOn Theta eta m R hcont
  have hcmp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := positiveResidual Theta eta m)
    (g := fun x => a * positiveResidual Theta eta m₁ x + b * positiveResidual Theta eta m₂ x)
    hR hcm ((continuousOn_const.mul hc₁).add (continuousOn_const.mul hc₂))
    (fun x _ => positiveResidual_jensen Theta eta m₁ m₂ a b x ha.le hb.le hab)
    ⟨z, ⟨hz.le, hzR.le⟩, hwitness⟩
  have hi₁ : IntervalIntegrable (positiveResidual Theta eta m₁) volume 0 R :=
    hc₁.intervalIntegrable_of_Icc hR.le
  have hi₂ : IntervalIntegrable (positiveResidual Theta eta m₂) volume 0 R :=
    hc₂.intervalIntegrable_of_Icc hR.le
  rw [intervalIntegral.integral_add (hi₁.const_mul a) (hi₂.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hcmp
  change sigma Theta eta m < _
  rw [sigma_eq_interval_of_le_crossing Theta eta m₁ m R hm₁ hm₁m.le hR.le
      hzero hmono hcrossR,
    sigma_eq_interval_of_le_crossing Theta eta m₁ m₁ R hm₁ le_rfl hR.le hzero hmono hcrossR,
    sigma_eq_interval_of_le_crossing Theta eta m₁ m₂ R hm₁ hm.le hR.le hzero hmono hcrossR]
  exact hcmp

/-- Strict convexity of the same actual half-line sigma integral. This
does not require assuming sigma differentiable, or Theta strictly monotone. -/
theorem sigma_strictConvexOn (Theta : ℝ → ℝ) (eta k : ℝ)
    (heta : 0 < eta) (hk : 0 < k)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    StrictConvexOn ℝ (Ioi eta) (sigma Theta eta) := by
  apply LinearOrder.strictConvexOn_of_lt (convex_Ioi eta)
  intro m₁ hm₁ m₂ _ hm a b ha hb hab
  simpa only [smul_eq_mul] using sigma_strict_jensen Theta eta k m₁ m₂ a b
    heta hk hm₁ hm ha hb hab hcont hzero hmono htangent

/-- Inserting an intermediate level strictly increases the midpoint-sum
numerator, as in Supplement S5. This is a numerator statement; the next
lemma records the extra denominator cost of an additional intervention. -/
theorem midpoint_refinement_strict (Theta : ℝ → ℝ) (eta k x y z : ℝ)
    (heta : 0 < eta) (hk : 0 < k)
    (hxy : x < y) (hyz : y < z) (hpremium : 2 * eta < x + y)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ t : ℝ, 0 < t → 1 + k * t < Theta t) :
    (z - x) * sigma Theta eta ((x + z) / 2) <
      (y - x) * sigma Theta eta ((x + y) / 2) +
        (z - y) * sigma Theta eta ((y + z) / 2) := by
  have hzx : 0 < z - x := sub_pos.mpr (hxy.trans hyz)
  let a := (y - x) / (z - x)
  let b := (z - y) / (z - x)
  have ha : 0 < a := div_pos (sub_pos.mpr hxy) hzx
  have hb : 0 < b := div_pos (sub_pos.mpr hyz) hzx
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [ne_of_gt hzx]
    ring
  have hm₁ : eta < (x + y) / 2 := by linarith
  have hm : (x + y) / 2 < (y + z) / 2 := by linarith
  have hmean : a * ((x + y) / 2) + b * ((y + z) / 2) = (x + z) / 2 := by
    dsimp [a, b]
    field_simp [ne_of_gt hzx]
    ring
  have hJ := sigma_strict_jensen Theta eta k ((x + y) / 2) ((y + z) / 2) a b
    heta hk hm₁ hm ha hb hab hcont hzero hmono htangent
  rw [hmean] at hJ
  have hweighted : (z - x) *
      (a * sigma Theta eta ((x + y) / 2) + b * sigma Theta eta ((y + z) / 2)) =
      (y - x) * sigma Theta eta ((x + y) / 2) +
        (z - y) * sigma Theta eta ((y + z) / 2) := by
    dsimp [a, b]
    field_simp [ne_of_gt hzx]
  simpa only [hweighted] using mul_lt_mul_of_pos_left hJ hzx

/-- With an old `k`-edge path, adding one edge changes the denominator
from `k+1` to `k+2`. Its score increases precisely when the numerator gain
exceeds the old score. No positivity of the old numerator is assumed. -/
theorem refinement_score_improves_iff (k : ℕ) (s gamma : ℝ) :
    s / ((k : ℝ) + 1) < (s + gamma) / ((k : ℝ) + 2) ↔
      s / ((k : ℝ) + 1) < gamma := by
  have hd₁ : 0 < (k : ℝ) + 1 := by positivity
  have hd₂ : 0 < (k : ℝ) + 2 := by positivity
  rw [div_lt_div_iff₀ hd₁ hd₂, div_lt_iff₀ hd₁]
  constructor <;> intro h <;> nlinarith

end Switching.SigmaGeometry
