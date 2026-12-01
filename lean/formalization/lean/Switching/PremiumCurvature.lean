import Switching.Premium
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Quadratic premium regret from a Lipschitz derivative

This file supplies the differentiability part of manuscript Theorem `thm:affine`.
The upper bound is proved by differentiating the regret minus its proposed
quadratic upper bound and applying the mean value theorem's monotonicity
consequences. No Taylor-remainder estimate is assumed.

A global supporting slope is first identified with the ordinary derivative by
Fermat's theorem. This requires **two-sided differentiability at the nominal
premium**, stated separately from differentiability within the closed premium
interval. One-sided endpoint differentiability alone would not identify the
selected supporting slope. The opposite endpoint needs only within-interval
differentiability for the main theorem.

For a kink, existing one-sided derivatives yield the two little-o expansions
from `eq:kink`. The supporting slope is proved to lie between them, and a
strict derivative jump forces a positive linear coefficient on at least one
side. No existence of these one-sided derivatives or branch-specific second-order
remainder is asserted for the CIR value.

All statements are deterministic. Identification of this real value function
with the CIR optimum and identification of the supporting affine line with a
fixed admissible policy remain separate hypotheses supplied by the policy model.
-/

namespace Switching.PremiumCurvature

open Filter Set
open Switching.Premium
open scoped NNReal Topology

/-- A supporting affine line touches a differentiable function with the same slope.
The derivative here is two-sided, even when `nominalPremium` will later be an
endpoint of the premium interval. -/
theorem supportingSlope_eq_deriv {value : ℝ → ℝ} {nominalPremium leverage : ℝ}
    (hsupport : IsSupportingSlope value nominalPremium leverage)
    (hdiff : DifferentiableAt ℝ value nominalPremium) :
    leverage = deriv value nominalPremium := by
  have hmin : IsLocalMin (fun x => value x - leverage * (x - nominalPremium))
      nominalPremium := by
    apply Filter.Eventually.of_forall
    intro x
    have hs := hsupport x
    dsimp
    linarith
  have hd := hdiff.hasDerivAt.sub
    (((hasDerivAt_id nominalPremium).sub_const nominalPremium).const_mul leverage)
  have hz := hmin.hasDerivAt_eq_zero hd
  simp only [mul_one] at hz
  linarith

/-- Regret minus the candidate quadratic upper bound. -/
noncomputable def quadraticExcess (value : ℝ → ℝ)
    (nominalPremium leverage curvature premium : ℝ) : ℝ :=
  regret value (value nominalPremium) leverage nominalPremium premium -
    curvature * (premium - nominalPremium) ^ 2 / 2

theorem quadraticExcess_hasDerivAt {value : ℝ → ℝ}
    {premium derivative : ℝ} (hdiff : HasDerivAt value derivative premium)
    (nominalPremium leverage curvature : ℝ) :
    HasDerivAt (quadraticExcess value nominalPremium leverage curvature)
      (derivative - leverage - curvature * (premium - nominalPremium)) premium := by
  have hlin := (hasDerivAt_id premium).sub_const nominalPremium
  have hd := ((hdiff.sub_const (value nominalPremium)).sub (hlin.const_mul leverage)).sub
    (((hlin.mul hlin).const_mul curvature).div_const 2)
  change HasDerivAt
    (fun x => value x - value nominalPremium - leverage * (x - nominalPremium) -
      curvature * (x - nominalPremium) ^ 2 / 2)
    (derivative - leverage - curvature * (premium - nominalPremium)) premium
  simp only [id_eq, Pi.mul_apply, mul_one, one_mul, ← pow_two] at hd
  convert hd using 1
  ring

theorem quadraticExcess_differentiableOn {value : ℝ → ℝ} {domain : Set ℝ}
    (hdiff : DifferentiableOn ℝ value domain)
    (nominalPremium leverage curvature : ℝ) :
    DifferentiableOn ℝ (quadraticExcess value nominalPremium leverage curvature) domain := by
  have hlin : DifferentiableOn ℝ (fun x : ℝ => x - nominalPremium) domain :=
    differentiableOn_id.sub_const nominalPremium
  change DifferentiableOn ℝ
    (fun x => value x - value nominalPremium - leverage * (x - nominalPremium) -
      curvature * (x - nominalPremium) ^ 2 / 2) domain
  convert!
    ((hdiff.sub_const (value nominalPremium)).sub (hlin.const_mul leverage)).sub
      (((hlin.mul hlin).const_mul curvature).div_const 2) using 1
  ext x
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- The rightward estimate follows from a nonpositive derivative of the excess.
This includes coincident endpoints. -/
theorem regret_le_quadratic_right {value : ℝ → ℝ}
    {nominalPremium premium leverage curvature : ℝ}
    (horder : nominalPremium ≤ premium)
    (hdiff : DifferentiableOn ℝ value (Icc nominalPremium premium))
    (hcontrol : ∀ x ∈ Ioo nominalPremium premium,
      deriv value x - leverage ≤ curvature * (x - nominalPremium)) :
    regret value (value nominalPremium) leverage nominalPremium premium ≤
      curvature * (premium - nominalPremium) ^ 2 / 2 := by
  have hediff := quadraticExcess_differentiableOn hdiff nominalPremium leverage curvature
  have hanti : AntitoneOn (quadraticExcess value nominalPremium leverage curvature)
      (Icc nominalPremium premium) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hediff.continuousOn
      (hediff.mono interior_subset)
    intro x hx
    have hi : x ∈ Ioo nominalPremium premium := by simpa only [interior_Icc] using hx
    have hd := quadraticExcess_hasDerivAt
      (hdiff.differentiableAt (Icc_mem_nhds hi.1 hi.2)).hasDerivAt
      nominalPremium leverage curvature
    rw [hd.deriv]
    linarith [hcontrol x hi]
  have h := hanti (show nominalPremium ∈ Icc nominalPremium premium from ⟨le_rfl, horder⟩)
    (show premium ∈ Icc nominalPremium premium from ⟨horder, le_rfl⟩) horder
  simp only [quadraticExcess, regret, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div] at h
  unfold regret
  linarith

/-- The leftward estimate follows from a nonnegative derivative of the excess.
The nominal premium is the right endpoint in this statement. -/
theorem regret_le_quadratic_left {value : ℝ → ℝ}
    {nominalPremium premium leverage curvature : ℝ}
    (horder : premium ≤ nominalPremium)
    (hdiff : DifferentiableOn ℝ value (Icc premium nominalPremium))
    (hcontrol : ∀ x ∈ Ioo premium nominalPremium,
      curvature * (x - nominalPremium) ≤ deriv value x - leverage) :
    regret value (value nominalPremium) leverage nominalPremium premium ≤
      curvature * (premium - nominalPremium) ^ 2 / 2 := by
  have hediff := quadraticExcess_differentiableOn hdiff nominalPremium leverage curvature
  have hmono : MonotoneOn (quadraticExcess value nominalPremium leverage curvature)
      (Icc premium nominalPremium) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hediff.continuousOn
      (hediff.mono interior_subset)
    intro x hx
    have hi : x ∈ Ioo premium nominalPremium := by simpa only [interior_Icc] using hx
    have hd := quadraticExcess_hasDerivAt
      (hdiff.differentiableAt (Icc_mem_nhds hi.1 hi.2)).hasDerivAt
      nominalPremium leverage curvature
    rw [hd.deriv]
    linarith [hcontrol x hi]
  have h := hmono (show premium ∈ Icc premium nominalPremium from ⟨le_rfl, horder⟩)
    (show nominalPremium ∈ Icc premium nominalPremium from ⟨horder, le_rfl⟩) horder
  simp only [quadraticExcess, regret, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div] at h
  unfold regret
  linarith

/-- A derivative bound relative to the nominal slope already suffices for the
upper estimate; full pairwise Lipschitz continuity is stronger than necessary. -/
theorem regret_le_quadratic_of_derivative_control {value : ℝ → ℝ}
    {nominalPremium premium leverage curvature : ℝ}
    (hdiff : DifferentiableOn ℝ value (uIcc nominalPremium premium))
    (hcontrol : ∀ x ∈ uIcc nominalPremium premium,
      |deriv value x - leverage| ≤ curvature * |x - nominalPremium|) :
    regret value (value nominalPremium) leverage nominalPremium premium ≤
      curvature * (premium - nominalPremium) ^ 2 / 2 := by
  rcases le_total nominalPremium premium with horder | horder
  · apply regret_le_quadratic_right horder (by rwa [uIcc_of_le horder] at hdiff)
    intro x hx
    have hxclosed : x ∈ uIcc nominalPremium premium :=
      mem_uIcc_of_le hx.1.le hx.2.le
    have hc := hcontrol x hxclosed
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)] at hc
    exact (le_abs_self _).trans hc
  · apply regret_le_quadratic_left horder (by rwa [uIcc_of_ge horder] at hdiff)
    intro x hx
    have hxclosed : x ∈ uIcc nominalPremium premium :=
      mem_uIcc_of_ge hx.1.le hx.2.le
    have hc := hcontrol x hxclosed
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2.le)] at hc
    have h := (abs_le.mp hc).1
    linarith

/-- A fixed nominal optimizer incurs at most quadratic loss under a Lipschitz
derivative. `DifferentiableAt` at the nominal premium is intentionally two-sided;
`DifferentiableOn` on the closed interval alone would not identify its supporting slope.
There is no ordering restriction on the two premiums. -/
theorem supporting_regret_quadratic_bound {value : ℝ → ℝ}
    {nominalPremium premium leverage : ℝ} {curvature : ℝ≥0}
    (hsupport : IsSupportingSlope value nominalPremium leverage)
    (hdiff : DifferentiableOn ℝ value (uIcc nominalPremium premium))
    (hnominalDiff : DifferentiableAt ℝ value nominalPremium)
    (hlipschitz : LipschitzOnWith curvature (deriv value) (uIcc nominalPremium premium)) :
    0 ≤ regret value (value nominalPremium) leverage nominalPremium premium ∧
      regret value (value nominalPremium) leverage nominalPremium premium ≤
        (curvature : ℝ) * (premium - nominalPremium) ^ 2 / 2 := by
  refine ⟨regret_nonneg_of_support value nominalPremium leverage hsupport premium, ?_⟩
  have hslope := supportingSlope_eq_deriv hsupport hnominalDiff
  apply regret_le_quadratic_of_derivative_control hdiff
  intro x hx
  have h := hlipschitz.dist_le_mul x hx nominalPremium left_mem_uIcc
  simpa only [Real.dist_eq, ← hslope] using h

/-- A real-constant form of the manuscript's hypothesis `G'` is `C`-Lipschitz. -/
theorem supporting_regret_quadratic_bound_real {value : ℝ → ℝ}
    {nominalPremium premium leverage curvature : ℝ}
    (hcurvature : 0 ≤ curvature)
    (hsupport : IsSupportingSlope value nominalPremium leverage)
    (hdiff : DifferentiableOn ℝ value (uIcc nominalPremium premium))
    (hnominalDiff : DifferentiableAt ℝ value nominalPremium)
    (hlipschitz : ∀ x ∈ uIcc nominalPremium premium, ∀ y ∈ uIcc nominalPremium premium,
      |deriv value x - deriv value y| ≤ curvature * |x - y|) :
    0 ≤ regret value (value nominalPremium) leverage nominalPremium premium ∧
      regret value (value nominalPremium) leverage nominalPremium premium ≤
        curvature * (premium - nominalPremium) ^ 2 / 2 := by
  apply supporting_regret_quadratic_bound (curvature := ⟨curvature, hcurvature⟩)
    hsupport hdiff hnominalDiff
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change dist (deriv value x) (deriv value y) ≤ curvature * dist x y
  simpa only [Real.dist_eq] using hlipschitz x hx y hy

/-- The conventional stronger hypothesis of two-sided differentiability at every
point of the closed interval automatically supplies both differentiability premises. -/
theorem supporting_regret_quadratic_bound_of_differentiableAt {value : ℝ → ℝ}
    {nominalPremium premium leverage : ℝ} {curvature : ℝ≥0}
    (hsupport : IsSupportingSlope value nominalPremium leverage)
    (hdiff : ∀ x ∈ uIcc nominalPremium premium, DifferentiableAt ℝ value x)
    (hlipschitz : LipschitzOnWith curvature (deriv value) (uIcc nominalPremium premium)) :
    0 ≤ regret value (value nominalPremium) leverage nominalPremium premium ∧
      regret value (value nominalPremium) leverage nominalPremium premium ≤
        (curvature : ℝ) * (premium - nominalPremium) ^ 2 / 2 := by
  exact supporting_regret_quadratic_bound hsupport
    (fun x hx => (hdiff x hx).differentiableWithinAt)
    (hdiff nominalPremium left_mem_uIcc) hlipschitz

/-- A selected supporting slope lies between the two existing one-sided derivatives.
The derivatives are within their respective half-lines, so a genuine kink is allowed. -/
theorem supportingSlope_mem_oneSidedDerivatives {value : ℝ → ℝ}
    {nominalPremium leverage leftSlope rightSlope : ℝ}
    (hsupport : IsSupportingSlope value nominalPremium leverage)
    (hleft : HasDerivWithinAt value leftSlope (Iic nominalPremium) nominalPremium)
    (hright : HasDerivWithinAt value rightSlope (Ici nominalPremium) nominalPremium) :
    leverage ∈ Icc leftSlope rightSlope := by
  constructor
  · have hlimit := (hasDerivWithinAt_iff_tendsto_slope'
      (show nominalPremium ∉ Iio nominalPremium by simp)).mp
        (hleft.mono Iio_subset_Iic_self)
    apply le_of_tendsto hlimit
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    apply (div_le_iff_of_neg (sub_neg.mpr hx)).2
    have hs := hsupport x
    linarith
  · have hlimit := (hasDerivWithinAt_iff_tendsto_slope'
      (show nominalPremium ∉ Ioi nominalPremium by simp)).mp
        (hright.mono Ioi_subset_Ici_self)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    apply (le_div_iff₀ (sub_pos.mpr hx)).2
    have hs := hsupport x
    linarith

/-- Subtracting a selected affine gain subtracts its slope from any existing
within-set derivative. The first-order remainder is little-o of the premium increment. -/
theorem regret_remainder_isLittleO {value : ℝ → ℝ} {domain : Set ℝ}
    {nominalPremium sideSlope : ℝ}
    (hderiv : HasDerivWithinAt value sideSlope domain nominalPremium) (leverage : ℝ) :
    (fun premium => regret value (value nominalPremium) leverage nominalPremium premium -
      (sideSlope - leverage) * (premium - nominalPremium))
      =o[𝓝[domain] nominalPremium] (fun premium => premium - nominalPremium) := by
  apply hderiv.isLittleO.congr_left
  intro premium
  simp only [smul_eq_mul, regret]
  ring

/-- The right-hand kink loss has linear coefficient `rightSlope - leverage`. -/
theorem right_regret_remainder_isLittleO {value : ℝ → ℝ}
    {nominalPremium rightSlope : ℝ}
    (hright : HasDerivWithinAt value rightSlope (Ici nominalPremium) nominalPremium)
    (leverage : ℝ) :
    (fun premium => regret value (value nominalPremium) leverage nominalPremium premium -
      (rightSlope - leverage) * (premium - nominalPremium))
      =o[𝓝[Ici nominalPremium] nominalPremium] (fun premium => premium - nominalPremium) := by
  exact regret_remainder_isLittleO hright leverage

/-- The left-hand kink loss has coefficient `leverage - leftSlope` with respect
to the positive leftward distance `nominalPremium - premium`. -/
theorem left_regret_remainder_isLittleO {value : ℝ → ℝ}
    {nominalPremium leftSlope : ℝ}
    (hleft : HasDerivWithinAt value leftSlope (Iic nominalPremium) nominalPremium)
    (leverage : ℝ) :
    (fun premium => regret value (value nominalPremium) leverage nominalPremium premium -
      (leverage - leftSlope) * (nominalPremium - premium))
      =o[𝓝[Iic nominalPremium] nominalPremium] (fun premium => nominalPremium - premium) := by
  have h : (fun premium => regret value (value nominalPremium) leverage nominalPremium premium -
      (leverage - leftSlope) * (nominalPremium - premium))
      =o[𝓝[Iic nominalPremium] nominalPremium] (fun premium => premium - nominalPremium) := by
    apply hleft.isLittleO.congr_left
    intro premium
    simp only [smul_eq_mul, regret]
    ring
  simpa only [neg_sub] using h.neg_right

/-- A strict slope jump forces a positive first-order loss coefficient on at least
one side; the larger coefficient is at least half the slope jump. -/
theorem strict_kink_forces_linear_coefficient {value : ℝ → ℝ}
    {nominalPremium leverage leftSlope rightSlope : ℝ}
    (hsupport : IsSupportingSlope value nominalPremium leverage)
    (hleft : HasDerivWithinAt value leftSlope (Iic nominalPremium) nominalPremium)
    (hright : HasDerivWithinAt value rightSlope (Ici nominalPremium) nominalPremium)
    (hjump : leftSlope < rightSlope) :
    0 ≤ rightSlope - leverage ∧ 0 ≤ leverage - leftSlope ∧
      (rightSlope - leftSlope) / 2 ≤ max (rightSlope - leverage) (leverage - leftSlope) ∧
      0 < max (rightSlope - leverage) (leverage - leftSlope) := by
  have hbracket := supportingSlope_mem_oneSidedDerivatives hsupport hleft hright
  have hmaxRight := le_max_left (rightSlope - leverage) (leverage - leftSlope)
  have hmaxLeft := le_max_right (rightSlope - leverage) (leverage - leftSlope)
  refine ⟨sub_nonneg.mpr hbracket.2, sub_nonneg.mpr hbracket.1, ?_, ?_⟩ <;> linarith

end Switching.PremiumCurvature
