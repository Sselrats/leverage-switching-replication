import Switching.ActivePairHuber
import Switching.LocalWeightTaylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The actual pair area in a quadratic coordinate

This module is conditional on an explicitly supplied coordinate and its
quadratic curve identity. It does not assume an area identity, nor construct
the coordinate. The actual positive-part area is first localized to its
actual root band, and then transformed by the interval substitution theorem.
Local C2 regularity of the resulting weight yields a proved fifth-order
remainder, including the exact area equation for an actual band.
-/

noncomputable section
namespace Switching.PairAreaCoordinate
open Set Filter MeasureTheory
open scoped Topology Asymptotics

/-- The Jacobian and reciprocal flux in the quadratic coordinate. -/
def weight (F a : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  a * deriv x t / GreenPoisson.flux F (x t)

/-- All hypotheses concern the coordinate, its endpoints, and the actual
curve. No transformed integral or area estimate is part of this data. -/
structure Coordinates (F eta i j g u v a w : ℝ) (x : ℝ → ℝ) : Prop where
  width_nonneg : 0 ≤ w
  curvature_pos : 0 < a
  lower_endpoint : x (-w) = u
  upper_endpoint : x w = v
  positive : ∀ t ∈ Icc (-w) w, 0 < x t
  hasDerivAt : ∀ t ∈ Icc (-w) w, HasDerivAt x (deriv x t) t
  continuous_deriv : ContinuousOn (deriv x) (Icc (-w) w)
  quadratic : ∀ t ∈ Icc (-w) w,
    PairArea.curve F eta i j (PairArea.peak eta i j) -
      PairArea.curve F eta i j (x t) = a * t ^ 2
  level : g = PairArea.curve F eta i j (PairArea.peak eta i j) - a * w ^ 2

/-- A local C3 coordinate at a positive state gives the required C2
Jacobian weight for the actual CIR flux. -/
theorem weight_contDiffAt {F a : ℝ} {x : ℝ → ℝ} (hF : 1 < F)
    (hx : ContDiffAt ℝ 3 x 0) (hx0 : 0 < x 0) :
    ContDiffAt ℝ 2 (weight F a x) 0 := by
  have hd : ContDiffAt ℝ 2 (deriv x) 0 := hx.derivWithin (by norm_num)
  have hx2 : ContDiffAt ℝ 2 x 0 := hx.of_le (by norm_num)
  have hq : ContDiffAt ℝ 2 (fun t => GreenPoisson.flux F (x t)) 0 :=
    ((PairCurveSmooth.flux_contDiffAt F hx0).of_le (by simp)).comp 0 hx2
  exact (contDiffAt_const.mul hd).div hq (GreenPoisson.flux_pos hF hx0).ne'

theorem weight_zero {F a p : ℝ} {x : ℝ → ℝ}
    (hx0 : x 0 = p) (hd0 : HasDerivAt x 1 0) :
    weight F a x 0 = a / GreenPoisson.flux F p := by
  simp only [weight, hd0.deriv, mul_one, hx0]

/-- Substitution in the actual area, after its positive-part integrand has
been localized to the actual two-root band. Monotonicity of the coordinate
is not needed by the interval substitution theorem. -/
theorem area_eq_weighted_integral {F eta cost i j g u v a w : ℝ} {x : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u v)
    (hc : Coordinates F eta i j g u v a w x) :
    PairArea.area F eta i j g =
      ∫ t in (-w)..w, (w ^ 2 - t ^ 2) * weight F a x t := by
  have hw : -w ≤ w := by linarith [hc.width_nonneg]
  have hcont : ContinuousOn (fun y => (PairArea.curve F eta i j y - g) /
      GreenPoisson.flux F y) (x '' uIcc (-w) w) := by
    rintro y ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (-w) w := by simpa only [uIcc_of_le hw] using ht
    have hh : ContinuousAt (fun y => (PairArea.curve F eta i j y - g) /
        GreenPoisson.flux F y) (x t) :=
      ((PairArea.curve_continuous hb.parameter eta i j).continuousAt.sub_const g).div
      (GreenPoisson.flux_hasDerivAt hb.parameter (hc.positive t ht')).continuousAt
      (GreenPoisson.flux_pos hb.parameter (hc.positive t ht')).ne'
    exact hh.continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (fun t ht => hc.hasDerivAt t (by simpa only [uIcc_of_le hw] using ht))
    (by simpa only [uIcc_of_le hw] using hc.continuous_deriv) hcont
  rw [PairArea.area_eq_bandArea_of_roots hb.parameter hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root]
  change (∫ y in u..v, (PairArea.curve F eta i j y - g) / GreenPoisson.flux F y) = _
  rw [hc.lower_endpoint, hc.upper_endpoint] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (-w) w := by simpa only [uIcc_of_le hw] using ht
  have hnum : PairArea.curve F eta i j (x t) - g = a * (w ^ 2 - t ^ 2) := by
    linarith [hc.quadratic t ht', hc.level]
  simp only [Function.comp_apply, hnum, weight]
  ring

theorem cost_eq_weighted_integral {F eta cost i j g u v a w : ℝ} {x : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u v)
    (hc : Coordinates F eta i j g u v a w x) :
    2 * cost = ∫ t in (-w)..w, (w ^ 2 - t ^ 2) * weight F a x t := by
  rw [← hb.area_eq]
  exact area_eq_weighted_integral hb hc

/-- For one fixed coordinate, a single radius and Taylor constant control
all actual bands whose symmetric coordinate width lies in that radius. -/
theorem exists_area_remainder_bound {F eta i j a : ℝ} {x : ℝ → ℝ}
    (hk : ContDiffAt ℝ 2 (weight F a x) 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ {cost g u v w : ℝ}, ActivePairHuber.Band F eta cost i j g u v →
        Coordinates F eta i j g u v a w x → w ≤ r →
        |PairArea.area F eta i j g - (4 / 3 : ℝ) * weight F a x 0 * w ^ 3| ≤
          (4 / 15 : ℝ) * C * w ^ 5 := by
  obtain ⟨r, C, hr, hC, hb⟩ := LocalWeightTaylor.exists_weighted_integral_bound hk
  refine ⟨r, C, hr, hC, fun hband hcoord hwr => ?_⟩
  rw [area_eq_weighted_integral hband hcoord]
  exact hb _ hcoord.width_nonneg hwr

theorem exists_cost_remainder_bound {F eta i j a : ℝ} {x : ℝ → ℝ}
    (hk : ContDiffAt ℝ 2 (weight F a x) 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ {cost g u v w : ℝ}, ActivePairHuber.Band F eta cost i j g u v →
        Coordinates F eta i j g u v a w x → w ≤ r →
        |2 * cost - (4 / 3 : ℝ) * weight F a x 0 * w ^ 3| ≤
          (4 / 15 : ℝ) * C * w ^ 5 := by
  obtain ⟨r, C, hr, hC, hb⟩ := exists_area_remainder_bound (eta := eta) (i := i) (j := j) hk
  refine ⟨r, C, hr, hC, fun hband hcoord hwr => ?_⟩
  rw [← hband.area_eq]
  exact hb hband hcoord hwr

/-- This is the eventual fifth-order estimate needed for cubic inversion.
The bands and their coordinate identities may vary along any filter, but
the local coordinate and its C2 weight are fixed. -/
theorem eventually_cost_remainder_bound {α : Type*} {l : Filter α}
    {F eta i j a : ℝ} {x : ℝ → ℝ} {cost g u v w : α → ℝ}
    (hk : ContDiffAt ℝ 2 (weight F a x) 0)
    (hb : ∀ᶠ t in l, ActivePairHuber.Band F eta (cost t) i j (g t) (u t) (v t))
    (hc : ∀ᶠ t in l, Coordinates F eta i j (g t) (u t) (v t) a (w t) x)
    (hw : Tendsto w l (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in l,
      |(4 / 3 : ℝ) * weight F a x 0 * w t ^ 3 - 2 * cost t| ≤ C * w t ^ 5 := by
  obtain ⟨r, C, hr, hC, hbound⟩ := exists_cost_remainder_bound (eta := eta) (i := i) (j := j) hk
  refine ⟨(4 / 15 : ℝ) * C, by positivity, ?_⟩
  filter_upwards [hb, hc, hw.eventually (eventually_lt_nhds hr)] with t hband hcoord hwr
  rw [abs_sub_comm]
  exact hbound hband hcoord hwr.le

end Switching.PairAreaCoordinate
end
