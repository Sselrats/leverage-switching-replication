import Switching.ContactArea
import Switching.HighPremiumArea
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import ItoPort.CanonicalObstacleShape
import ItoPort.CIRScaleTail
import ItoPort.CanonicalScaleShape

/-!
# Boundary limits for the actual canonical obstacle

The tail constants are derived from the gamma-normalized pair curve and the
proved CIR tail ratio. No asymptotic expansion or boundary condition is an
input. The entrance primitive is identified with its continuous theta
extension, so its finite limit is also obtained from the actual definition.
-/

noncomputable section
namespace ItoPort.CanonicalObstacleLimits
open Switching Set Filter MeasureTheory
open scoped Topology

/-- Actual tail quotient, including its finite first correction. -/
theorem curve_tail_quotient_eq {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta r i : ℝ) :
    (PairArea.curve F eta r i x - PairCost.meanReward eta i) /
        GreenPoisson.flux F x =
      (i - r) * (((r + i) / 2 - eta) * GreenPoisson.downwardDensity F x +
        (r + i) / 2) := by
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  unfold PairArea.curve PairCost.pairCurve PairCost.meanReward GreenPoisson.downwardDensity
  change (eta * r - r ^ 2 / 2 + (i - r) *
    ((eta - (r + i) / 2) * GreenPoisson.cumulative F x +
      (r + i) / 2 * GreenPoisson.flux F x) - (eta * i - i ^ 2 / 2)) /
        GreenPoisson.flux F x = _
  field_simp
  ring

theorem curve_tail_quotient_tendsto {F : ℝ} (hF : 1 < F) (eta r i : ℝ) :
    Tendsto (fun x => (PairArea.curve F eta r i x - PairCost.meanReward eta i) /
      GreenPoisson.flux F x) atTop (𝓝 ((i ^ 2 - r ^ 2) / 2)) := by
  have ht := ((GammaTailRatio.downwardDensity_tendsto_zero hF).const_mul
    ((r + i) / 2 - eta)).add_const ((r + i) / 2)
  have ht' := ht.const_mul (i - r)
  have hc : (i - r) * (((r + i) / 2 - eta) * 0 + (r + i) / 2) =
      (i ^ 2 - r ^ 2) / 2 := by ring
  rw [hc] at ht'
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (curve_tail_quotient_eq hF hx eta r i).symm

theorem A_eq_theta_integral {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    ContactArea.A F x = ∫ y in (1 : ℝ)..x, ThetaKernel.theta F y := by
  apply intervalIntegral.integral_congr_uIoo
  intro y hy
  have hy0 : 0 < y := (lt_min zero_lt_one hx).trans hy.1
  exact CIRRatio.gamma_cumulative_div_flux hF hy0

/-- The actual upward primitive has a finite entrance limit. -/
theorem A_tendsto_zero {F : ℝ} (hF : 1 < F) :
    Tendsto (ContactArea.A F) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y in (1 : ℝ)..0, ThetaKernel.theta F y)) := by
  have hc := ThetaKernel.theta_continuous hF
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 1 0) (hc.stronglyMeasurableAtFilter volume (𝓝 0)) hc.continuousAt
  apply (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (A_eq_theta_integral hF hx).symm

/-- An eventually positive limiting derivative forces genuine divergence.
This elementary comparison is used for the shifted actual obstacle. -/
theorem tendsto_atTop_of_hasDerivAt_tendsto_pos {f f' : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d) (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x)
    (hlim : Tendsto f' atTop (𝓝 d)) : Tendsto f atTop atTop := by
  have hb : ∀ᶠ x in atTop, d / 2 < f' x :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hf.and hb)
  have hm : MonotoneOn (fun x => f x - d / 2 * x) (Ici R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici R)
    · intro x hx
      exact ((hR x hx).1.sub ((hasDerivAt_id x).const_mul (d / 2))).continuousAt.continuousWithinAt
    · intro x hx
      exact ((hR x (interior_subset hx)).1.sub
        ((hasDerivAt_id x).const_mul (d / 2))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hh : HasDerivAt (fun y => f y - d / 2 * y) (f' x - d / 2) x := by
        convert! ((hR x (interior_subset hx)).1.sub
          ((hasDerivAt_id x).const_mul (d / 2))) using 1
        simp
      rw [hh.deriv]
      linarith [(hR x (interior_subset hx)).2]
  have hbound : ∀ᶠ x in atTop, f R - d / 2 * R + d / 2 * x ≤ f x := by
    filter_upwards [eventually_ge_atTop R] with x hx
    have hh := hm (by simp) hx hx
    linarith
  have ht : Tendsto (fun x : ℝ => d / 2 * x) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) tendsto_id
  exact tendsto_atTop_mono' atTop hbound (tendsto_atTop_add_const_left atTop _ ht)

theorem tendsto_atBot_of_hasDerivAt_tendsto_neg {f f' : ℝ → ℝ} {d : ℝ}
    (hd : d < 0) (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x)
    (hlim : Tendsto f' atTop (𝓝 d)) : Tendsto f atTop atBot := by
  have hh : ∀ᶠ x in atTop, HasDerivAt (fun y => -f y) (-f' x) x :=
    hf.mono fun _ hx => hx.neg
  have ht := tendsto_atTop_of_hasDerivAt_tendsto_pos (neg_pos.mpr hd) hh hlim.neg
  simpa only [Function.comp_def, neg_neg] using tendsto_neg_atTop_atBot.comp ht

/-- Finite entrance limit and a negative infinite tail bound a continuous
scale-coordinate obstacle globally above. -/
theorem bddAbove_range_of_continuous_limits {f : ℝ → ℝ} {L : ℝ}
    (hc : Continuous f) (hl : Tendsto f atBot (𝓝 L))
    (hr : Tendsto f atTop atBot) : BddAbove (range f) := by
  have hlb : ∀ᶠ x in atBot, f x < L + 1 :=
    hl.eventually (Iio_mem_nhds (by linarith))
  have hrb : ∀ᶠ x in atTop, f x ≤ L + 1 := (tendsto_atBot.1 hr) (L + 1)
  obtain ⟨a, ha⟩ := eventually_atBot.1 hlb
  obtain ⟨b, hb⟩ := eventually_atTop.1 hrb
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hc.continuousOn (s := Icc a b))
  refine ⟨max M (L + 1), ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hxa : x ≤ a
  · exact (ha x hxa).le.trans (le_max_right _ _)
  by_cases hbx : b ≤ x
  · exact (hb x hbx).trans (le_max_right _ _)
  exact (hM (mem_image_of_mem f ⟨(not_le.mp hxa).le,
    (not_le.mp hbx).le⟩)).trans (le_max_left _ _)

open CanonicalObstacleShape

theorem transformed_tendsto_zero {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    Tendsto (transformed F eta cost r i j) (𝓝[>] (0 : ℝ))
      (𝓝 (obstacle F eta cost r j 0 -
        (PairPremiumRegularity.value F cost r j eta - PairCost.meanReward eta i) *
          ∫ y in (1 : ℝ)..0, ThetaKernel.theta F y)) := by
  obtain ⟨ha, hap, hpb, hra, hrb, _⟩ :=
    PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  have hl := (ActivePairBias.lowerBias_C1 hF ha hra cost).continuous
  have hu := (ActivePairBias.upperBias_C1 hF (ha.trans (hap.trans hpb)) hrb).continuous
  have ho : Continuous (obstacle F eta cost r j) := (hl.max hu).sub continuous_const
  have hp := ((A_tendsto_zero hF).const_mul
    (PairPremiumRegularity.value F cost r j eta - PairCost.meanReward eta i)).sub
      (((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_mul (i ^ 2)).div_const 2)
  have ht := (ho.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub hp
  convert! ht using 1
  simp only [mul_zero, zero_div, sub_zero]

def shifted (F eta cost r i j x : ℝ) : ℝ :=
  transformed F eta cost r i j x -
    (PairCost.meanReward eta i - PairPremiumRegularity.value F cost r j eta) * ContactArea.E F x

theorem shifted_eventually_hasDerivAt {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    ∀ᶠ x in atTop, HasDerivAt (shifted F eta cost r i j)
      ((PairArea.curve F eta r i x - PairCost.meanReward eta i) /
        GreenPoisson.flux F x) x := by
  obtain ⟨z, hz⟩ := exists_geometry (i := i) hF hc hr hrj hactive
  filter_upwards [eventually_gt_atTop (max z 0)] with x hx
  have hx0 : 0 < x := (le_max_right _ _).trans_lt hx
  have hq := (GreenPoisson.flux_pos hF hx0).ne'
  convert! (hz.right_deriv x ((le_max_left _ _).trans_lt hx)).sub
    ((ContactArea.E_hasDerivAt hF hx0).const_mul
      (PairCost.meanReward eta i - PairPremiumRegularity.value F cost r j eta)) using 1
  unfold rightSlope
  field_simp
  ring

theorem shifted_deriv_tendsto {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    Tendsto (deriv (shifted F eta cost r i j)) atTop (𝓝 ((i ^ 2 - r ^ 2) / 2)) := by
  apply (curve_tail_quotient_tendsto hF eta r i).congr'
  filter_upwards [shifted_eventually_hasDerivAt hF hc hr hrj hactive] with x hx
  exact hx.deriv.symm

theorem shifted_tendsto_atTop {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    Tendsto (shifted F eta cost r i j) atTop atTop := by
  have hd : 0 < (i ^ 2 - r ^ 2) / 2 := by nlinarith
  exact tendsto_atTop_of_hasDerivAt_tendsto_pos hd
    (shifted_eventually_hasDerivAt hF hc hr hrj hactive)
    (curve_tail_quotient_tendsto hF eta r i)

/-- Multiplying the actual pair-curve correction by the actual scale has a
finite, strictly positive limit when the two labels are ordered. -/
theorem E_mul_curve_tail_tendsto {F : ℝ} (hF : 1 < F) (eta r i : ℝ) :
    Tendsto (fun x => ContactArea.E F x *
      (PairArea.curve F eta r i x - PairCost.meanReward eta i)) atTop
      (𝓝 ((i ^ 2 - r ^ 2) / (2 * F))) := by
  have ht := (CIRScaleTail.flux_mul_E_tendsto hF).mul
    (curve_tail_quotient_tendsto hF eta r i)
  have he : (1 / F) * ((i ^ 2 - r ^ 2) / 2) = (i ^ 2 - r ^ 2) / (2 * F) := by ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  field_simp

/-- The actual tangent intercept diverges, not merely its linear asymptote. -/
theorem transformed_intercept_tendsto {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    Tendsto (fun x => transformed F eta cost r i j x - ContactArea.E F x *
      (PairArea.curve F eta r i x - PairPremiumRegularity.value F cost r j eta))
      atTop atTop := by
  have ht := (shifted_tendsto_atTop hF hc hr hri hrj hactive).atTop_add
    (E_mul_curve_tail_tendsto hF eta r i).neg
  convert! ht using 1
  ext x
  unfold shifted
  ring

/-- Finite entrance limit in the genuine scale coordinate. The literal
composition is definitionally the shared `CanonicalScaleShape.scaled`. -/
theorem exists_scaled_entrance_limit {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    ∃ L : ℝ, Tendsto (fun y => transformed F eta cost r i j (CIRScaleCoordinate.inverse hF y))
      atBot (𝓝 L) := by
  exact ⟨_, (transformed_tendsto_zero hF hc hr hrj hactive).comp
    (CIRScaleCoordinate.inverse_tendsto_atBot hF)⟩

theorem scaled_eventually_hasDerivAt {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    ∀ᶠ y in atTop, HasDerivAt
      (fun y => transformed F eta cost r i j (CIRScaleCoordinate.inverse hF y))
      (rightSlope F eta (PairPremiumRegularity.value F cost r j eta) r i
        (CIRScaleCoordinate.inverse hF y)) y := by
  obtain ⟨z, hz⟩ := exists_geometry (i := i) hF hc hr hrj hactive
  have he : ∀ᶠ y in atTop, z < CIRScaleCoordinate.inverse hF y :=
    (CIRScaleCoordinate.inverse_tendsto_atTop hF).eventually (eventually_gt_atTop z)
  filter_upwards [he] with y hy
  have hq := (GreenPoisson.flux_pos hF (CIRScaleCoordinate.inverse_pos hF y)).ne'
  convert! (hz.right_deriv _ hy).comp y (CIRScaleCoordinate.inverse_hasDerivAt hF y) using 1
  field_simp

theorem scaled_deriv_tendsto {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    Tendsto (deriv (fun y => transformed F eta cost r i j (CIRScaleCoordinate.inverse hF y)))
      atTop (𝓝 (PairCost.meanReward eta i - PairPremiumRegularity.value F cost r j eta)) := by
  have ht := ((HighPremiumArea.curve_tendsto hF eta r i).sub_const
    (PairPremiumRegularity.value F cost r j eta)).comp (CIRScaleCoordinate.inverse_tendsto_atTop hF)
  apply ht.congr'
  filter_upwards [scaled_eventually_hasDerivAt hF hc hr hrj hactive] with y hy
  exact hy.deriv.symm

theorem scaled_tendsto_atBot {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    Tendsto (fun y => transformed F eta cost r i j (CIRScaleCoordinate.inverse hF y))
      atTop atBot := by
  have hneg := sub_neg.mpr
    (CanonicalDeletionSetup.middle_mean_lt_outer_value hF hc hr hri hactive hD)
  exact tendsto_atBot_of_hasDerivAt_tendsto_neg hneg
    (scaled_eventually_hasDerivAt hF hc hr hrj hactive)
    (((HighPremiumArea.curve_tendsto hF eta r i).sub_const
      (PairPremiumRegularity.value F cost r j eta)).comp
        (CIRScaleCoordinate.inverse_tendsto_atTop hF))

theorem scaled_intercept_tendsto {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    Tendsto (fun y => transformed F eta cost r i j (CIRScaleCoordinate.inverse hF y) -
      y * deriv (fun y => transformed F eta cost r i j (CIRScaleCoordinate.inverse hF y)) y)
      atTop atTop := by
  have ht := (transformed_intercept_tendsto hF hc hr hri hrj hactive).comp
    (CIRScaleCoordinate.inverse_tendsto_atTop hF)
  apply ht.congr'
  filter_upwards [scaled_eventually_hasDerivAt hF hc hr hrj hactive] with y hy
  dsimp only [Function.comp_def]
  rw [CIRScaleCoordinate.E_inverse, hy.deriv]
  rfl

theorem scaled_bddAbove {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    BddAbove (range (fun y => transformed F eta cost r i j (CIRScaleCoordinate.inverse hF y))) := by
  obtain ⟨L, hL⟩ := exists_scaled_entrance_limit (i := i) hF hc hr hrj hactive
  have hcont : Continuous (fun y => transformed F eta cost r i j (CIRScaleCoordinate.inverse hF y)) :=
    (transformed_continuousOn hF hc hr hrj hactive).comp_continuous
      (CIRScaleCoordinate.inverse_continuous hF) (CIRScaleCoordinate.inverse_pos hF)
  exact bddAbove_range_of_continuous_limits hcont hL
    (scaled_tendsto_atBot hF hc hr hri hrj hactive hD)

/-- Every analytic input for the explicit capped-tangent majorant follows
from the actual canonical pair data. In particular neither the right-tail
intercept limit nor a global obstacle bound is an input. -/
theorem scaled_majorant_data {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    ∃ R : ℝ, ConcaveOn ℝ (Ici R) (CanonicalScaleShape.scaled hF eta cost r i j) ∧
      (∀ y ∈ Ici R, DifferentiableAt ℝ (CanonicalScaleShape.scaled hF eta cost r i j) y) ∧
      BddAbove (range (CanonicalScaleShape.scaled hF eta cost r i j)) ∧
      (∀ᶠ y in atTop, deriv (CanonicalScaleShape.scaled hF eta cost r i j) y < 0) ∧
      Tendsto (fun y => CanonicalScaleShape.scaled hF eta cost r i j y -
        y * deriv (CanonicalScaleShape.scaled hF eta cost r i j) y) atTop atTop := by
  obtain ⟨R, hconc, hdiff, _⟩ := CanonicalScaleShape.exists_right_tail hF hc hr hri hij hactive
  refine ⟨R, hconc, hdiff, scaled_bddAbove hF hc hr hri (hri.trans hij) hactive hD, ?_,
    scaled_intercept_tendsto hF hc hr hri (hri.trans hij) hactive⟩
  have hneg := sub_neg.mpr
    (CanonicalDeletionSetup.middle_mean_lt_outer_value hF hc hr hri hactive hD)
  exact (scaled_deriv_tendsto hF hc hr (hri.trans hij) hactive).eventually (Iio_mem_nhds hneg)

end ItoPort.CanonicalObstacleLimits
