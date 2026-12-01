import ItoPort.NormalizedPairArea
import Switching.PairCurveSmooth
import Switching.PairAreaQuadraticBounds

/-!
# Explicit normalized peak and flux bounds

The normalized flux has its actual maximum at state one.  A flux bound on
one positive compact interval gives a bound on the actual Gamma density,
and hence a quadratic upper envelope for the actual pair-curve deficit.
All constants are local scalar bounds on explicit functions; no area or
small-cost conclusion is assumed.
-/
noncomputable section
namespace ItoPort.NormalizedPeakBounds
open Switching Set Filter NormalizedPairArea
open scoped Topology

private theorem normalized_flux_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    HasDerivAt (flux F) (((1-x)*GammaMeasure.density F x)/qScale F) x := by
  apply ((GreenPoisson.flux_hasDerivAt hF hx).div_const (qScale F)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [actual_flux_eq hF hy]
  exact (mul_div_cancel_left₀ _ (qScale_pos hF).ne').symm

theorem flux_monotoneOn {F : ℝ} (hF : 1 < F) : MonotoneOn (flux F) (Ioc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
  · intro x hx
    exact (normalized_flux_hasDerivAt hF hx.1).continuousAt.continuousWithinAt
  · intro x hx
    exact (normalized_flux_hasDerivAt hF (interior_subset hx).1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(normalized_flux_hasDerivAt hF (interior_subset hx).1).deriv]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (interior_subset hx).2)
      (GammaMeasure.density_pos hF (interior_subset hx).1).le) (qScale_pos hF).le

theorem flux_antitoneOn {F : ℝ} (hF : 1 < F) : AntitoneOn (flux F) (Ici 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
  · intro x hx
    exact (normalized_flux_hasDerivAt hF (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    exact (normalized_flux_hasDerivAt hF (zero_lt_one.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(normalized_flux_hasDerivAt hF (zero_lt_one.trans_le (interior_subset hx))).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hx))
        (GammaMeasure.density_pos hF (zero_lt_one.trans_le (interior_subset hx))).le)
      (qScale_pos hF).le

theorem flux_le_peak {F x : ℝ} (hF : 1 < F) (hx : 0 < x) : flux F x ≤ flux F 1 := by
  rcases le_total x 1 with h | h
  · exact flux_monotoneOn hF ⟨hx,h⟩ ⟨zero_lt_one,le_rfl⟩ h
  · exact flux_antitoneOn hF (by show (1:ℝ) ≤ 1; rfl) h h

/-- The lower bound only needs the two endpoints, even when the interval
crosses the maximum of the flux. -/
theorem flux_lower_on {F a b x Q : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hx : x ∈ Icc a b) (hqa : Q ≤ flux F a) (hqb : Q ≤ flux F b) : Q ≤ flux F x := by
  rcases le_total x 1 with h | h
  · exact hqa.trans (flux_monotoneOn hF ⟨ha,hx.1.trans h⟩ ⟨ha.trans_le hx.1,h⟩ hx.1)
  · exact hqb.trans (flux_antitoneOn hF h (h.trans hx.2) hx.2)

/-- A local upper bound uses the appropriate endpoint, or the actual peak
when the compact interval straddles state one. -/
theorem flux_upper_on {F a b x Q : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hx : x ∈ Icc a b)
    (hQ : (b ≤ 1 ∧ flux F b ≤ Q) ∨ (1 ≤ a ∧ flux F a ≤ Q) ∨ flux F 1 ≤ Q) :
    flux F x ≤ Q := by
  rcases hQ with ⟨hb,hq⟩ | ⟨ha1,hq⟩ | hq
  · exact (flux_monotoneOn hF ⟨ha.trans_le hx.1,hx.2.trans hb⟩
      ⟨ha.trans_le (hx.1.trans hx.2),hb⟩ hx.2).trans hq
  · exact (flux_antitoneOn hF ha1 (ha1.trans hx.1) hx.1).trans hq
  · exact (flux_le_peak hF (ha.trans_le hx.1)).trans hq

theorem density_bound {F a x Q : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hax : a ≤ x) (hQ : flux F x ≤ Q) :
    GammaMeasure.density F x ≤ qScale F * F * Q / a := by
  have hx := ha.trans_le hax
  have he : GammaMeasure.density F x = F * GreenPoisson.flux F x / x := by
    change _ = F * (x * GammaMeasure.density F x / F) / x
    field_simp [(ThetaKernel.parameter_pos hF).ne', hx.ne']
  rw [he, actual_flux_eq hF hx]
  have hnon := (flux_pos (F := F) hx).le.trans hQ
  calc
    F * (qScale F * flux F x) / x ≤ F * (qScale F * Q) / x := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hQ (qScale_pos hF).le)
        (ThetaKernel.parameter_pos hF).le) hx.le
    _ ≤ F * (qScale F * Q) / a :=
      div_le_div_of_nonneg_left (mul_nonneg (ThetaKernel.parameter_pos hF).le
        (mul_nonneg (qScale_pos hF).le hnon)) ha hax
    _ = _ := by ring

/-- Only the density-flux identity and the exact first derivative are used;
there is no unverified second-derivative numerical enclosure. -/
theorem quadratic_deficit {F eta i j a b x Q : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (ha : 0 < a) (hp : PairArea.peak eta i j ∈ Icc a b) (hx : x ∈ Icc a b)
    (hQ : ∀ y ∈ Icc a b, flux F y ≤ Q) :
    curve F eta i j (PairArea.peak eta i j) - curve F eta i j x ≤
      (F * Q / a * (j-i) * ((i+j)/2) / 2) * (x-PairArea.peak eta i j)^2 := by
  have hm : 0 < (i+j)/2 := by linarith
  have hp0 := PairArea.peak_pos heta hm
  have hx0 := ha.trans_le hx.1
  have hmid : (i+j)/2*PairArea.peak eta i j = eta := by
    unfold PairArea.peak
    field_simp [show i+j ≠ 0 by linarith]
  have hQ0 : 0 ≤ Q := (flux_pos (F := F) hp0).le.trans (hQ _ hp)
  have hD (y : ℝ) (hy : y ∈ uIcc (PairArea.peak eta i j) x) : y ∈ Icc a b :=
    (uIcc_subset_Icc hp hx) hy
  have h := PairCurveSmooth.abs_sub_le_quadratic_of_derivative_control
    (f := PairArea.curve F eta i j) (p := PairArea.peak eta i j) (x := x)
    (C := (qScale F * F * Q / a)*(j-i)*((i+j)/2))
    (fun y hy => (PairArea.curve_hasDerivAt hF (ha.trans_le (hD y hy).1)
      eta i j).differentiableAt.differentiableWithinAt) (by
      intro y hy
      have hy0 := ha.trans_le (hD y hy).1
      rw [(PairArea.curve_hasDerivAt hF hy0 eta i j).deriv]
      have he : eta-(i+j)/2*y = -((i+j)/2)*(y-PairArea.peak eta i j) := by nlinarith [hmid]
      rw [he, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (GammaMeasure.density_pos hF hy0), abs_of_pos (sub_pos.mpr hij), abs_of_pos hm]
      have hd := density_bound hF ha (hD y hy).1 (hQ y (hD y hy))
      nlinarith [mul_le_mul_of_nonneg_right hd
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hij.le) hm.le) (abs_nonneg (y-PairArea.peak eta i j)))])
  have hle := (le_abs_self (PairArea.curve F eta i j (PairArea.peak eta i j)-PairArea.curve F eta i j x)).trans
    ((abs_sub_comm _ _).le.trans h)
  rw [actual_curve_eq hF hp0, actual_curve_eq hF hx0] at hle
  unfold gain at hle
  have hscale := qScale_pos hF
  apply (mul_le_mul_iff_right₀ hscale).mp
  convert hle using 1 <;> ring

end ItoPort.NormalizedPeakBounds
