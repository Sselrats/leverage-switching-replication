import Switching.EdgeCeiling
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Asymptotics of the actual sigma integral

Under the explicit EdgeCeiling hypotheses and right derivative `k > 0` of
Theta at zero, this file proves
`2 * (m - eta) * sigma Theta eta m -> eta^2 / k` as `m -> infinity`.

The lower bound is derived from actual integrals: any trial endpoint gives
a truncated integral below sigma, the right derivative supplies a local
linear upper estimate for Theta, and integration at the explicit trial
point gives the asymptotic lower bound. No asymptotic property of sigma is
assumed. Identifying Theta with the CIR ratio and verifying its derivative
remain model-specific external obligations.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology
open Switching.EdgeCeiling

namespace Switching.SigmaAsymptotics

/-- Every nonnegative trial endpoint gives a lower bound for the genuine
half-line positive-part integral. Its integrability is proved from the
EdgeCeiling hypotheses, not assumed or bypassed. -/
theorem truncatedSigma_le_sigma (Theta : ℝ → ℝ) (eta k m z : ℝ)
    (heta : 0 < eta) (hk : 0 < k) (hm : eta < m) (hz : 0 ≤ z)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    truncatedSigma Theta eta m z ≤ sigma Theta eta m := by
  have hr : ContinuousOn (residual Theta eta m) (Icc 0 z) :=
    continuousOn_const.sub (continuousOn_const.mul (hcont.mono (fun _ hx => hx.1)))
  have hp : ContinuousOn (positiveResidual Theta eta m) (Icc 0 z) := by
    intro x hx
    exact Filter.Tendsto.max (hr x hx) continuousWithinAt_const
  have hi := sigma_integrable Theta eta k m heta hk hm hcont hzero hmono htangent
  calc
    truncatedSigma Theta eta m z = ∫ x in Icc 0 z, residual Theta eta m x := by
      rw [truncatedSigma, intervalIntegral.integral_of_le hz, integral_Icc_eq_integral_Ioc]
    _ ≤ ∫ x in Icc 0 z, positiveResidual Theta eta m x := by
      apply setIntegral_mono_on hr.integrableOn_Icc hp.integrableOn_Icc measurableSet_Icc
      intro x _
      exact le_max_left _ _
    _ ≤ sigma Theta eta m := by
      exact setIntegral_mono_set hi
        (Filter.Eventually.of_forall (fun _ => le_max_right _ _))
        (Filter.Eventually.of_forall (fun _ hx => hx.1))

/-- The right derivative supplies a uniform linear upper estimate on a
small *closed* right interval, including its endpoint zero. -/
theorem local_linear_upper_of_right_derivative (Theta : ℝ → ℝ) (k q : ℝ)
    (hzero : Theta 0 = 1) (hderiv : HasDerivWithinAt Theta k (Ici 0) 0)
    (hq : k < q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc 0 δ, Theta x - 1 ≤ q * x := by
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), slope Theta 0 x < q :=
    hderiv.Ioi_of_Ici.limsup_slope_le' (by simp) hq
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 he
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    simp [hzero]
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hs := hsub ⟨hxpos, hx.2⟩
    change slope Theta 0 x < q at hs
    rw [slope_def_field, hzero, sub_zero] at hs
    exact ((div_lt_iff₀ hxpos).1 hs).le

/-- Integrating a local linear upper bound gives the corresponding
quadratic upper bound on the primitive. -/
theorem primitive_le_quadratic (Theta : ℝ → ℝ) (q δ z : ℝ)
    (hz : 0 ≤ z) (hzδ : z ≤ δ) (hcont : ContinuousOn Theta (Ici 0))
    (hupper : ∀ x ∈ Icc 0 δ, Theta x - 1 ≤ q * x) :
    primitive Theta z ≤ q * z ^ 2 / 2 := by
  have hTheta : ContinuousOn Theta (Icc 0 z) := hcont.mono (fun _ hx => hx.1)
  have hf : IntervalIntegrable (fun x => Theta x - 1) volume 0 z :=
    (hTheta.sub continuousOn_const).intervalIntegrable_of_Icc hz
  have hg : IntervalIntegrable (fun x : ℝ => q * x) volume 0 z :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 z
  have hi := intervalIntegral.integral_mono_on hz hf hg
    (fun x hx => hupper x ⟨hx.1, hx.2.trans hzδ⟩)
  simpa only [primitive, integral_linear_zero] using hi

/-- The explicit trial point gives a quantitative lower bound whenever it
lies inside the interval on which the local linear estimate holds. -/
theorem sigma_lower_at_trial (Theta : ℝ → ℝ) (eta k q m δ : ℝ)
    (heta : 0 < eta) (hk : 0 < k) (hq : 0 < q) (hm : eta < m)
    (htrial : eta / (q * (m - eta)) ≤ δ)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x)
    (hupper : ∀ x ∈ Icc 0 δ, Theta x - 1 ≤ q * x) :
    eta ^ 2 / (2 * q * (m - eta)) ≤ sigma Theta eta m := by
  let z := eta / (q * (m - eta))
  have hd : 0 < m - eta := sub_pos.mpr hm
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hprimitive := primitive_le_quadratic Theta q δ z hz htrial hcont hupper
  calc
    eta ^ 2 / (2 * q * (m - eta)) = eta * z - (m - eta) * q * z ^ 2 / 2 := by
      dsimp [z]
      field_simp [ne_of_gt hq, ne_of_gt hd]
      ring
    _ ≤ eta * z - (m - eta) * primitive Theta z := by
      nlinarith [mul_le_mul_of_nonneg_left hprimitive hd.le]
    _ = truncatedSigma Theta eta m z := (truncatedSigma_eq Theta eta m z hz hcont).symm
    _ ≤ sigma Theta eta m :=
      truncatedSigma_le_sigma Theta eta k m z heta hk hm hz hcont hzero hmono htangent

/-- Every slope `q > k` gives an eventual lower bound on the scaled sigma;
the only local analytic input is the right derivative of Theta. -/
theorem eventually_scaled_sigma_lower (Theta : ℝ → ℝ) (eta k q : ℝ)
    (heta : 0 < eta) (hk : 0 < k) (hqk : k < q)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x)
    (hderiv : HasDerivWithinAt Theta k (Ici 0) 0) :
    ∀ᶠ m : ℝ in atTop, eta ^ 2 / q ≤ 2 * (m - eta) * sigma Theta eta m := by
  have hq : 0 < q := hk.trans hqk
  obtain ⟨δ, hδ, hupper⟩ := local_linear_upper_of_right_derivative Theta k q hzero hderiv hqk
  filter_upwards [eventually_gt_atTop eta, eventually_ge_atTop (eta + eta / (q * δ))] with m hm hlarge
  have hd : 0 < m - eta := sub_pos.mpr hm
  have htrial : eta / (q * (m - eta)) ≤ δ := by
    apply (div_le_iff₀ (mul_pos hq hd)).2
    have hsmall : eta / (q * δ) ≤ m - eta := by linarith
    have hprod := (div_le_iff₀ (mul_pos hq hδ)).1 hsmall
    nlinarith
  have hs := sigma_lower_at_trial Theta eta k q m δ heta hk hq hm htrial
    hcont hzero hmono htangent hupper
  have hs' := (div_le_iff₀ (by positivity : 0 < 2 * q * (m - eta))).1 hs
  apply (div_le_iff₀ hq).2
  nlinarith

/-- The strict tangent ceiling yields the matching upper bound after scaling. -/
theorem scaled_sigma_lt (Theta : ℝ → ℝ) (eta k m : ℝ)
    (heta : 0 < eta) (hk : 0 < k) (hm : eta < m)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    2 * (m - eta) * sigma Theta eta m < eta ^ 2 / k := by
  have hs := sigma_lt Theta eta k m heta hk hm hcont hzero hmono htangent
  have hd : 0 < m - eta := sub_pos.mpr hm
  have hs' := (lt_div_iff₀ (by positivity : 0 < 2 * k * (m - eta))).1 hs
  apply (lt_div_iff₀ hk).2
  nlinarith

/-- The actual positive-part sigma integral has the manuscript's scaled
asymptotic, derived from the right derivative at zero and explicit trials. -/
theorem scaled_sigma_tendsto (Theta : ℝ → ℝ) (eta k : ℝ)
    (heta : 0 < eta) (hk : 0 < k)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x)
    (hderiv : HasDerivWithinAt Theta k (Ici 0) 0) :
    Tendsto (fun m : ℝ => 2 * (m - eta) * sigma Theta eta m) atTop (𝓝 (eta ^ 2 / k)) := by
  have heta2 : 0 < eta ^ 2 := sq_pos_of_pos heta
  have hlimit : 0 < eta ^ 2 / k := div_pos heta2 hk
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b, hblow, hbhigh⟩ := exists_between (max_lt ha hlimit)
    have hb : 0 < b := (le_max_right a 0).trans_lt hblow
    have hab : a < b := (le_max_left a 0).trans_lt hblow
    let q := eta ^ 2 / b
    have hqk : k < q := by
      dsimp [q]
      apply (lt_div_iff₀ hb).2
      have hbk := (lt_div_iff₀ hk).1 hbhigh
      nlinarith
    have he := eventually_scaled_sigma_lower Theta eta k q heta hk hqk
      hcont hzero hmono htangent hderiv
    have hqeq : eta ^ 2 / q = b := by
      dsimp [q]
      field_simp [ne_of_gt hb, ne_of_gt heta2]
    filter_upwards [he] with m hm
    rw [hqeq] at hm
    exact hab.trans_le hm
  · intro b hb
    filter_upwards [eventually_gt_atTop eta] with m hm
    exact (scaled_sigma_lt Theta eta k m heta hk hm hcont hzero hmono htangent).trans hb

end Switching.SigmaAsymptotics
