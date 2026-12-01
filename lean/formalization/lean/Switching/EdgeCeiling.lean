import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic edge ceiling from a strict tangent inequality

This formalizes the one-variable integral argument in Proposition
`prop:ceiling` and Supplement S2 of the v5.5 manuscript.  In particular,
the sigma bound is proved from continuity and `1 + k*x < Theta x`, not
assumed.  The positive-part integral on the entire nonnegative half-line
is reduced to a finite interval using a crossing and monotonicity.

The CIR identification `Theta = P/q`, its Kummer representation, and the
verification of these hypotheses for that specific function remain
outside this file.  The identification of pair switching costs with the
weighted sigma integral also remains a separate model-specific step.
-/

noncomputable section

open Set MeasureTheory

namespace Switching.EdgeCeiling

def residual (Theta : ℝ → ℝ) (eta m x : ℝ) : ℝ :=
  m - (m - eta) * Theta x

def primitive (Theta : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ x in 0..z, Theta x - 1

def truncatedSigma (Theta : ℝ → ℝ) (eta m z : ℝ) : ℝ :=
  ∫ x in 0..z, residual Theta eta m x

def positiveResidual (Theta : ℝ → ℝ) (eta m x : ℝ) : ℝ :=
  max (residual Theta eta m x) 0

def sigma (Theta : ℝ → ℝ) (eta m : ℝ) : ℝ :=
  ∫ x in Ici 0, positiveResidual Theta eta m x

/-- The linear integral, proved by reflection and linearity; no extra
special-function integral evaluation is used. -/
lemma integral_id_zero (z : ℝ) : (∫ x in (0 : ℝ)..z, x) = z ^ 2 / 2 := by
  have hreflect : (∫ x in (0 : ℝ)..z, z - x) = ∫ x in (0 : ℝ)..z, x := by
    simpa using intervalIntegral.integral_comp_sub_left (fun x : ℝ => x)
      (a := 0) (b := z) z
  have hc : IntervalIntegrable (fun _ : ℝ => z) volume 0 z :=
    continuous_const.intervalIntegrable 0 z
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 z :=
    continuous_id.intervalIntegrable 0 z
  rw [intervalIntegral.integral_sub hc hi, intervalIntegral.integral_const] at hreflect
  simp only [sub_zero, smul_eq_mul] at hreflect
  nlinarith

lemma integral_linear_zero (k z : ℝ) :
    (∫ x in (0 : ℝ)..z, k * x) = k * z ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id_zero]
  ring

/-- Strict pointwise domination on the positive interval yields a strict
integrated quadratic lower bound. -/
theorem primitive_gt_quadratic (Theta : ℝ → ℝ) (k z : ℝ) (hz : 0 < z)
    (hcont : ContinuousOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    k * z ^ 2 / 2 < primitive Theta z := by
  have hTheta : ContinuousOn Theta (Icc 0 z) := hcont.mono (fun _ hx => hx.1)
  have hcmp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun x : ℝ => k * x) (g := fun x : ℝ => Theta x - 1)
    hz (continuous_const.mul continuous_id).continuousOn
    (hTheta.sub continuousOn_const)
    (fun x hx => by have := htangent x hx.1; linarith)
    ⟨z, ⟨le_of_lt hz, le_rfl⟩, by have := htangent z hz; linarith⟩
  simpa only [integral_linear_zero, primitive] using hcmp

lemma truncatedSigma_eq (Theta : ℝ → ℝ) (eta m z : ℝ) (hz : 0 ≤ z)
    (hcont : ContinuousOn Theta (Ici 0)) :
    truncatedSigma Theta eta m z = eta * z - (m - eta) * primitive Theta z := by
  have hTheta : ContinuousOn Theta (Icc 0 z) := hcont.mono (fun _ hx => hx.1)
  have hint : IntervalIntegrable (fun x => Theta x - 1) volume 0 z :=
    (hTheta.sub continuousOn_const).intervalIntegrable_of_Icc hz
  unfold truncatedSigma residual primitive
  calc
    (∫ x in 0..z, m - (m - eta) * Theta x) =
        ∫ x in 0..z, eta - (m - eta) * (Theta x - 1) := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = eta * z - (m - eta) * ∫ x in 0..z, Theta x - 1 := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 z)
        (hint.const_mul (m - eta)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring

lemma quadratic_le_peak (eta k d z : ℝ) (hk : 0 < k) (hd : 0 < d) :
    eta * z - d * k * z ^ 2 / 2 ≤ eta ^ 2 / (2 * k * d) := by
  apply (le_div_iff₀ (by positivity : 0 < 2 * k * d)).2
  nlinarith [sq_nonneg (k * d * z - eta)]

/-- The strict sigma-type ceiling already holds for the untruncated
residual integral at every positive endpoint; no crossing is needed here. -/
theorem truncatedSigma_lt (Theta : ℝ → ℝ) (eta k m z : ℝ)
    (hk : 0 < k) (hm : eta < m) (hz : 0 < z)
    (hcont : ContinuousOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    truncatedSigma Theta eta m z < eta ^ 2 / (2 * k * (m - eta)) := by
  rw [truncatedSigma_eq Theta eta m z (le_of_lt hz) hcont]
  have hK := primitive_gt_quadratic Theta k z hz hcont htangent
  have hstep : eta * z - (m - eta) * primitive Theta z <
      eta * z - (m - eta) * k * z ^ 2 / 2 := by
    nlinarith [mul_pos (sub_pos.mpr hm) (sub_pos.mpr hK)]
  exact hstep.trans_le (quadratic_le_peak eta k (m - eta) z hk (sub_pos.mpr hm))

/-- The tangent inequality supplies a finite upper bracket, so continuity
and `Theta 0 = 1` imply a positive crossing without a separate unboundedness
assumption. -/
theorem exists_positive_crossing (Theta : ℝ → ℝ) (eta k m : ℝ)
    (heta : 0 < eta) (hk : 0 < k) (hm : eta < m)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    ∃ z : ℝ, 0 < z ∧ z < eta / (k * (m - eta)) ∧ Theta z = m / (m - eta) := by
  let R := eta / (k * (m - eta))
  have hd : 0 < m - eta := sub_pos.mpr hm
  have hR : 0 < R := by dsimp [R]; positivity
  have htarget : 1 < m / (m - eta) := by
    apply (lt_div_iff₀ hd).2
    linarith
  have hline : 1 + k * R = m / (m - eta) := by
    dsimp [R]
    field_simp [ne_of_gt hk, ne_of_gt hd]
    ring
  have htop : m / (m - eta) < Theta R := by
    rw [← hline]
    exact htangent R hR
  have hbetween : m / (m - eta) ∈ Icc (Theta 0) (Theta R) := by
    rw [hzero]
    exact ⟨le_of_lt htarget, le_of_lt htop⟩
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc (le_of_lt hR)
    (hcont.mono (fun _ hx => hx.1)) hbetween
  have hzpos : 0 < z := by
    by_contra h
    have he : z = 0 := le_antisymm (le_of_not_gt h) hz.1
    rw [he, hzero] at heq
    linarith
  have hzlt : z < R := by
    by_contra h
    have he : z = R := le_antisymm hz.2 (le_of_not_gt h)
    rw [he] at heq
    linarith
  exact ⟨z, hzpos, hzlt, heq⟩

lemma residual_nonneg_before (Theta : ℝ → ℝ) (eta m z x : ℝ)
    (hm : eta < m) (hz : 0 ≤ z) (hx : x ∈ Icc 0 z)
    (hmono : MonotoneOn Theta (Ici 0)) (hcross : Theta z = m / (m - eta)) :
    0 ≤ residual Theta eta m x := by
  have horder := hmono hx.1 hz hx.2
  have hprod : (m - eta) * Theta z = m := by
    rw [hcross]
    field_simp [ne_of_gt (sub_pos.mpr hm)]
  unfold residual
  nlinarith [mul_le_mul_of_nonneg_left horder (le_of_lt (sub_pos.mpr hm))]

lemma residual_nonpos_after (Theta : ℝ → ℝ) (eta m z x : ℝ)
    (hm : eta < m) (hz : 0 ≤ z) (hx : z ≤ x)
    (hmono : MonotoneOn Theta (Ici 0)) (hcross : Theta z = m / (m - eta)) :
    residual Theta eta m x ≤ 0 := by
  have horder := hmono hz (hz.trans hx) hx
  have hprod : (m - eta) * Theta z = m := by
    rw [hcross]
    field_simp [ne_of_gt (sub_pos.mpr hm)]
  unfold residual
  nlinarith [mul_le_mul_of_nonneg_left horder (le_of_lt (sub_pos.mpr hm))]

lemma positiveResidual_eq_zero_after (Theta : ℝ → ℝ) (eta m z x : ℝ)
    (hm : eta < m) (hz : 0 ≤ z) (hx : z ≤ x)
    (hmono : MonotoneOn Theta (Ici 0)) (hcross : Theta z = m / (m - eta)) :
    positiveResidual Theta eta m x = 0 := by
  exact max_eq_right (residual_nonpos_after Theta eta m z x hm hz hx hmono hcross)

/-- The half-line integral is genuinely integrable: it has finite support
inside `[0,z]` and is continuous there. -/
theorem positiveResidual_integrableOn (Theta : ℝ → ℝ) (eta m z : ℝ)
    (hm : eta < m) (hz : 0 ≤ z) (hcont : ContinuousOn Theta (Ici 0))
    (hmono : MonotoneOn Theta (Ici 0)) (hcross : Theta z = m / (m - eta)) :
    IntegrableOn (positiveResidual Theta eta m) (Ici 0) := by
  have hr : ContinuousOn (residual Theta eta m) (Icc 0 z) :=
    continuousOn_const.sub (continuousOn_const.mul (hcont.mono (fun _ hx => hx.1)))
  have hc : ContinuousOn (positiveResidual Theta eta m) (Icc 0 z) := by
    intro x hx
    exact Filter.Tendsto.max (hr x hx) continuousWithinAt_const
  apply hc.integrableOn_Icc.of_forall_sdiff_eq_zero measurableSet_Ici
  intro x hx
  have hzx : z ≤ x := by
    have hnot : ¬ x ≤ z := fun hxz => hx.2 ⟨hx.1, hxz⟩
    exact le_of_lt (lt_of_not_ge hnot)
  exact positiveResidual_eq_zero_after Theta eta m z x hm hz hzx hmono hcross

/-- The manuscript's half-line positive-part integral equals the ordinary
residual integral up to a crossing. -/
theorem sigma_eq_truncated (Theta : ℝ → ℝ) (eta m z : ℝ)
    (hm : eta < m) (hz : 0 ≤ z)
    (hmono : MonotoneOn Theta (Ici 0)) (hcross : Theta z = m / (m - eta)) :
    sigma Theta eta m = truncatedSigma Theta eta m z := by
  unfold sigma truncatedSigma
  calc
    (∫ x in Ici 0, positiveResidual Theta eta m x) =
        ∫ x in Icc 0 z, positiveResidual Theta eta m x := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
        (fun _ hx => hx.1)
      intro x hx
      have hzx : z ≤ x := by
        have hnot : ¬ x ≤ z := fun hxz => hx.2 ⟨hx.1, hxz⟩
        exact le_of_lt (lt_of_not_ge hnot)
      exact positiveResidual_eq_zero_after Theta eta m z x hm hz hzx hmono hcross
    _ = ∫ x in Icc 0 z, residual Theta eta m x := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact max_eq_left (residual_nonneg_before Theta eta m z x hm hz hx hmono hcross)
    _ = ∫ x in 0..z, residual Theta eta m x := by
      rw [intervalIntegral.integral_of_le hz, integral_Icc_eq_integral_Ioc]

/-- Integrability follows from the model-independent assumptions, with no
crossing supplied by the caller. -/
theorem sigma_integrable (Theta : ℝ → ℝ) (eta k m : ℝ)
    (heta : 0 < eta) (hk : 0 < k) (hm : eta < m)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    IntegrableOn (positiveResidual Theta eta m) (Ici 0) := by
  obtain ⟨z, hz, _, hcross⟩ :=
    exists_positive_crossing Theta eta k m heta hk hm hcont hzero htangent
  exact positiveResidual_integrableOn Theta eta m z hm (le_of_lt hz) hcont hmono hcross

lemma truncatedSigma_pos (Theta : ℝ → ℝ) (eta m z : ℝ)
    (heta : 0 < eta) (hm : eta < m) (hz : 0 < z)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0)) (hcross : Theta z = m / (m - eta)) :
    0 < truncatedSigma Theta eta m z := by
  unfold truncatedSigma
  apply intervalIntegral.integral_pos hz
    (continuousOn_const.sub (continuousOn_const.mul
      (hcont.mono (fun _ hx => hx.1))))
  · intro x hx
    exact residual_nonneg_before Theta eta m z x hm (le_of_lt hz)
      ⟨le_of_lt hx.1, hx.2⟩ hmono hcross
  · refine ⟨0, ⟨le_rfl, le_of_lt hz⟩, ?_⟩
    change 0 < m - (m - eta) * Theta 0
    rw [hzero]
    linarith

/-- Positivity independently rules out a vacuous zero value caused by a
nonintegrable Bochner-integral convention. -/
theorem sigma_pos (Theta : ℝ → ℝ) (eta k m : ℝ)
    (heta : 0 < eta) (hk : 0 < k) (hm : eta < m)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    0 < sigma Theta eta m := by
  obtain ⟨z, hz, _, hcross⟩ :=
    exists_positive_crossing Theta eta k m heta hk hm hcont hzero htangent
  rw [sigma_eq_truncated Theta eta m z hm (le_of_lt hz) hmono hcross]
  exact truncatedSigma_pos Theta eta m z heta hm hz hcont hzero hmono hcross

/-- The complete analytic ceiling for the actual positive-part sigma
integral; its crossing is proved to exist from the stated assumptions. -/
theorem sigma_lt (Theta : ℝ → ℝ) (eta k m : ℝ)
    (heta : 0 < eta) (hk : 0 < k) (hm : eta < m)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ x : ℝ, 0 < x → 1 + k * x < Theta x) :
    sigma Theta eta m < eta ^ 2 / (2 * k * (m - eta)) := by
  obtain ⟨z, hz, _, hcross⟩ :=
    exists_positive_crossing Theta eta k m heta hk hm hcont hzero htangent
  rw [sigma_eq_truncated Theta eta m z hm (le_of_lt hz) hmono hcross]
  exact truncatedSigma_lt Theta eta k m z hk hm hz hcont htangent

/-- Every edge whose lower endpoint is at least eta satisfies the universal
ceiling.  The weight here is defined by the actual sigma integral. -/
theorem edge_lt_ceiling (Theta : ℝ → ℝ) (eta k x y : ℝ)
    (heta : 0 < eta) (hk : 0 < k) (hx : eta ≤ x) (hxy : x < y)
    (hcont : ContinuousOn Theta (Ici 0)) (hzero : Theta 0 = 1)
    (hmono : MonotoneOn Theta (Ici 0))
    (htangent : ∀ t : ℝ, 0 < t → 1 + k * t < Theta t) :
    (y - x) * sigma Theta eta ((x + y) / 2) < eta ^ 2 / k := by
  have hm : eta < (x + y) / 2 := by linarith
  have hd : 0 < (x + y) / 2 - eta := sub_pos.mpr hm
  have hs := sigma_lt Theta eta k ((x + y) / 2) heta hk hm hcont hzero hmono htangent
  have hratio : (y - x) / (2 * ((x + y) / 2 - eta)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * ((x + y) / 2 - eta))).2
    linarith
  calc
    (y - x) * sigma Theta eta ((x + y) / 2) <
        (y - x) * (eta ^ 2 / (2 * k * ((x + y) / 2 - eta))) :=
      mul_lt_mul_of_pos_left hs (sub_pos.mpr hxy)
    _ = (eta ^ 2 / k) * ((y - x) / (2 * ((x + y) / 2 - eta))) := by
      field_simp [ne_of_gt hk, ne_of_gt hd]
    _ ≤ (eta ^ 2 / k) * 1 :=
      mul_le_mul_of_nonneg_left hratio (div_nonneg (sq_nonneg eta) (le_of_lt hk))
    _ = eta ^ 2 / k := mul_one _

end Switching.EdgeCeiling
