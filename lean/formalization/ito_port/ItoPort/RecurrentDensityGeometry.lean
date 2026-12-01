import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar pair-zero geometry for a positive recurrent-density candidate

A strictly positive continuous density on the positive half-line, with mass
one and a genuine finite first moment, gives an increasing truncated mean.
The zero-current ODE and the zero entrance flux identify the actual flux
with mass minus first moment. These analytic facts imply the Discussion's
ratio and pair-zero ordering. No recurrence, invariant-process, finite-area,
boundary localization, or control theorem is inferred from the word density.
-/
noncomputable section
namespace ItoPort.RecurrentDensityGeometry
open Set MeasureTheory Filter
open scoped Topology

structure Density where
  f : ℝ → ℝ
  continuous : ContinuousOn f (Ioi 0)
  positive : ∀ x, 0 < x → 0 < f x
  integrable : IntegrableOn f (Ioi 0) volume
  firstMoment_integrable : IntegrableOn (fun x => x * f x) (Ioi 0) volume
  mass : (∫ x in Ioi (0 : ℝ), f x) = 1

namespace Density
variable (D : Density)

def P (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, D.f y
def firstMoment (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, y * D.f y
def mean : ℝ := ∫ y in Ioi (0 : ℝ), y * D.f y
def M (x : ℝ) : ℝ := D.firstMoment x / D.P x
def flux (x : ℝ) : ℝ := D.P x - D.firstMoment x

theorem intervalIntegrable {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable D.f volume 0 x :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
    (D.integrable.mono_set (fun _ hy => hy.1))

theorem firstMoment_intervalIntegrable {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun y => y * D.f y) volume 0 x :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
    (D.firstMoment_integrable.mono_set (fun _ hy => hy.1))

theorem P_pos {x : ℝ} (hx : 0 < x) : 0 < D.P x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (D.intervalIntegrable hx.le)
    (fun y hy => D.positive y hy.1) hx

theorem firstMoment_pos {x : ℝ} (hx : 0 < x) : 0 < D.firstMoment x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (D.firstMoment_intervalIntegrable hx.le)
    (fun y hy => mul_pos hy.1 (D.positive y hy.1)) hx

theorem firstMoment_lt {x : ℝ} (hx : 0 < x) : D.firstMoment x < x * D.P x := by
  have hi := (D.intervalIntegrable hx.le).const_mul x
  have hj := D.firstMoment_intervalIntegrable hx.le
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (hi.sub hj)
    (fun y hy => show 0 < x * D.f y - y * D.f y by
      nlinarith [mul_pos (sub_pos.mpr hy.2) (D.positive y hy.1)]) hx
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul] at hp
  exact sub_pos.mp hp

theorem M_pos {x : ℝ} (hx : 0 < x) : 0 < D.M x :=
  div_pos (D.firstMoment_pos hx) (D.P_pos hx)

theorem M_lt {x : ℝ} (hx : 0 < x) : D.M x < x :=
  (div_lt_iff₀ (D.P_pos hx)).mpr (D.firstMoment_lt hx)

theorem P_hasDerivAt {x : ℝ} (hx : 0 < x) : HasDerivAt D.P (D.f x) x :=
  intervalIntegral.integral_hasDerivAt_right (D.intervalIntegrable hx.le)
    (D.continuous.stronglyMeasurableAtFilter isOpen_Ioi _ hx)
    (D.continuous.continuousAt (isOpen_Ioi.mem_nhds hx))

theorem firstMoment_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt D.firstMoment (x * D.f x) x := by
  have hc : ContinuousOn (fun y => y * D.f y) (Ioi 0) := continuousOn_id.mul D.continuous
  exact intervalIntegral.integral_hasDerivAt_right (D.firstMoment_intervalIntegrable hx.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hx)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hx))

theorem M_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt D.M (D.f x * (x * D.P x - D.firstMoment x) / (D.P x) ^ 2) x := by
  change HasDerivAt (fun y => D.firstMoment y / D.P y) _ x
  convert (D.firstMoment_hasDerivAt hx).div (D.P_hasDerivAt hx) (D.P_pos hx).ne' using 1
  ring

theorem M_continuousOn : ContinuousOn D.M (Ioi 0) := fun _ hx =>
  (D.M_hasDerivAt hx).continuousAt.continuousWithinAt

theorem M_strictMonoOn : StrictMonoOn D.M (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) D.M_continuousOn
  intro x hx
  rw [interior_Ioi] at hx
  rw [(D.M_hasDerivAt hx).deriv]
  exact div_pos (mul_pos (D.positive x hx) (sub_pos.mpr (D.firstMoment_lt hx)))
    (sq_pos_of_pos (D.P_pos hx))

theorem M_tendsto_zero : Tendsto D.M (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with x hx using (D.M_pos hx).le
  · filter_upwards [self_mem_nhdsWithin] with x hx using (D.M_lt hx).le
  · exact tendsto_id.mono_left nhdsWithin_le_nhds

theorem P_tendsto_one : Tendsto D.P atTop (𝓝 1) := by
  change Tendsto (fun x => ∫ y in (0 : ℝ)..x, D.f y) atTop (𝓝 1)
  simpa only [id_eq, D.mass] using intervalIntegral_tendsto_integral_Ioi 0 D.integrable tendsto_id

theorem firstMoment_tendsto_mean : Tendsto D.firstMoment atTop (𝓝 D.mean) :=
  intervalIntegral_tendsto_integral_Ioi 0 D.firstMoment_integrable tendsto_id

theorem M_tendsto_mean : Tendsto D.M atTop (𝓝 D.mean) := by
  change Tendsto (D.firstMoment / D.P) atTop (𝓝 D.mean)
  simpa only [div_one] using D.firstMoment_tendsto_mean.div D.P_tendsto_one one_ne_zero

theorem flux_tendsto : Tendsto D.flux atTop (𝓝 (1 - D.mean)) :=
  D.P_tendsto_one.sub D.firstMoment_tendsto_mean

/-- The entrance boundary condition fixes the integration constant in the
zero-current stationary ODE. It is not an assumed cumulative identity. -/
theorem flux_eq_of_zero_current {q : ℝ → ℝ}
    (hq : ∀ x, 0 < x → HasDerivAt q ((1 - x) * D.f x) x)
    (hzero : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    q x = D.flux x := by
  have hi : IntervalIntegrable (fun y => (1 - y) * D.f y) volume 0 x := by
    convert (D.intervalIntegrable hx.le).sub (D.firstMoment_intervalIntegrable hx.le) using 1
    funext y
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx
    (fun y hy => hq y hy.1) hi hzero (hq x hx).continuousAt.continuousWithinAt.tendsto
  have hg : (∫ y in (0 : ℝ)..x, (1 - y) * D.f y) = D.flux x := by
    unfold flux P firstMoment
    rw [← intervalIntegral.integral_sub (D.intervalIntegrable hx.le)
      (D.firstMoment_intervalIntegrable hx.le)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    ring
  simpa only [sub_zero, hg] using he.symm

theorem P_div_flux {x : ℝ} (hx : 0 < x) : D.P x / D.flux x = 1 / (1 - D.M x) := by
  have he : 1 - D.M x = D.flux x / D.P x := by
    unfold M flux
    field_simp [(D.P_pos hx).ne']
  rw [he, one_div_div]

theorem P_div_q {q : ℝ → ℝ}
    (hq : ∀ x, 0 < x → HasDerivAt q ((1 - x) * D.f x) x)
    (hzero : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    D.P x / q x = 1 / (1 - D.M x) := by
  rw [D.flux_eq_of_zero_current hq hzero hx, D.P_div_flux hx]

/-- The pair numerator before division by the positive flux. -/
def pairNumerator (eta midpoint x : ℝ) : ℝ :=
  midpoint * D.flux x + (eta - midpoint) * D.P x

theorem pairNumerator_eq {x : ℝ} (hx : 0 < x) (eta midpoint : ℝ) :
    D.pairNumerator eta midpoint x = D.P x * (eta - midpoint * D.M x) := by
  unfold pairNumerator flux M
  field_simp [(D.P_pos hx).ne']
  ring

theorem pairNumerator_zero_iff {x midpoint : ℝ} (hx : 0 < x) (hm : 0 < midpoint) (eta : ℝ) :
    D.pairNumerator eta midpoint x = 0 ↔ D.M x = eta / midpoint := by
  rw [D.pairNumerator_eq hx, mul_eq_zero]
  simp only [(D.P_pos hx).ne', false_or]
  rw [eq_div_iff hm.ne']
  constructor <;> intro h <;> linarith

/-- Every target strictly between zero and the finite invariant candidate
mean is attained once by the actual conditional mean. -/
theorem exists_unique_mean_level {v : ℝ} (hv : 0 < v) (hvmean : v < D.mean) :
    ∃! x, 0 < x ∧ D.M x = v := by
  have hsurj := isPreconnected_Ioi.intermediate_value_Ioo
    (show 𝓝[>] (0 : ℝ) ≤ 𝓟 (Ioi 0) from inf_le_right)
    (show atTop ≤ 𝓟 (Ioi (0 : ℝ)) from le_principal_iff.mpr (eventually_gt_atTop 0))
    D.M_continuousOn D.M_tendsto_zero D.M_tendsto_mean
  obtain ⟨x, hx, he⟩ := hsurj ⟨hv, hvmean⟩
  refine ⟨x, ⟨hx, he⟩, ?_⟩
  intro y hy
  exact D.M_strictMonoOn.injOn hy.1 hx (hy.2.trans he.symm)

theorem exists_unique_pair_zero {eta midpoint : ℝ}
    (heta : 0 < eta) (hm : 0 < midpoint) (hsmall : eta < D.mean * midpoint) :
    ∃! x, 0 < x ∧ D.pairNumerator eta midpoint x = 0 := by
  obtain ⟨x, hx, hu⟩ := D.exists_unique_mean_level (div_pos heta hm)
    ((div_lt_iff₀ hm).mpr hsmall)
  refine ⟨x, ⟨hx.1, (D.pairNumerator_zero_iff hx.1 hm eta).mpr hx.2⟩, ?_⟩
  intro y hy
  exact hu y ⟨hy.1, (D.pairNumerator_zero_iff hy.1 hm eta).mp hy.2⟩

/-- Increasing the pair midpoint strictly decreases its positive zero. -/
theorem pair_zeros_ordered {eta m₁ m₂ x₁ x₂ : ℝ} (heta : 0 < eta)
    (hm₁ : 0 < m₁) (hmm : m₁ < m₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hz₁ : D.pairNumerator eta m₁ x₁ = 0) (hz₂ : D.pairNumerator eta m₂ x₂ = 0) :
    x₂ < x₁ := by
  have hM₁ := (D.pairNumerator_zero_iff hx₁ hm₁ eta).mp hz₁
  have hM₂ := (D.pairNumerator_zero_iff hx₂ (hm₁.trans hmm) eta).mp hz₂
  have hd : D.M x₂ < D.M x₁ := by
    rw [hM₁, hM₂]
    exact div_lt_div_of_pos_left heta hm₁ hmm
  by_contra h
  exact (not_le_of_gt hd) (D.M_strictMonoOn.monotoneOn hx₁ hx₂ (le_of_not_gt h))

/-- For a positive second-order flux, these are precisely the zeros of
the literal normalized pair residual, not only of a formal numerator. -/
theorem exists_unique_pair_residual_zero {q : ℝ → ℝ}
    (hq : ∀ x, 0 < x → HasDerivAt q ((1 - x) * D.f x) x)
    (hzero : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hpositive : ∀ x, 0 < x → 0 < q x) {eta midpoint : ℝ}
    (heta : 0 < eta) (hm : 0 < midpoint) (hsmall : eta < D.mean * midpoint) :
    ∃! x, 0 < x ∧ midpoint + (eta - midpoint) * D.P x / q x = 0 := by
  have he (x : ℝ) (hx : 0 < x) :
      midpoint + (eta - midpoint) * D.P x / q x = D.pairNumerator eta midpoint x / q x := by
    unfold pairNumerator
    rw [← D.flux_eq_of_zero_current hq hzero hx]
    field_simp [(hpositive x hx).ne']
  obtain ⟨x, hx, hu⟩ := D.exists_unique_pair_zero heta hm hsmall
  refine ⟨x, ⟨hx.1, ?_⟩, ?_⟩
  · rw [he x hx.1, hx.2, zero_div]
  · intro y hy
    apply hu y
    refine ⟨hy.1, ?_⟩
    rw [he y hy.1, div_eq_zero_iff] at hy
    exact hy.2.resolve_right (hpositive y hy.1).ne'

end Density
end ItoPort.RecurrentDensityGeometry
end
