import Switching.ContactArea
import Switching.HighPremiumArea
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# The actual CIR scale coordinate

The scale is the existing primitive `ContactArea.E`, normalized at state one.
All statements concern the actual gamma flux at F > 1. No endpoint behavior,
surjectivity, or inverse regularity is assumed.
-/

noncomputable section
namespace ItoPort.CIRScaleCoordinate
open Switching Set Filter MeasureTheory
open scoped Topology

variable {F : ℝ}

@[simp] theorem E_one : ContactArea.E F 1 = 0 := by simp [ContactArea.E]

/-- Positive reciprocal flux makes the actual scale strictly increasing. -/
theorem E_strictMonoOn (hF : 1 < F) : StrictMonoOn (ContactArea.E F) (Ioi 0) := by
  intro x hx y hy hxy
  have hd := CycleNumerator.duration_pos hF hx hxy
  rw [← ContactArea.E_sub_eq_duration hF hx hy] at hd
  exact sub_pos.mp hd

theorem E_continuousOn (hF : 1 < F) : ContinuousOn (ContactArea.E F) (Ioi 0) :=
  (ContactArea.E_contDiffOn hF).continuousOn

/-- Near the entrance, the gamma density tends to zero. Hence the actual
flux is bounded by the state itself, which suffices for a logarithmic scale
comparison without introducing an asymptotic surrogate. -/
theorem exists_small_flux_le_self (hF : 1 < F) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, 0 < x → x ≤ a → GreenPoisson.flux F x ≤ x := by
  have hF0 : 0 < F := lt_trans zero_lt_one hF
  have hd : ∀ᶠ x in 𝓝 (0 : ℝ), GammaMeasure.density F x < F :=
    (GammaMeasure.density_continuous hF).continuousAt.eventually
      (Iio_mem_nhds (by rw [GammaMeasure.density_zero hF]; exact hF0))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hd
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro x hx hxa
  have hdx : GammaMeasure.density F x < F := hsub (by
    change dist x 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith)
  change x * GammaMeasure.density F x / F ≤ x
  apply (div_le_iff₀ hF0).2
  exact mul_le_mul_of_nonneg_left hdx.le hx.le

/-- Actual scale divergence at the entrance. -/
theorem E_tendsto_zero (hF : 1 < F) :
    Tendsto (ContactArea.E F) (𝓝[>] (0 : ℝ)) atBot := by
  obtain ⟨a, ha, hq⟩ := exists_small_flux_le_self hF
  have hm : MonotoneOn (fun x => ContactArea.E F x - Real.log x) (Ioc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 a)
    · intro x hx
      exact ((ContactArea.E_hasDerivAt hF hx.1).continuousAt.sub
        (Real.continuousAt_log hx.1.ne')).continuousWithinAt
    · intro x hx
      have hxp := (interior_subset hx).1
      exact ((ContactArea.E_hasDerivAt hF hxp).sub (Real.hasDerivAt_log hxp.ne')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxs := interior_subset hx
      change 0 ≤ deriv (ContactArea.E F - Real.log) x
      rw [((ContactArea.E_hasDerivAt hF hxs.1).sub (Real.hasDerivAt_log hxs.1.ne')).deriv]
      exact sub_nonneg.mpr ((inv_le_inv₀ hxs.1 (GreenPoisson.flux_pos hF hxs.1)).2 (hq x hxs.1 hxs.2))
  have hbound : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ContactArea.E F x ≤ ContactArea.E F a - Real.log a + Real.log x := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with x hx hxa
    have hh := hm ⟨hx, hxa.le⟩ ⟨ha, le_rfl⟩ hxa.le
    linarith
  exact tendsto_atBot_mono' (𝓝[>] (0 : ℝ)) hbound
    (tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero)

/-- Actual scale divergence at infinity. -/
theorem E_tendsto_atTop (hF : 1 < F) : Tendsto (ContactArea.E F) atTop atTop := by
  have hq : ∀ᶠ x : ℝ in atTop, GreenPoisson.flux F x ≤ 1 :=
    ((HighPremiumArea.flux_tendsto_zero hF).eventually (eventually_lt_nhds zero_lt_one)).mono
      (fun _ hx => hx.le)
  obtain ⟨a, ha⟩ := eventually_atTop.1 hq
  let M := max a 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm : MonotoneOn (fun x => ContactArea.E F x - x) (Ici M) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici M)
    · intro x hx
      exact ((ContactArea.E_hasDerivAt hF (hM.trans_le hx)).continuousAt.sub continuousAt_id).continuousWithinAt
    · intro x hx
      exact ((ContactArea.E_hasDerivAt hF (hM.trans_le (interior_subset hx))).sub
        (hasDerivAt_id x)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxp : 0 < x := hM.trans_le (interior_subset hx)
      change 0 ≤ deriv (ContactArea.E F - id) x
      rw [((ContactArea.E_hasDerivAt hF hxp).sub (hasDerivAt_id x)).deriv]
      exact sub_nonneg.mpr ((one_le_inv₀ (GreenPoisson.flux_pos hF hxp)).2
        (ha x ((le_max_left a 1).trans (interior_subset hx))))
  have hb : ∀ᶠ x : ℝ in atTop, ContactArea.E F M - M + x ≤ ContactArea.E F x := by
    filter_upwards [eventually_ge_atTop M] with x hx
    have hh := hm (a := M) (b := x) (by simp only [mem_Ici, le_refl]) hx hx
    linarith
  exact tendsto_atTop_mono' atTop hb (tendsto_atTop_add_const_left _ _ tendsto_id)

/-- Every real scale level is reached at a unique positive state. -/
theorem E_surjective (hF : 1 < F) (y : ℝ) : ∃ x : ℝ, 0 < x ∧ ContactArea.E F x = y := by
  have hs := (convex_Ioi (0 : ℝ)).isPreconnected.intermediate_value_Iii
    (f := ContactArea.E F) (l₁ := 𝓝[>] (0 : ℝ)) (l₂ := atTop) inf_le_right
    (le_principal_iff.mpr (eventually_gt_atTop (0 : ℝ)))
    (E_continuousOn hF) (E_tendsto_zero hF) (E_tendsto_atTop hF)
  exact hs (mem_univ y)

/-- The actual positive-state to real-scale order isomorphism. -/
def scaleOrderIso (hF : 1 < F) : Ioi (0 : ℝ) ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x : Ioi (0 : ℝ) => ContactArea.E F x)
    (fun _ _ hxy => E_strictMonoOn hF (Subtype.prop _) (Subtype.prop _) hxy)
    (fun y => by obtain ⟨x, hx, hxy⟩ := E_surjective hF y; exact ⟨⟨x, hx⟩, hxy⟩)

@[simp] theorem scaleOrderIso_apply (hF : 1 < F) (x : Ioi (0 : ℝ)) :
    scaleOrderIso hF x = ContactArea.E F x := rfl

/-- The same order isomorphism with its proved continuity in both directions. -/
def scaleHomeomorph (hF : 1 < F) : Ioi (0 : ℝ) ≃ₜ ℝ := (scaleOrderIso hF).toHomeomorph

@[simp] theorem scaleHomeomorph_apply (hF : 1 < F) (x : Ioi (0 : ℝ)) :
    scaleHomeomorph hF x = ContactArea.E F x := rfl

/-- The positive state represented by a real scale coordinate. -/
def inverse (hF : 1 < F) (y : ℝ) : ℝ := ((scaleOrderIso hF).symm y : ℝ)

theorem inverse_pos (hF : 1 < F) (y : ℝ) : 0 < inverse hF y := (scaleOrderIso hF).symm y |>.prop

@[simp] theorem E_inverse (hF : 1 < F) (y : ℝ) : ContactArea.E F (inverse hF y) = y :=
  (scaleOrderIso hF).apply_symm_apply y

@[simp] theorem inverse_E (hF : 1 < F) {x : ℝ} (hx : 0 < x) :
    inverse hF (ContactArea.E F x) = x := by
  exact congrArg Subtype.val ((scaleOrderIso hF).symm_apply_apply ⟨x, hx⟩)

theorem inverse_strictMono (hF : 1 < F) : StrictMono (inverse hF) :=
  fun _ _ hxy => (scaleOrderIso hF).symm.strictMono hxy

theorem inverse_continuous (hF : 1 < F) : Continuous (inverse hF) :=
  continuous_subtype_val.comp (scaleHomeomorph hF).symm.continuous

/-- The inverse derivative is the actual CIR flux at the represented state. -/
theorem inverse_hasDerivAt (hF : 1 < F) (y : ℝ) :
    HasDerivAt (inverse hF) (GreenPoisson.flux F (inverse hF y)) y := by
  have hh := HasDerivAt.of_local_left_inverse (inverse_continuous hF).continuousAt
    (ContactArea.E_hasDerivAt hF (inverse_pos hF y))
    (inv_ne_zero (GreenPoisson.flux_pos hF (inverse_pos hF y)).ne')
    (Eventually.of_forall (E_inverse hF))
  simpa only [inv_inv] using hh

/-- Large scale levels correspond to large actual states. -/
theorem inverse_tendsto_atTop (hF : 1 < F) : Tendsto (inverse hF) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  let b := max a 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [eventually_ge_atTop (ContactArea.E F b)] with y hy
  have hh := (inverse_strictMono hF).monotone hy
  rw [inverse_E hF hb] at hh
  exact (le_max_left a 1).trans hh

/-- Scale tending to minus infinity corresponds to approach to the entrance. -/
theorem inverse_tendsto_atBot (hF : 1 < F) :
    Tendsto (inverse hF) atBot (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨tendsto_order.2 ⟨?_, ?_⟩, Eventually.of_forall (inverse_pos hF)⟩
  · intro a ha
    exact Eventually.of_forall (fun y => ha.trans (inverse_pos hF y))
  · intro b hb
    filter_upwards [eventually_lt_atBot (ContactArea.E F b)] with y hy
    have hh := inverse_strictMono hF hy
    simpa only [inverse_E hF hb] using hh

end ItoPort.CIRScaleCoordinate
