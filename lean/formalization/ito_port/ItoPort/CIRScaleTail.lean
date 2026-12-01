import ItoPort.CIRScaleCoordinate

/-!
# Actual CIR scale asymptotics at infinity

This derives `q(x) E(x) → 1/F` directly from the actual flux differential
identity. Comparison with `c/q` is proved separately on each sufficiently
large tail; no asymptotic or boundary condition is an input.
-/

noncomputable section
namespace ItoPort.CIRScaleTail
open Switching Set Filter
open scoped Topology
variable {F : ℝ}

private theorem flux_hasDerivAt' (hF : 1 < F) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (GreenPoisson.flux F)
      ((F / x - F) * GreenPoisson.flux F x) x := by
  convert GreenPoisson.flux_hasDerivAt hF hx using 1
  change (F / x - F) * (x * GammaMeasure.density F x / F) =
    (1 - x) * GammaMeasure.density F x
  field_simp [hx.ne', (lt_trans zero_lt_one hF).ne']

private theorem comparison_hasDerivAt (hF : 1 < F) {x : ℝ} (hx : 0 < x) (c : ℝ) :
    HasDerivAt (fun y => ContactArea.E F y - c / GreenPoisson.flux F y)
      ((1 - c * (F - F / x)) / GreenPoisson.flux F x) x := by
  convert (ContactArea.E_hasDerivAt hF hx).sub
    (((flux_hasDerivAt' hF hx).inv (GreenPoisson.flux_pos hF hx).ne').const_mul c) using 1
  · ext y
    simp only [div_eq_mul_inv]
    rfl
  · field_simp [(GreenPoisson.flux_pos hF hx).ne']
    ring

private theorem numerator_tendsto (c : ℝ) :
    Tendsto (fun x : ℝ => 1 - c * (F - F / x)) atTop (𝓝 (1 - c * F)) := by
  have hi := tendsto_inv_atTop_zero.const_mul F
  simp only [mul_zero] at hi
  simpa only [sub_zero, div_eq_mul_inv] using
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hi))

private theorem lower_comparison (hF : 1 < F) {c : ℝ} (hc : c < 1 / F) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      c + C * GreenPoisson.flux F x ≤ GreenPoisson.flux F x * ContactArea.E F x := by
  have hF0 : 0 < F := lt_trans zero_lt_one hF
  have hp : 0 < 1 - c * F := by
    have := (lt_div_iff₀ hF0).1 hc
    linarith
  have he := (numerator_tendsto (F := F) c).eventually (eventually_gt_nhds hp)
  obtain ⟨a, ha⟩ := eventually_atTop.1 he
  let M := max a 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm : MonotoneOn (fun x => ContactArea.E F x - c / GreenPoisson.flux F x)
      (Ici M) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici M)
    · intro x hx
      exact (comparison_hasDerivAt hF (hM.trans_le hx) c).continuousAt.continuousWithinAt
    · intro x hx
      exact (comparison_hasDerivAt hF (hM.trans_le (interior_subset hx)) c).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(comparison_hasDerivAt hF (hM.trans_le (interior_subset hx)) c).deriv]
      exact div_nonneg (ha x ((le_max_left a 1).trans (interior_subset hx))).le
        (GreenPoisson.flux_pos hF (hM.trans_le (interior_subset hx))).le
  refine ⟨ContactArea.E F M - c / GreenPoisson.flux F M, ?_⟩
  filter_upwards [eventually_ge_atTop M] with x hx
  have hh := hm (a := M) (b := x) (by simp only [mem_Ici, le_refl]) hx hx
  have hq := (GreenPoisson.flux_pos hF (hM.trans_le hx)).ne'
  have hh' := mul_le_mul_of_nonneg_right hh (GreenPoisson.flux_pos hF (hM.trans_le hx)).le
  dsimp only at hh'
  simp only [sub_mul, div_mul_cancel₀ _ hq] at hh'
  nlinarith

private theorem upper_comparison (hF : 1 < F) {c : ℝ} (hc : 1 / F < c) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      GreenPoisson.flux F x * ContactArea.E F x ≤ c + C * GreenPoisson.flux F x := by
  have hF0 : 0 < F := lt_trans zero_lt_one hF
  have hp : 1 - c * F < 0 := by
    have := (div_lt_iff₀ hF0).1 hc
    linarith
  have he := (numerator_tendsto (F := F) c).eventually (eventually_lt_nhds hp)
  obtain ⟨a, ha⟩ := eventually_atTop.1 he
  let M := max a 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm : AntitoneOn (fun x => ContactArea.E F x - c / GreenPoisson.flux F x)
      (Ici M) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici M)
    · intro x hx
      exact (comparison_hasDerivAt hF (hM.trans_le hx) c).continuousAt.continuousWithinAt
    · intro x hx
      exact (comparison_hasDerivAt hF (hM.trans_le (interior_subset hx)) c).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(comparison_hasDerivAt hF (hM.trans_le (interior_subset hx)) c).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (ha x ((le_max_left a 1).trans (interior_subset hx))).le
        (GreenPoisson.flux_pos hF (hM.trans_le (interior_subset hx))).le
  refine ⟨ContactArea.E F M - c / GreenPoisson.flux F M, ?_⟩
  filter_upwards [eventually_ge_atTop M] with x hx
  have hh := hm (a := M) (b := x) (by simp only [mem_Ici, le_refl]) hx hx
  have hq := (GreenPoisson.flux_pos hF (hM.trans_le hx)).ne'
  have hh' := mul_le_mul_of_nonneg_right hh (GreenPoisson.flux_pos hF (hM.trans_le hx)).le
  dsimp only at hh'
  simp only [sub_mul, div_mul_cancel₀ _ hq] at hh'
  nlinarith

/-- The actual flux-times-scale asymptotic, without an assumed limit. -/
theorem flux_mul_E_tendsto (hF : 1 < F) :
    Tendsto (fun x => GreenPoisson.flux F x * ContactArea.E F x) atTop (𝓝 (1 / F)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨c, hac, hcf⟩ := exists_between ha
    obtain ⟨C, hC⟩ := lower_comparison hF hcf
    have ht : Tendsto (fun x => c + C * GreenPoisson.flux F x) atTop (𝓝 c) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add ((HighPremiumArea.flux_tendsto_zero hF).const_mul C)
    filter_upwards [hC, ht.eventually (eventually_gt_nhds hac)] with x hx hax
    exact hax.trans_le hx
  · intro b hb
    obtain ⟨c, hfc, hcb⟩ := exists_between hb
    obtain ⟨C, hC⟩ := upper_comparison hF hfc
    have ht : Tendsto (fun x => c + C * GreenPoisson.flux F x) atTop (𝓝 c) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add ((HighPremiumArea.flux_tendsto_zero hF).const_mul C)
    filter_upwards [hC, ht.eventually (eventually_lt_nhds hcb)] with x hx hxb
    exact hx.trans_lt hxb

end ItoPort.CIRScaleTail
