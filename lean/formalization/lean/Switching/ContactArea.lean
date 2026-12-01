import Switching.CompatibleAreas
import Switching.PairRootChart

/-!
# Actual contact-area primitives and endpoint cancellation

Both primitives use the fixed positive base point one. All interval formulas
are oriented, including the second integral in the actual coupling Q. The
moving-endpoint calculation differentiates these actual primitives; the
root equations eliminate all endpoint derivatives.
-/

noncomputable section
namespace Switching.ContactArea
open Set Filter MeasureTheory
open scoped Topology ContDiff

def E (F x : ℝ) : ℝ := ∫ y in (1 : ℝ)..x, (GreenPoisson.flux F y)⁻¹

def A (F x : ℝ) : ℝ := ∫ y in (1 : ℝ)..x, GreenPoisson.upwardDensity F y

private theorem primitive_hasDerivAt {f : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hx : 0 < x) :
    HasDerivAt (fun z => ∫ y in (1 : ℝ)..z, f y) (f x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (hc.mono (fun y hy => (lt_min zero_lt_one hx).trans_le hy.1)).intervalIntegrable
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc _ hx
  · exact hc.continuousAt (isOpen_Ioi.mem_nhds hx)

theorem E_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    HasDerivAt (E F) (GreenPoisson.flux F x)⁻¹ x :=
  primitive_hasDerivAt (PairPremiumDerivative.reciprocalFlux_continuousOn hF) hx

theorem A_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    HasDerivAt (A F) (GreenPoisson.cumulative F x / GreenPoisson.flux F x) x :=
  primitive_hasDerivAt (GreenPoisson.upwardDensity_continuousOn hF) hx

private theorem primitive_contDiffOn {f : ℝ → ℝ}
    (hc : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (fun z => ∫ y in (1 : ℝ)..z, f y) (Ioi 0) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
  refine ⟨fun x hx => (primitive_hasDerivAt hc.continuousOn hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact hc.congr fun x hx => (primitive_hasDerivAt hc.continuousOn hx).deriv

theorem E_contDiffOn {F : ℝ} (hF : 1 < F) : ContDiffOn ℝ ∞ (E F) (Ioi 0) :=
  primitive_contDiffOn fun _ hx => (PairCurveSmooth.reciprocalFlux_contDiffAt hF hx).contDiffWithinAt

theorem cumulative_contDiffAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (GreenPoisson.cumulative F) x := by
  have h := PairRootChart.leverageCurve_contDiffAt hF hx 0 1
  have heq : PairPremiumDerivative.leverageCurve F 0 1 = GreenPoisson.cumulative F := by
    funext y
    simp [PairPremiumDerivative.leverageCurve]
  rwa [heq] at h

theorem A_contDiffOn {F : ℝ} (hF : 1 < F) : ContDiffOn ℝ ∞ (A F) (Ioi 0) := by
  apply primitive_contDiffOn
  intro x hx
  exact ((cumulative_contDiffAt hF hx).div (PairCurveSmooth.flux_contDiffAt F hx)
    (GreenPoisson.flux_pos hF hx).ne').contDiffWithinAt

theorem E_contDiffAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) : ContDiffAt ℝ ∞ (E F) x :=
  (E_contDiffOn hF).contDiffAt (isOpen_Ioi.mem_nhds hx)

theorem A_contDiffAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) : ContDiffAt ℝ ∞ (A F) x :=
  (A_contDiffOn hF).contDiffAt (isOpen_Ioi.mem_nhds hx)

private theorem primitive_sub_eq_integral {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Ioi 0)) (ha : 0 < a) (hb : 0 < b) :
    (∫ y in (1 : ℝ)..b, f y) - (∫ y in (1 : ℝ)..a, f y) = ∫ y in a..b, f y := by
  have hi {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : IntervalIntegrable f volume u v :=
    (hc.mono (fun y hy => (lt_min hu hv).trans_le hy.1)).intervalIntegrable
  have h := intervalIntegral.integral_add_adjacent_intervals (hi zero_lt_one ha) (hi ha hb)
  linarith

theorem E_sub_eq_duration {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 < b) :
    E F b - E F a = CycleNumerator.duration F a b :=
  primitive_sub_eq_integral (PairPremiumDerivative.reciprocalFlux_continuousOn hF) ha hb

theorem A_sub_eq_upward {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 < b) :
    A F b - A F a = GreenPoisson.upward F b a :=
  primitive_sub_eq_integral (GreenPoisson.upwardDensity_continuousOn hF) ha hb

def curvePrimitive (F eta i j g x : ℝ) : ℝ :=
  (PairCost.meanReward eta i - g) * E F x +
    (j - i) * (eta - (i + j) / 2) * A F x + (j - i) * ((i + j) / 2) * x

theorem curvePrimitive_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta i j g : ℝ) :
    HasDerivAt (curvePrimitive F eta i j g)
      ((PairArea.curve F eta i j x - g) / GreenPoisson.flux F x) x := by
  have hd := (((E_hasDerivAt hF hx).const_mul (PairCost.meanReward eta i - g)).add
    ((A_hasDerivAt hF hx).const_mul ((j - i) * (eta - (i + j) / 2)))).add
      ((hasDerivAt_id x).const_mul ((j - i) * ((i + j) / 2)))
  convert! hd using 1
  change (PairCost.meanReward eta i + (j - i) *
      ((eta - (i + j) / 2) * GreenPoisson.cumulative F x +
        ((i + j) / 2) * GreenPoisson.flux F x) - g) / GreenPoisson.flux F x = _
  field_simp [(GreenPoisson.flux_pos hF hx).ne']
  ring

theorem bandArea_eq_primitive {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 < b)
    (eta i j g : ℝ) :
    PairArea.bandArea F eta i j a b g =
      curvePrimitive F eta i j g b - curvePrimitive F eta i j g a := by
  have hp {x : ℝ} (hx : x ∈ uIcc a b) : 0 < x := (lt_min ha hb).trans_le hx.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => curvePrimitive_hasDerivAt hF (hp hx) eta i j g)
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hc : ContinuousAt (fun y => (PairArea.curve F eta i j y - g) / GreenPoisson.flux F y) x :=
    ((PairArea.curve_continuous hF eta i j).continuousAt.sub_const g).div
      (GreenPoisson.flux_hasDerivAt hF (hp hx)).continuousAt
      (GreenPoisson.flux_pos hF (hp hx)).ne'
  exact hc.continuousWithinAt

/-- Primitive formula for Q with its second integral retaining the orientation a to gamma. -/
theorem coupling_eq_primitive {F gamma a beta : ℝ} (hF : 1 < F)
    (hgamma : 0 < gamma) (ha : 0 < a) (hbeta : 0 < beta) (eta g k : ℝ) :
    CompatibleAreas.coupling F eta g k gamma a beta =
      (eta - 1 / 2 - g + k) * (E F beta - E F a) +
      (eta - 3 / 2) * (A F beta - A F a) + (3 / 2 : ℝ) * (beta - a) -
      k * (E F gamma - E F a) +
      (eta - 5 / 2) * (A F gamma - A F a) + (5 / 2 : ℝ) * (gamma - a) := by
  have h12 := bandArea_eq_primitive hF ha hbeta eta 1 2 (g - k)
  have h23 := bandArea_eq_primitive hF ha hgamma eta 2 3 (PairCost.meanReward eta 2 + k)
  have heq : CompatibleAreas.coupling F eta g k gamma a beta =
      PairArea.bandArea F eta 1 2 a beta (g - k) +
      PairArea.bandArea F eta 2 3 a gamma (PairCost.meanReward eta 2 + k) := by
    unfold CompatibleAreas.coupling PairArea.bandArea CompatibleAreas.middleIncrement
    congr 1 <;> apply intervalIntegral.integral_congr <;> intro x hx <;> ring
  rw [heq, h12, h23]
  unfold curvePrimitive PairCost.meanReward
  ring

/-- Differentiation along arbitrary differentiable parameter and root paths.
Only the three root equations at the evaluation point are used to cancel
the endpoint derivatives; their numerical derivatives are never assumed. -/
theorem coupling_hasDerivAt_of_roots {F t de dg dk dgamma da dbeta : ℝ}
    {e g k gamma a beta : ℝ → ℝ} (hF : 1 < F)
    (hgamma : 0 < gamma t) (ha : 0 < a t) (hbeta : 0 < beta t)
    (he : HasDerivAt e de t) (hg : HasDerivAt g dg t) (hk : HasDerivAt k dk t)
    (hdgamma : HasDerivAt gamma dgamma t) (hda : HasDerivAt a da t)
    (hdbeta : HasDerivAt beta dbeta t)
    (haroot : PairArea.curve F (e t) 1 3 (a t) = g t)
    (hbroot : PairArea.curve F (e t) 1 2 (beta t) = g t - k t)
    (hgroot : CompatibleAreas.middleIncrement F (e t) (gamma t) = k t) :
    HasDerivAt (fun v => CompatibleAreas.coupling F (e v) (g v) (k v) (gamma v) (a v) (beta v))
      (-(E F (beta t) - E F (a t)) * dg + (E F (beta t) - E F (gamma t)) * dk +
        (E F (beta t) - E F (a t) + A F (beta t) + A F (gamma t) - 2 * A F (a t)) * de) t := by
  have hEb := (E_hasDerivAt hF hbeta).comp t hdbeta
  have hEa := (E_hasDerivAt hF ha).comp t hda
  have hEg := (E_hasDerivAt hF hgamma).comp t hdgamma
  have hAb := (A_hasDerivAt hF hbeta).comp t hdbeta
  have hAa := (A_hasDerivAt hF ha).comp t hda
  have hAg := (A_hasDerivAt hF hgamma).comp t hdgamma
  have hbc : (e t - 1 / 2 - g t + k t) * (GreenPoisson.flux F (beta t))⁻¹ +
      (e t - 3 / 2) * (GreenPoisson.cumulative F (beta t) / GreenPoisson.flux F (beta t)) + 3 / 2 = 0 := by
    change PairCost.meanReward (e t) 1 + (2 - 1) *
      ((e t - (1 + 2) / 2) * GreenPoisson.cumulative F (beta t) +
        ((1 + 2) / 2) * GreenPoisson.flux F (beta t)) = g t - k t at hbroot
    norm_num [PairCost.meanReward] at hbroot
    field_simp [(GreenPoisson.flux_pos hF hbeta).ne']
    nlinarith
  have hgc : -k t * (GreenPoisson.flux F (gamma t))⁻¹ +
      (e t - 5 / 2) * (GreenPoisson.cumulative F (gamma t) / GreenPoisson.flux F (gamma t)) + 5 / 2 = 0 := by
    rw [CompatibleAreas.middleIncrement_eq] at hgroot
    field_simp [(GreenPoisson.flux_pos hF hgamma).ne']
    nlinarith
  have hac : (e t - 1 / 2 - g t) * (GreenPoisson.flux F (a t))⁻¹ +
      (2 * e t - 4) * (GreenPoisson.cumulative F (a t) / GreenPoisson.flux F (a t)) + 4 = 0 := by
    change PairCost.meanReward (e t) 1 + (3 - 1) *
      ((e t - (1 + 3) / 2) * GreenPoisson.cumulative F (a t) +
        ((1 + 3) / 2) * GreenPoisson.flux F (a t)) = g t at haroot
    norm_num [PairCost.meanReward] at haroot
    field_simp [(GreenPoisson.flux_pos hF ha).ne']
    nlinarith
  have hd := (((((((he.sub_const (1 / 2)).sub hg).add hk).mul (hEb.sub hEa)).add
    ((he.sub_const (3 / 2)).mul (hAb.sub hAa))).add
      ((hdbeta.sub hda).const_mul (3 / 2))).sub (hk.mul (hEg.sub hEa))).add
        ((he.sub_const (5 / 2)).mul (hAg.sub hAa)) |>.add ((hdgamma.sub hda).const_mul (5 / 2))
  have hd' : HasDerivAt (fun v =>
      (e v - 1 / 2 - g v + k v) * (E F (beta v) - E F (a v)) +
      (e v - 3 / 2) * (A F (beta v) - A F (a v)) + (3 / 2 : ℝ) * (beta v - a v) -
      k v * (E F (gamma v) - E F (a v)) +
      (e v - 5 / 2) * (A F (gamma v) - A F (a v)) + (5 / 2 : ℝ) * (gamma v - a v))
      (-(E F (beta t) - E F (a t)) * dg + (E F (beta t) - E F (gamma t)) * dk +
        (E F (beta t) - E F (a t) + A F (beta t) + A F (gamma t) - 2 * A F (a t)) * de) t := by
    convert! hd using 1
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    linear_combination -dbeta * hbc - dgamma * hgc + da * hac
  apply hd'.congr_of_eventuallyEq
  filter_upwards [hdgamma.continuousAt.eventually (eventually_gt_nhds hgamma),
    hda.continuousAt.eventually (eventually_gt_nhds ha),
    hdbeta.continuousAt.eventually (eventually_gt_nhds hbeta)] with v hvγ hva hvβ
  exact coupling_eq_primitive hF hvγ hva hvβ (e v) (g v) (k v)

/-- The gain partial of the actual moving-root Q equals minus the positive-band duration. -/
theorem coupling_gain_hasDerivAt {F eta g k : ℝ} {gamma a beta : ℝ → ℝ}
    (hF : 1 < F) (hgamma : 0 < gamma g) (ha : 0 < a g) (hbeta : 0 < beta g)
    (hdgamma : DifferentiableAt ℝ gamma g) (hda : DifferentiableAt ℝ a g)
    (hdbeta : DifferentiableAt ℝ beta g)
    (haroot : PairArea.curve F eta 1 3 (a g) = g)
    (hbroot : PairArea.curve F eta 1 2 (beta g) = g - k)
    (hgroot : CompatibleAreas.middleIncrement F eta (gamma g) = k) :
    HasDerivAt (fun v => CompatibleAreas.coupling F eta v k (gamma v) (a v) (beta v))
      (-CycleNumerator.duration F (a g) (beta g)) g := by
  have h := coupling_hasDerivAt_of_roots hF hgamma ha hbeta
    (hasDerivAt_const g eta) (hasDerivAt_id g) (hasDerivAt_const g k)
    hdgamma.hasDerivAt hda.hasDerivAt hdbeta.hasDerivAt haroot hbroot hgroot
  simpa only [id_eq, zero_mul, mul_zero, mul_one, add_zero, E_sub_eq_duration hF ha hbeta] using h

/-- The auxiliary partial is positive whenever gamma precedes beta. -/
theorem coupling_aux_hasDerivAt {F eta g k : ℝ} {gamma a beta : ℝ → ℝ}
    (hF : 1 < F) (hgamma : 0 < gamma k) (ha : 0 < a k) (hbeta : 0 < beta k)
    (hdgamma : DifferentiableAt ℝ gamma k) (hda : DifferentiableAt ℝ a k)
    (hdbeta : DifferentiableAt ℝ beta k)
    (haroot : PairArea.curve F eta 1 3 (a k) = g)
    (hbroot : PairArea.curve F eta 1 2 (beta k) = g - k)
    (hgroot : CompatibleAreas.middleIncrement F eta (gamma k) = k) :
    HasDerivAt (fun v => CompatibleAreas.coupling F eta g v (gamma v) (a v) (beta v))
      (CycleNumerator.duration F (gamma k) (beta k)) k := by
  have h := coupling_hasDerivAt_of_roots hF hgamma ha hbeta
    (hasDerivAt_const k eta) (hasDerivAt_const k g) (hasDerivAt_id k)
    hdgamma.hasDerivAt hda.hasDerivAt hdbeta.hasDerivAt haroot hbroot hgroot
  simpa only [id_eq, zero_mul, mul_zero, mul_one, add_zero, zero_add,
    E_sub_eq_duration hF hgamma hbeta] using h

theorem coupling_premium_hasDerivAt {F eta g k : ℝ} {gamma a beta : ℝ → ℝ}
    (hF : 1 < F) (hgamma : 0 < gamma eta) (ha : 0 < a eta) (hbeta : 0 < beta eta)
    (hdgamma : DifferentiableAt ℝ gamma eta) (hda : DifferentiableAt ℝ a eta)
    (hdbeta : DifferentiableAt ℝ beta eta)
    (haroot : PairArea.curve F eta 1 3 (a eta) = g)
    (hbroot : PairArea.curve F eta 1 2 (beta eta) = g - k)
    (hgroot : CompatibleAreas.middleIncrement F eta (gamma eta) = k) :
    HasDerivAt (fun v => CompatibleAreas.coupling F v g k (gamma v) (a v) (beta v))
      (CycleNumerator.duration F (a eta) (beta eta) +
        A F (beta eta) + A F (gamma eta) - 2 * A F (a eta)) eta := by
  have h := coupling_hasDerivAt_of_roots hF hgamma ha hbeta
    (hasDerivAt_id eta) (hasDerivAt_const eta g) (hasDerivAt_const eta k)
    hdgamma.hasDerivAt hda.hasDerivAt hdbeta.hasDerivAt haroot hbroot hgroot
  simpa only [id_eq, zero_mul, mul_zero, mul_one, zero_add, E_sub_eq_duration hF ha hbeta] using h

theorem coupling_gain_deriv_neg {F eta g k : ℝ} {gamma a beta : ℝ → ℝ}
    (hF : 1 < F) (hgamma : 0 < gamma g) (ha : 0 < a g) (habeta : a g < beta g)
    (hdgamma : DifferentiableAt ℝ gamma g) (hda : DifferentiableAt ℝ a g)
    (hdbeta : DifferentiableAt ℝ beta g)
    (haroot : PairArea.curve F eta 1 3 (a g) = g)
    (hbroot : PairArea.curve F eta 1 2 (beta g) = g - k)
    (hgroot : CompatibleAreas.middleIncrement F eta (gamma g) = k) :
    deriv (fun v => CompatibleAreas.coupling F eta v k (gamma v) (a v) (beta v)) g < 0 := by
  rw [(coupling_gain_hasDerivAt hF hgamma ha (ha.trans habeta)
    hdgamma hda hdbeta haroot hbroot hgroot).deriv]
  exact neg_neg_of_pos (CycleNumerator.duration_pos hF ha habeta)

theorem coupling_aux_deriv_pos {F eta g k : ℝ} {gamma a beta : ℝ → ℝ}
    (hF : 1 < F) (hgamma : 0 < gamma k) (ha : 0 < a k) (hgbeta : gamma k < beta k)
    (hdgamma : DifferentiableAt ℝ gamma k) (hda : DifferentiableAt ℝ a k)
    (hdbeta : DifferentiableAt ℝ beta k)
    (haroot : PairArea.curve F eta 1 3 (a k) = g)
    (hbroot : PairArea.curve F eta 1 2 (beta k) = g - k)
    (hgroot : CompatibleAreas.middleIncrement F eta (gamma k) = k) :
    0 < deriv (fun v => CompatibleAreas.coupling F eta g v (gamma v) (a v) (beta v)) k := by
  rw [(coupling_aux_hasDerivAt hF hgamma ha (hgamma.trans hgbeta)
    hdgamma hda hdbeta haroot hbroot hgroot).deriv]
  exact CycleNumerator.duration_pos hF hgamma hgbeta

end Switching.ContactArea
end
