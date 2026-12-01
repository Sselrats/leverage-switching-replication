import Switching.PairArea
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Differentiating the actual moving pair area

A lower area level localizes all nearby superlevel sets in a fixed positive
compact interval. The positive part is uniformly Lipschitz in the level;
at the fixed level its two kinks form a null set. Differentiation under the
integral therefore applies without assuming differentiability at all nearby
levels for each state.

The inverse of the area equation is restricted to the active interval and
proved continuous before implicit differentiation gives `-2/J`. Its public
specification requires strictly positive cost below the actual pair-cost
integral. These remain analytic band results, without stochastic value
identification.
-/

noncomputable section
namespace Switching.PairAreaDerivative
open MeasureTheory Set Filter PairArea
open scoped Topology

theorem level_eq_iff_roots {F eta i j g u w x : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < peak eta i j) (hpw : peak eta i j < w)
    (hueq : curve F eta i j u = g) (hweq : curve F eta i j w = g) (hx : 0 < x) :
    curve F eta i j x = g ↔ x = u ∨ x = w := by
  constructor
  · intro heq
    rcases le_total x (peak eta i j) with hxp | hpx
    · exact Or.inl ((curve_strictMonoOn hF heta hij hm).injOn
        ⟨hx.le, hxp⟩ ⟨hu.le, hup.le⟩ (heq.trans hueq.symm))
    · exact Or.inr ((curve_strictAntiOn hF heta hij hm).injOn hpx hpw.le
        (heq.trans hweq.symm))
  · rintro (rfl | rfl) <;> assumption

theorem areaDensity_lipschitz {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j : ℝ) :
    LipschitzWith (Real.nnabs ((GreenPoisson.flux F x)⁻¹))
      (fun g => areaDensity F eta i j g x) := by
  have hlin : LipschitzWith 1 (fun g : ℝ => curve F eta i j x - g) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show curve F eta i j x - a - (curve F eta i j x - b) = -(a - b) by ring, abs_neg]
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have hm := (hlin.max_const 0).dist_le_mul a b
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hm
  have hd := div_le_div_of_nonneg_right hm (GreenPoisson.flux_pos hF hx).le
  change |max (curve F eta i j x - a) 0 / GreenPoisson.flux F x -
    max (curve F eta i j x - b) 0 / GreenPoisson.flux F x| ≤
    |(GreenPoisson.flux F x)⁻¹| * |a - b|
  rw [← sub_div, abs_div, abs_inv]
  simpa only [abs_of_pos (GreenPoisson.flux_pos hF hx), div_eq_mul_inv, mul_comm] using hd

theorem areaDensity_hasDerivAt {F eta i j g x : ℝ}
    (hne : curve F eta i j x ≠ g) :
    HasDerivAt (fun a => areaDensity F eta i j a x)
      (if g < curve F eta i j x then -(GreenPoisson.flux F x)⁻¹ else 0) g := by
  by_cases hlt : g < curve F eta i j x
  · rw [ite_eq_left hlt]
    have hd := ((hasDerivAt_id g).const_sub (curve F eta i j x)).div_const (GreenPoisson.flux F x)
    have heq : (fun a => areaDensity F eta i j a x) =ᶠ[𝓝 g]
        (fun a => (curve F eta i j x - a) / GreenPoisson.flux F x) := by
      filter_upwards [eventually_lt_nhds hlt] with a ha
      exact congrArg (fun z => z / GreenPoisson.flux F x) (max_eq_left (sub_nonneg.mpr ha.le))
    simpa only [neg_div, one_div] using hd.congr_of_eventuallyEq heq
  · rw [ite_eq_right hlt]
    have hgt : curve F eta i j x < g := lt_of_le_of_ne (le_of_not_gt hlt) hne
    apply (hasDerivAt_const g (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hgt] with a ha
    simp only [areaDensity, max_eq_right (sub_nonpos.mpr ha.le), zero_div]

theorem area_eq_integral_larger_band {F eta i j g lower a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (ha : 0 < a) (hap : a < peak eta i j) (hpb : peak eta i j < b)
    (haeq : curve F eta i j a = lower) (hbeq : curve F eta i j b = lower)
    (hlg : lower ≤ g) :
    area F eta i j g = ∫ x in Ioo a b, areaDensity F eta i j g x := by
  have hs := superlevel_eq_of_roots hF heta hij hm ha hap hpb haeq hbeq
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun _ hx => ha.trans hx.1)
  intro x hx
  have hle : curve F eta i j x ≤ lower := by
    by_contra h
    exact hx.2 (hs ▸ (show 0 < x ∧ lower < curve F eta i j x from ⟨hx.1, lt_of_not_ge h⟩))
  simp only [areaDensity, max_eq_right (sub_nonpos.mpr (hle.trans hlg)), zero_div]

theorem localized_integral_hasDerivAt {F eta i j g u w a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (ha : 0 < a) (hu : 0 < u) (hup : u < peak eta i j) (hpw : peak eta i j < w)
    (hueq : curve F eta i j u = g) (hweq : curve F eta i j w = g)
    (hau : a ≤ u) (hwb : w ≤ b) :
    HasDerivAt (fun z => ∫ x in Ioo a b, areaDensity F eta i j z x)
      (-CycleNumerator.duration F u w) g := by
  let d := (Ioo u w).indicator (fun x => -(GreenPoisson.flux F x)⁻¹)
  have hab : a ≤ b := hau.trans ((hup.trans hpw).le.trans hwb)
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans hx.1
  have hdc : Continuous (GreenPoisson.flux F) :=
    (continuous_id.mul (CIRRatio.density_continuous hF _)).div_const F
  have hdm : AEStronglyMeasurable d (volume.restrict (Ioo a b)) :=
    (hdc.measurable.inv.neg.indicator measurableSet_Ioo).aestronglyMeasurable
  have hqi : IntegrableOn (fun x => (GreenPoisson.flux F x)⁻¹) (Ioo a b) :=
    (CycleNumerator.reciprocal_flux_continuousOn hF ha).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hgi : IntegrableOn (areaDensity F eta i j g) (Ioo a b) :=
    ((areaDensity_continuousOn hF eta i j g).mono
      (show Icc a b ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hs := superlevel_eq_of_roots hF heta hij hm hu hup hpw hueq hweq
  have hdiff : ∀ᵐ x ∂volume.restrict (Ioo a b),
      HasDerivAt (fun z => areaDensity F eta i j z x) (d x) g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (volume.restrict (Ioo a b)).ae_ne u, (volume.restrict (Ioo a b)).ae_ne w] with x hx hxu hxw
    have hx0 := hsub hx
    have hne : curve F eta i j x ≠ g := by
      intro heq
      rcases (level_eq_iff_roots hF heta hij hm hu hup hpw hueq hweq hx0).1 heq with he | he
      · exact hxu he
      · exact hxw he
    have hd := areaDensity_hasDerivAt hne
    have he : x ∈ Ioo u w ↔ g < curve F eta i j x := by
      rw [← hs]
      exact and_iff_right hx0
    simpa only [d, Set.indicator_apply, he] using hd
  have hd := (hasDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ)
    (bound := fun x => (GreenPoisson.flux F x)⁻¹) (F' := d) (by simp : Set.univ ∈ 𝓝 g)
    (Eventually.of_forall fun z =>
      ((areaDensity_continuousOn hF eta i j z).mono hsub).aestronglyMeasurable measurableSet_Ioo)
    hgi hdm
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (areaDensity_lipschitz hF (hsub hx) eta i j).lipschitzOnWith)
    hqi hdiff).2
  have hdi : (∫ x in Ioo a b, d x) = -CycleNumerator.duration F u w := by
    rw [show d = (Ioo u w).indicator (fun x => -(GreenPoisson.flux F x)⁻¹) from rfl,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (show Ioo u w ⊆ Ioo a b from fun _ hx =>
        ⟨hau.trans_lt hx.1, hx.2.trans_le hwb⟩), integral_neg]
    unfold CycleNumerator.duration
    rw [intervalIntegral.integral_of_le (hup.trans hpw).le, integral_Ioc_eq_integral_Ioo]
    rfl
  rwa [hdi] at hd

/-- The derivative of the moving superlevel area, with actual roots. -/
theorem area_hasDerivAt_of_roots {F eta i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hu : 0 < u) (hup : u < peak eta i j) (hpw : peak eta i j < w)
    (hueq : curve F eta i j u = g) (hweq : curve F eta i j w = g) :
    HasDerivAt (area F eta i j) (-CycleNumerator.duration F u w) g := by
  have hm0 := heta.trans hm
  have hmono := curve_strictMonoOn hF heta hij hm0
  have hg : PairCost.meanReward eta i < g := by
    rw [← curve_zero F eta i j, ← hueq]
    exact hmono ⟨le_rfl, (peak_pos heta hm0).le⟩ ⟨hu.le, hup.le⟩ hu
  have hgp : g < curve F eta i j (peak eta i j) := by
    rw [← hueq]
    exact hmono ⟨hu.le, hup.le⟩ ⟨(peak_pos heta hm0).le, le_rfl⟩ hup
  let lower := (PairCost.meanReward eta i + g) / 2
  have hBl : PairCost.meanReward eta i < lower := by dsimp [lower]; linarith
  have hlg : lower < g := by dsimp [lower]; linarith
  obtain ⟨a, b, ha, hap, hpb, _, haeq, hbeq⟩ :=
    exists_band_roots hF heta hij hm hBl (hlg.trans hgp)
  have hs := superlevel_eq_of_roots hF heta hij hm0 ha hap hpb haeq hbeq
  have huab : u ∈ Ioo a b := hs ▸ (show 0 < u ∧ lower < curve F eta i j u by
    rw [hueq]; exact ⟨hu, hlg⟩)
  have hwab : w ∈ Ioo a b := hs ▸ (show 0 < w ∧ lower < curve F eta i j w by
    rw [hweq]; exact ⟨hu.trans (hup.trans hpw), hlg⟩)
  have hd := localized_integral_hasDerivAt hF heta hij hm0 ha hu hup hpw hueq hweq huab.1.le hwab.2.le
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hlg] with z hz
  exact area_eq_integral_larger_band hF heta hij hm0 ha hap hpb haeq hbeq hz.le

/-- The inverse is restricted to active area levels. Values outside the
active cost interval are only a totalization and receive no specification. -/
def activeLevel (F eta i j cost : ℝ) : ℝ :=
  Function.invFunOn (area F eta i j)
    (Ioo (PairCost.meanReward eta i) (curve F eta i j (peak eta i j))) (2 * cost)

theorem activeLevel_spec {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hcost : 0 < cost) (hbelow : cost < PairCost.gammaCost F eta i j) :
    activeLevel F eta i j cost ∈
      Ioo (PairCost.meanReward eta i) (curve F eta i j (peak eta i j)) ∧
      area F eta i j (activeLevel F eta i j cost) = 2 * cost := by
  obtain ⟨g, hg, _⟩ := exists_unique_area_level hF heta hij hm hcost hbelow
  exact ⟨Function.invFunOn_mem ⟨g, hg.1, hg.2⟩, Function.invFunOn_eq ⟨g, hg.1, hg.2⟩⟩

theorem activeLevel_eq_of_area_eq {F eta i j cost g : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hcost : 0 < cost) (hbelow : cost < PairCost.gammaCost F eta i j)
    (hg : g ∈ Ioo (PairCost.meanReward eta i) (curve F eta i j (peak eta i j)))
    (heq : area F eta i j g = 2 * cost) : activeLevel F eta i j cost = g := by
  have hs := activeLevel_spec hF heta hij hm hcost hbelow
  exact (area_strictAntiOn hF heta hij hm).injOn ⟨hs.1.1.le, hs.1.2.le⟩
    ⟨hg.1.le, hg.2.le⟩ (hs.2.trans heq.symm)

theorem activeLevel_strictAntiOn {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    StrictAntiOn (activeLevel F eta i j) (Ioo 0 (PairCost.gammaCost F eta i j)) := by
  intro a ha b hb hab
  have hsa := activeLevel_spec hF heta hij hm ha.1 ha.2
  have hsb := activeLevel_spec hF heta hij hm hb.1 hb.2
  by_contra h
  have hle := (area_strictAntiOn hF heta hij hm).antitoneOn
    ⟨hsa.1.1.le, hsa.1.2.le⟩ ⟨hsb.1.1.le, hsb.1.2.le⟩ (le_of_not_gt h)
  rw [hsa.2, hsb.2] at hle
  linarith

/-- Continuity of the active inverse is derived from strict order and the
area equation; no differentiability of the roots is assumed. -/
theorem activeLevel_continuousAt {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hcost : 0 < cost) (hbelow : cost < PairCost.gammaCost F eta i j) :
    ContinuousAt (activeLevel F eta i j) cost := by
  have hs := activeLevel_spec hF heta hij hm hcost hbelow
  have hA := area_strictAntiOn hF heta hij hm
  have hactive : ∀ᶠ c in 𝓝 cost, c ∈ Ioo 0 (PairCost.gammaCost F eta i j) :=
    isOpen_Ioo.mem_nhds ⟨hcost, hbelow⟩
  have hlin : ContinuousAt (fun c : ℝ => 2 * c) cost :=
    continuousAt_const.mul continuousAt_id
  apply tendsto_order.2
  constructor
  · intro z hz
    by_cases hzB : z ≤ PairCost.meanReward eta i
    · filter_upwards [hactive] with c hc
      exact hzB.trans_lt (activeLevel_spec hF heta hij hm hc.1 hc.2).1.1
    · have hBz := lt_of_not_ge hzB
      have hzmem : z ∈ Icc (PairCost.meanReward eta i) (curve F eta i j (peak eta i j)) :=
        ⟨hBz.le, (hz.trans hs.1.2).le⟩
      have hAz : 2 * cost < area F eta i j z := by
        rw [← hs.2]
        exact hA hzmem ⟨hs.1.1.le, hs.1.2.le⟩ hz
      filter_upwards [hactive, hlin.tendsto.eventually (eventually_lt_nhds hAz)] with c hc hcz
      have hsc := activeLevel_spec hF heta hij hm hc.1 hc.2
      by_contra h
      have hle := hA.antitoneOn ⟨hsc.1.1.le, hsc.1.2.le⟩ hzmem (le_of_not_gt h)
      rw [hsc.2] at hle
      exact not_lt_of_ge hle hcz
  · intro z hz
    by_cases hpz : curve F eta i j (peak eta i j) ≤ z
    · filter_upwards [hactive] with c hc
      exact (activeLevel_spec hF heta hij hm hc.1 hc.2).1.2.trans_le hpz
    · have hzp := lt_of_not_ge hpz
      have hzmem : z ∈ Icc (PairCost.meanReward eta i) (curve F eta i j (peak eta i j)) :=
        ⟨(hs.1.1.trans hz).le, hzp.le⟩
      have hAz : area F eta i j z < 2 * cost := by
        rw [← hs.2]
        exact hA ⟨hs.1.1.le, hs.1.2.le⟩ hzmem hz
      filter_upwards [hactive, hlin.tendsto.eventually (eventually_gt_nhds hAz)] with c hc hcz
      have hsc := activeLevel_spec hF heta hij hm hc.1 hc.2
      by_contra h
      have hle := hA.antitoneOn hzmem ⟨hsc.1.1.le, hsc.1.2.le⟩ (le_of_not_gt h)
      rw [hsc.2] at hle
      exact not_lt_of_ge hle hcz

theorem activeLevel_continuousOn {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    ContinuousOn (activeLevel F eta i j) (Ioo 0 (PairCost.gammaCost F eta i j)) :=
  fun _ hc => (activeLevel_continuousAt hF heta hij hm hc.1 hc.2).continuousWithinAt

/-- Implicit differentiation of the proved area equation. The denominator
is the actual positive reciprocal-flux integral over the active band. -/
theorem activeLevel_hasDerivAt_of_roots {F eta i j cost u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hcost : 0 < cost) (hbelow : cost < PairCost.gammaCost F eta i j)
    (hu : 0 < u) (hup : u < peak eta i j) (hpw : peak eta i j < w)
    (hueq : curve F eta i j u = activeLevel F eta i j cost)
    (hweq : curve F eta i j w = activeLevel F eta i j cost) :
    HasDerivAt (activeLevel F eta i j) (-2 / CycleNumerator.duration F u w) cost := by
  have hc := activeLevel_continuousAt hF heta hij hm hcost hbelow
  have hd := area_hasDerivAt_of_roots hF heta hij hm hu hup hpw hueq hweq
  have hcomp : (area F eta i j ∘ activeLevel F eta i j) =ᶠ[𝓝 cost]
      (fun c : ℝ => 2 * c) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show cost ∈ Ioo 0 (PairCost.gammaCost F eta i j)
      from ⟨hcost, hbelow⟩)] with c hc
    exact (activeLevel_spec hF heta hij hm hc.1 hc.2).2
  have hJ := CycleNumerator.duration_pos hF hu (hup.trans hpw)
  have hresult := HasDerivAt.of_comp_left hc hd ((hasDerivAt_id cost).const_mul 2)
    (neg_ne_zero.mpr hJ.ne') hcomp
  simpa only [mul_one, div_neg, neg_div] using hresult

/-- The roots and both derivatives are obtained at every strictly active
cost, without root-selection or differentiability hypotheses as inputs. -/
theorem exists_active_derivatives {F eta i j cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hcost : 0 < cost) (hbelow : cost < PairCost.gammaCost F eta i j) :
    ∃ u w, 0 < u ∧ u < peak eta i j ∧ peak eta i j < w ∧
      curve F eta i j u = activeLevel F eta i j cost ∧
      curve F eta i j w = activeLevel F eta i j cost ∧
      HasDerivAt (area F eta i j) (-CycleNumerator.duration F u w)
        (activeLevel F eta i j cost) ∧
      HasDerivAt (activeLevel F eta i j) (-2 / CycleNumerator.duration F u w) cost := by
  have hs := activeLevel_spec hF heta hij hm hcost hbelow
  obtain ⟨u, w, hu, hup, hpw, _, hueq, hweq⟩ := exists_band_roots hF heta hij hm hs.1.1 hs.1.2
  exact ⟨u, w, hu, hup, hpw, hueq, hweq,
    area_hasDerivAt_of_roots hF heta hij hm hu hup hpw hueq hweq,
    activeLevel_hasDerivAt_of_roots hF heta hij hm hcost hbelow hu hup hpw hueq hweq⟩

theorem activeLevel_differentiableOn {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    DifferentiableOn ℝ (activeLevel F eta i j) (Ioo 0 (PairCost.gammaCost F eta i j)) := by
  intro c hc
  obtain ⟨u, w, _, _, _, _, _, _, hd⟩ := exists_active_derivatives hF heta hij hm hc.1 hc.2
  exact hd.differentiableAt.differentiableWithinAt

end Switching.PairAreaDerivative
end
