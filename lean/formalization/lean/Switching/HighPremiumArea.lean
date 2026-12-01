import Switching.HighPremiumPair
import Switching.PairAreaDerivative

/-!
# Active pair areas at and above the premium midpoint

All curves, quotients, and areas are the actual Gamma-normalized definitions
from `PairArea`. Above the better holding reward the integrand on the positive
half-line is supported in a positive compact band. At the holding reward
its tail area is infinite. This gives analytic area equations for every positive cost;
stochastic gain and control-class identifications are not asserted here.
-/

noncomputable section
namespace Switching.HighPremiumArea
open MeasureTheory Set Filter PairArea
open scoped Topology

theorem cumulative_tendsto_one {F : ℝ} (hF : 1 < F) :
    Tendsto (GreenPoisson.cumulative F) atTop (𝓝 1) := by
  have ht := (tendsto_integral_Ioi_zero (μ := GammaMeasure.law F)
    (f := fun _ : ℝ => (1 : ℝ)) tendsto_id).const_sub 1
  have heq : (fun x : ℝ => 1 - ∫ _ in Ioi x, (1 : ℝ) ∂GammaMeasure.law F) =ᶠ[atTop]
      GreenPoisson.cumulative F := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [GammaTailRatio.integral_Ioi_one hF hx]
    ring
  simpa only [sub_zero] using ht.congr' heq

theorem flux_tendsto_zero {F : ℝ} (hF : 1 < F) :
    Tendsto (GreenPoisson.flux F) atTop (𝓝 0) := by
  apply (tendsto_integral_Ioi_zero (μ := GammaMeasure.law F)
    (f := fun x : ℝ => x - 1) tendsto_id).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact GammaTailRatio.integral_Ioi_excess hF hx

theorem curve_tendsto {F : ℝ} (hF : 1 < F) (eta i j : ℝ) :
    Tendsto (curve F eta i j) atTop (𝓝 (PairCost.meanReward eta j)) := by
  have ht := (tendsto_const_nhds (x := PairCost.meanReward eta i)).add
    ((tendsto_const_nhds (x := j - i)).mul
      (((tendsto_const_nhds (x := eta - (i + j) / 2)).mul (cumulative_tendsto_one hF)).add
        ((tendsto_const_nhds (x := (i + j) / 2)).mul (flux_tendsto_zero hF))))
  have hb : PairCost.meanReward eta i +
      (j - i) * ((eta - (i + j) / 2) * 1 + (i + j) / 2 * 0) =
      PairCost.meanReward eta j := by
    rw [mul_one, mul_zero, add_zero, ← PairCost.meanReward_sub]
    ring
  change Tendsto (fun x => PairCost.meanReward eta i + (j - i) *
    ((eta - (i + j) / 2) * GreenPoisson.cumulative F x + (i + j) / 2 * GreenPoisson.flux F x))
    atTop (𝓝 (PairCost.meanReward eta j))
  simpa only [hb] using ht

theorem max_meanReward_eq_right {eta i j : ℝ} (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) :
    max (PairCost.meanReward eta i) (PairCost.meanReward eta j) = PairCost.meanReward eta j := by
  apply max_eq_right
  have h := mul_nonneg (sub_nonneg.mpr hij.le) (sub_nonneg.mpr hm)
  rw [← PairCost.meanReward_sub] at h
  linarith

theorem upper_anchor_lt_peak {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hmid : 0 < (i + j) / 2) :
    PairCost.meanReward eta j < curve F eta i j (peak eta i j) := by
  have ha := curve_strictAntiOn hF heta hij hmid
  have hlim : PairCost.meanReward eta j ≤ curve F eta i j (peak eta i j + 1) := by
    apply le_of_tendsto (curve_tendsto hF eta i j)
    filter_upwards [eventually_ge_atTop (peak eta i j + 1)] with x hx
    exact ha.antitoneOn (show peak eta i j ≤ peak eta i j + 1 by linarith)
      (show peak eta i j ≤ x by linarith) hx
  exact hlim.trans_lt (ha (show peak eta i j ≤ peak eta i j from le_rfl)
    (show peak eta i j ≤ peak eta i j + 1 by linarith) (by linarith))

/-- Both roots are positive and finite; the right root is obtained from the
actual tail limit, without a low-premium crossing hypothesis. -/
theorem exists_band_roots {F eta i j g : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hm : (i + j) / 2 ≤ eta)
    (hg : PairCost.meanReward eta j < g) (hgp : g < curve F eta i j (peak eta i j)) :
    ∃ u w, 0 < u ∧ u < peak eta i j ∧ peak eta i j < w ∧
      curve F eta i j u = g ∧ curve F eta i j w = g := by
  have hmid : 0 < (i + j) / 2 := by linarith
  have hp := peak_pos heta hmid
  have hBi : PairCost.meanReward eta i < g :=
    (le_max_left _ _).trans_lt ((max_meanReward_eq_right hij hm) ▸ hg)
  obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc hp.le
    (curve_continuous hF eta i j).continuousOn
    (show g ∈ Icc (curve F eta i j 0) (curve F eta i j (peak eta i j)) by
      rw [curve_zero]; exact ⟨hBi.le, hgp.le⟩)
  obtain ⟨t, ht, htg⟩ := ((eventually_gt_atTop (peak eta i j)).and
    ((curve_tendsto hF eta i j).eventually_lt_const hg)).exists
  obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc' ht.le
    (curve_continuous hF eta i j).continuousOn
    (show g ∈ Icc (curve F eta i j t) (curve F eta i j (peak eta i j)) from ⟨htg.le, hgp.le⟩)
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by
    intro h; subst u; rw [curve_zero] at hueq; exact hBi.ne hueq)
  have hup : u < peak eta i j := lt_of_le_of_ne hu.2 (by
    intro h; rw [h] at hueq; exact hgp.ne' hueq)
  have hpw : peak eta i j < w := lt_of_le_of_ne hw.1 (by
    intro h; rw [← h] at hweq; exact hgp.ne' hweq)
  exact ⟨u, w, hu0, hup, hpw, hueq, hweq⟩

theorem areaDensity_integrable_of_lower_roots {F eta i j lower g a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hmid : 0 < (i + j) / 2)
    (ha : 0 < a) (hap : a < peak eta i j) (hpb : peak eta i j < b)
    (haeq : curve F eta i j a = lower) (hbeq : curve F eta i j b = lower)
    (hlg : lower ≤ g) : IntegrableOn (areaDensity F eta i j g) (Ioi 0) := by
  have hcompact : IntegrableOn (areaDensity F eta i j g) (Icc a b) :=
    ((areaDensity_continuousOn hF eta i j g).mono
      (show Icc a b ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1)).integrableOn_Icc
  have hs := superlevel_eq_of_roots hF heta hij hmid ha hap hpb haeq hbeq
  apply hcompact.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro x hx
  have hle : curve F eta i j x ≤ lower := by
    by_contra h
    have hxband : x ∈ Ioo a b := hs ▸ (show 0 < x ∧ lower < curve F eta i j x from
      ⟨hx.1, lt_of_not_ge h⟩)
    exact hx.2 (Ioo_subset_Icc_self hxband)
  simp only [areaDensity, max_eq_right (sub_nonpos.mpr (hle.trans hlg)), zero_div]

/-- A lower level above the holding reward supplies a positive compact
support bound, including for levels at or above the curve's peak. -/
theorem areaDensity_integrable {F eta i j g : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hm : (i + j) / 2 ≤ eta)
    (hg : PairCost.meanReward eta j < g) :
    IntegrableOn (areaDensity F eta i j g) (Ioi 0) := by
  have hmid : 0 < (i + j) / 2 := by linarith
  have hBp := upper_anchor_lt_peak hF heta hij hmid
  let lower := (PairCost.meanReward eta j + min g (curve F eta i j (peak eta i j))) / 2
  have hBl : PairCost.meanReward eta j < lower := by
    dsimp [lower]
    have := lt_min hg hBp
    linarith
  have hlg : lower < g := by
    dsimp [lower]
    have := min_le_left g (curve F eta i j (peak eta i j))
    linarith
  have hlp : lower < curve F eta i j (peak eta i j) := by
    dsimp [lower]
    have := min_le_right g (curve F eta i j (peak eta i j))
    linarith
  obtain ⟨a, b, ha, hap, hpb, haeq, hbeq⟩ := exists_band_roots hF heta hi hij hm hBl hlp
  exact areaDensity_integrable_of_lower_roots hF heta hij hmid ha hap hpb haeq hbeq hlg.le

theorem area_continuousAt {F eta i j g : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hm : (i + j) / 2 ≤ eta)
    (hg : PairCost.meanReward eta j < g) : ContinuousAt (area F eta i j) g := by
  let lower := (PairCost.meanReward eta j + g) / 2
  have hBl : PairCost.meanReward eta j < lower := by dsimp [lower]; linarith
  have hlg : lower < g := by dsimp [lower]; linarith
  apply continuousAt_of_dominated (bound := areaDensity F eta i j lower)
  · exact Eventually.of_forall fun h =>
      (areaDensity_continuousOn hF eta i j h).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_gt_nhds hlg] with h hh
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (areaDensity_nonneg hF hx eta i j h)]
    exact areaDensity_antitone hF hx eta i j hh.le
  · exact areaDensity_integrable hF heta hi hij hm hBl
  · exact Eventually.of_forall fun x =>
      (((continuous_const.sub continuous_id).max continuous_const).div_const _).continuousAt

theorem area_continuousOn {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hm : (i + j) / 2 ≤ eta) :
    ContinuousOn (area F eta i j) (Ioi (PairCost.meanReward eta j)) :=
  fun _ hg => (area_continuousAt hF heta hi hij hm hg).continuousWithinAt

theorem area_strictAntiOn {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hm : (i + j) / 2 ≤ eta) :
    StrictAntiOn (area F eta i j)
      (Ioc (PairCost.meanReward eta j) (curve F eta i j (peak eta i j))) := by
  intro g hg h hh hgh
  have hgi := areaDensity_integrable hF heta hi hij hm hg.1
  have hhi := areaDensity_integrable hF heta hi hij hm hh.1
  have hp := peak_pos heta (show 0 < (i + j) / 2 by linarith)
  let d := fun x => areaDensity F eta i j g x - areaDensity F eta i j h x
  have hdn : ∀ᵐ x ∂volume.restrict (Ioi 0), 0 ≤ d x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sub_nonneg.mpr (areaDensity_antitone hF hx eta i j hgh.le)
  have hdp : 0 < d (peak eta i j) := by
    dsimp [d, areaDensity]
    rw [max_eq_left (sub_nonneg.mpr hg.2), max_eq_left (sub_nonneg.mpr hh.2), ← sub_div]
    exact div_pos (by linarith) (GreenPoisson.flux_pos hF hp)
  have hdc : ContinuousAt d (peak eta i j) :=
    ((areaDensity_continuousOn hF eta i j g).continuousAt (isOpen_Ioi.mem_nhds hp)).sub
      ((areaDensity_continuousOn hF eta i j h).continuousAt (isOpen_Ioi.mem_nhds hp))
  have hs : 0 < volume (Function.support d ∩ Ioi 0) := by
    apply Measure.measure_pos_of_mem_nhds
    filter_upwards [hdc.tendsto.eventually (eventually_gt_nhds hdp), eventually_gt_nhds hp]
      with x hdx hx
    exact ⟨hdx.ne', hx⟩
  have hint : 0 < ∫ x in Ioi 0, d x :=
    (setIntegral_pos_iff_support_of_nonneg_ae hdn (hgi.sub hhi)).2 hs
  dsimp only [d] at hint
  rw [integral_sub hgi hhi] at hint
  exact sub_pos.mp hint

/-- Any positive trial band gives a lower bound on the actual area. -/
theorem bandArea_le_area {F eta i j g u w : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hm : (i + j) / 2 ≤ eta)
    (hg : PairCost.meanReward eta j < g) (hu : 0 < u) (huw : u ≤ w) :
    bandArea F eta i j u w g ≤ area F eta i j g := by
  have hp : IntervalIntegrable (areaDensity F eta i j g) volume u w :=
    ((areaDensity_continuousOn hF eta i j g).mono
      (show Icc u w ⊆ Ioi 0 from fun _ hx => hu.trans_le hx.1)).intervalIntegrable_of_Icc huw
  calc
    bandArea F eta i j u w g ≤ ∫ x in u..w, areaDensity F eta i j g x := by
      apply intervalIntegral.integral_mono_on huw (bandArea_integrable hF hu huw eta i j g) hp
      intro x hx
      exact div_le_div_of_nonneg_right (le_max_left _ _) (GreenPoisson.flux_pos hF (hu.trans_le hx.1)).le
    _ ≤ area F eta i j g := by
      rw [intervalIntegral.integral_of_le huw]
      apply setIntegral_mono_set (areaDensity_integrable hF heta hi hij hm hg)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact areaDensity_nonneg hF hx eta i j g
      · exact Eventually.of_forall fun _ hx => hu.trans hx.1

theorem anchor_quotient_eventually_lower {F eta i j : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hmid : 0 < (i + j) / 2) :
    ∀ᶠ x in atTop, (j - i) * ((i + j) / 2) / 2 ≤
      (curve F eta i j x - PairCost.meanReward eta j) / GreenPoisson.flux F x := by
  have hc : 0 < (j - i) * ((i + j) / 2) / 2 := by positivity
  filter_upwards [HighPremiumPair.gammaIntegrand_eventually_pos_lower hF hij hm hmid,
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hmax : HighPremiumPair.gammaIntegrand F eta i j x =
      max ((curve F eta i j x - PairCost.meanReward eta j) / GreenPoisson.flux F x) 0 := by
    unfold HighPremiumPair.gammaIntegrand PairCost.integrand
    rw [max_meanReward_eq_right hij hm]
    change max (curve F eta i j x - PairCost.meanReward eta j) 0 / GreenPoisson.flux F x = _
    rw [← max_div_div_right (GreenPoisson.flux_pos hF hx0).le, zero_div]
  rw [hmax] at hx
  have hpos : 0 < (curve F eta i j x - PairCost.meanReward eta j) / GreenPoisson.flux F x :=
    (lt_max_iff.mp (hc.trans_le hx)).resolve_right (lt_irrefl 0)
  rwa [max_eq_left hpos.le] at hx

/-- Arbitrarily large areas already occur on positive finite trial bands
at the holding reward. No divergent real integral is used in this step. -/
theorem exists_large_anchor_band {F eta i j : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hmid : 0 < (i + j) / 2) (target : ℝ) :
    ∃ u w, 0 < u ∧ u < w ∧ target < bandArea F eta i j u w (PairCost.meanReward eta j) := by
  let c := (j - i) * ((i + j) / 2) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨a, ha⟩ := eventually_atTop.1 (anchor_quotient_eventually_lower hF hij hm hmid)
  let u := max 1 a
  let w := u + (max 0 target + 1) / c
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left 1 a)
  have hlen : 0 < (max 0 target + 1) / c := div_pos (by have := le_max_left 0 target; linarith) hc
  have huw : u < w := by dsimp [w]; linarith
  have hlow : (w - u) * c ≤ bandArea F eta i j u w (PairCost.meanReward eta j) := by
    have hint := intervalIntegral.integral_mono_on huw.le intervalIntegrable_const
      (bandArea_integrable hF hu huw.le eta i j (PairCost.meanReward eta j))
      (fun x hx => ha x ((le_max_right 1 a).trans hx.1))
    change (w - u) * ((j - i) * ((i + j) / 2) / 2) ≤
      ∫ x in u..w, (curve F eta i j x - PairCost.meanReward eta j) / GreenPoisson.flux F x
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hint
  have heq : (w - u) * c = max 0 target + 1 := by
    dsimp [w]
    field_simp
    ring
  refine ⟨u, w, hu, huw, ?_⟩
  rw [heq] at hlow
  have := le_max_right 0 target
  linarith

/-- The finite superlevel areas grow without bound as the level decreases
to the better holding reward. This is a real-valued right-hand limit. -/
theorem area_tendsto_atTop {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hm : (i + j) / 2 ≤ eta) :
    Tendsto (area F eta i j) (𝓝[>] (PairCost.meanReward eta j)) atTop := by
  apply tendsto_atTop.2
  intro target
  obtain ⟨u, w, hu, huw, hlarge⟩ := exists_large_anchor_band hF hij hm (by linarith) target
  have hevent := (bandArea_continuous hF hu huw.le eta i j).continuousAt.tendsto.eventually_const_lt hlarge
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with g hg hgB
  exact hg.le.trans (bandArea_le_area hF heta hi hij hm hgB hu huw.le)

/-- Every positive finite switching cost has exactly one active area level,
even though the boundary area itself is infinite. -/
theorem exists_unique_area_level {F eta cost i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hcost : 0 < cost) :
    ∃! g, g ∈ Ioo (PairCost.meanReward eta j) (curve F eta i j (peak eta i j)) ∧
      area F eta i j g = 2 * cost := by
  have hmid : 0 < (i + j) / 2 := by linarith
  have hBp := upper_anchor_lt_peak hF heta hij hmid
  have hbig := (area_tendsto_atTop hF heta hi hij hm).eventually
    (eventually_gt_atTop (2 * cost))
  have hsmall : ∀ᶠ g in 𝓝[>] (PairCost.meanReward eta j), g < curve F eta i j (peak eta i j) :=
    (eventually_lt_nhds hBp).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ g in 𝓝[>] (PairCost.meanReward eta j), PairCost.meanReward eta j < g :=
    self_mem_nhdsWithin
  obtain ⟨lower, hBl, hlp, hlarea⟩ := (hpos.and (hsmall.and hbig)).exists
  have hc : ContinuousOn (area F eta i j) (Icc lower (curve F eta i j (peak eta i j))) :=
    (area_continuousOn hF heta hi hij hm).mono (fun _ hx => hBl.trans_le hx.1)
  obtain ⟨g, hg, heq⟩ := intermediate_value_Icc' hlp.le hc
    (show 2 * cost ∈ Icc (area F eta i j (curve F eta i j (peak eta i j)))
      (area F eta i j lower) by
      rw [area_at_peak hF heta hij hmid]
      constructor <;> linarith)
  have hgl : PairCost.meanReward eta j < g := hBl.trans_le hg.1
  have hgu : g < curve F eta i j (peak eta i j) := lt_of_le_of_ne hg.2 (by
    intro h; rw [h, area_at_peak hF heta hij hmid] at heq; linarith)
  refine ⟨g, ⟨⟨hgl, hgu⟩, heq⟩, ?_⟩
  intro h hh
  exact (area_strictAntiOn hF heta hi hij hm).injOn ⟨hh.1.1, hh.1.2.le⟩ ⟨hgl, hgu.le⟩
    (hh.2.trans heq.symm)

/-- Local differentiation uses a fixed larger band obtained from an actual
lower-level pair of roots. Its two exceptional kink points are null. -/
theorem area_hasDerivAt_of_roots {F eta i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (hm : (i + j) / 2 ≤ eta) (hg : PairCost.meanReward eta j < g)
    (hu : 0 < u) (hup : u < peak eta i j) (hpw : peak eta i j < w)
    (hueq : curve F eta i j u = g) (hweq : curve F eta i j w = g) :
    HasDerivAt (area F eta i j) (-CycleNumerator.duration F u w) g := by
  have hmid : 0 < (i + j) / 2 := by linarith
  have hgp : g < curve F eta i j (peak eta i j) := by
    rw [← hueq]
    exact (curve_strictMonoOn hF heta hij hmid) ⟨hu.le, hup.le⟩
      ⟨(peak_pos heta hmid).le, le_rfl⟩ hup
  let lower := (PairCost.meanReward eta j + g) / 2
  have hBl : PairCost.meanReward eta j < lower := by dsimp [lower]; linarith
  have hlg : lower < g := by dsimp [lower]; linarith
  obtain ⟨a, b, ha, hap, hpb, haeq, hbeq⟩ :=
    exists_band_roots hF heta hi hij hm hBl (hlg.trans hgp)
  have hs := superlevel_eq_of_roots hF heta hij hmid ha hap hpb haeq hbeq
  have huab : u ∈ Ioo a b := hs ▸ (show 0 < u ∧ lower < curve F eta i j u by
    rw [hueq]; exact ⟨hu, hlg⟩)
  have hwab : w ∈ Ioo a b := hs ▸ (show 0 < w ∧ lower < curve F eta i j w by
    rw [hweq]; exact ⟨hu.trans (hup.trans hpw), hlg⟩)
  have hd := PairAreaDerivative.localized_integral_hasDerivAt hF heta hij hmid ha hu hup hpw
    hueq hweq huab.1.le hwab.2.le
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hlg] with z hz
  exact PairAreaDerivative.area_eq_integral_larger_band hF heta hij hmid ha hap hpb haeq hbeq hz.le

/-- The level, the two finite roots, the area equation, and its derivative
are obtained from model parameters and an arbitrary positive cost. -/
theorem exists_active_band {F eta cost i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hcost : 0 < cost) :
    ∃ g u w, g ∈ Ioo (PairCost.meanReward eta j) (curve F eta i j (peak eta i j)) ∧
      0 < u ∧ u < peak eta i j ∧ peak eta i j < w ∧
      curve F eta i j u = g ∧ curve F eta i j w = g ∧
      area F eta i j g = 2 * cost ∧
      HasDerivAt (area F eta i j) (-CycleNumerator.duration F u w) g := by
  obtain ⟨g, hg, _⟩ := exists_unique_area_level hF heta hi hij hm hcost
  obtain ⟨u, w, hu, hup, hpw, hueq, hweq⟩ := exists_band_roots hF heta hi hij hm hg.1.1 hg.1.2
  exact ⟨g, u, w, hg.1, hu, hup, hpw, hueq, hweq, hg.2,
    area_hasDerivAt_of_roots hF heta hi hij hm hg.1.1 hu hup hpw hueq hweq⟩

end Switching.HighPremiumArea
end
