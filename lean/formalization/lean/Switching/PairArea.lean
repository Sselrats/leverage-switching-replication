import Switching.GreenPoisson
import Switching.CycleNumerator
import Switching.SigmaDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The explicit pair curve and active-band area

All functions here use the actual Gamma-normalized cumulative integral and
flux. The curve derivative, its unimodal geometry, and the band area identities
are analytic statements. No stochastic realization or optimality is asserted.
-/

noncomputable section
namespace Switching.PairArea
open MeasureTheory Set Filter
open scoped Topology

def curve (F eta i j x : ℝ) : ℝ :=
  PairCost.pairCurve (CIRRatio.gammaNormalization F) F eta i j x

def peak (eta i j : ℝ) : ℝ := eta / ((i + j) / 2)

theorem curve_continuous {F : ℝ} (hF : 1 < F) (eta i j : ℝ) :
    Continuous (curve F eta i j) := by
  have hq : Continuous (GreenPoisson.flux F) :=
    (continuous_id.mul (CIRRatio.density_continuous hF _)).div_const F
  exact continuous_const.add (continuous_const.mul
    ((continuous_const.mul (GreenPoisson.cumulative_continuous hF)).add
      (continuous_const.mul hq)))

theorem curve_zero (F eta i j : ℝ) : curve F eta i j 0 = PairCost.meanReward eta i := by
  simp [curve, PairCost.pairCurve, CIRRatio.cumulative, CIRRatio.flux]

theorem curve_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j : ℝ) :
    HasDerivAt (curve F eta i j)
      (GammaMeasure.density F x * (j - i) * (eta - (i + j) / 2 * x)) x := by
  have hd := (((GreenPoisson.cumulative_hasDerivAt hF x).const_mul (eta - (i + j) / 2)).add
    ((GreenPoisson.flux_hasDerivAt hF hx).const_mul ((i + j) / 2))).const_mul (j - i)
  convert hd.const_add (PairCost.meanReward eta i) using 1
  · rfl
  · ring

theorem curve_hasDerivAt_reward {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j : ℝ) :
    HasDerivAt (curve F eta i j) (GammaMeasure.density F x *
      (GeneratorIdentity.reward eta j x - GeneratorIdentity.reward eta i x)) x := by
  convert curve_hasDerivAt hF hx eta i j using 1
  unfold GeneratorIdentity.reward
  ring

theorem peak_pos {eta i j : ℝ} (heta : 0 < eta) (hm : 0 < (i + j) / 2) :
    0 < peak eta i j := div_pos heta hm

theorem curve_strictMonoOn {F eta i j : ℝ} (hF : 1 < F) (_heta : 0 < eta)
    (hij : i < j) (hm : 0 < (i + j) / 2) :
    StrictMonoOn (curve F eta i j) (Icc 0 (peak eta i j)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (curve_continuous hF eta i j).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(curve_hasDerivAt hF hx.1 eta i j).deriv]
  have hxp : (i + j) / 2 * x < eta := by
    have ht := (lt_div_iff₀ hm).mp hx.2
    nlinarith
  exact mul_pos (mul_pos (GammaMeasure.density_pos hF hx.1) (sub_pos.mpr hij))
    (sub_pos.mpr hxp)

theorem curve_strictAntiOn {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : 0 < (i + j) / 2) :
    StrictAntiOn (curve F eta i j) (Ici (peak eta i j)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (curve_continuous hF eta i j).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx0 := (peak_pos heta hm).trans hx
  rw [(curve_hasDerivAt hF hx0 eta i j).deriv]
  have hxp : eta < (i + j) / 2 * x := by
    have ht := (div_lt_iff₀ hm).mp hx
    nlinarith
  exact mul_neg_of_pos_of_neg
    (mul_pos (GammaMeasure.density_pos hF hx0) (sub_pos.mpr hij)) (sub_neg.mpr hxp)

theorem curve_le_peak {F eta i j x : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : 0 < (i + j) / 2) (hx : 0 ≤ x) :
    curve F eta i j x ≤ curve F eta i j (peak eta i j) := by
  rcases le_total x (peak eta i j) with hxp | hpx
  · exact (curve_strictMonoOn hF heta hij hm).monotoneOn ⟨hx, hxp⟩
      ⟨(peak_pos heta hm).le, le_rfl⟩ hxp
  · exact (curve_strictAntiOn hF heta hij hm).antitoneOn (show peak eta i j ≤ peak eta i j from le_rfl) hpx hpx

theorem anchor_lt_peak {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : 0 < (i + j) / 2) :
    PairCost.meanReward eta i < curve F eta i j (peak eta i j) := by
  rw [← curve_zero F eta i j]
  exact curve_strictMonoOn hF heta hij hm ⟨le_rfl, (peak_pos heta hm).le⟩
    ⟨(peak_pos heta hm).le, le_rfl⟩ (peak_pos heta hm)

theorem curve_sub_anchor_div_flux {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j : ℝ) :
    (curve F eta i j x - PairCost.meanReward eta i) / GreenPoisson.flux F x =
      CycleNumerator.pairResidual F eta i j x := by
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  have hP := (div_eq_iff hq).mp (CIRRatio.gamma_cumulative_div_flux hF hx)
  change GreenPoisson.cumulative F x = ThetaKernel.theta F x * GreenPoisson.flux F x at hP
  change (PairCost.meanReward eta i + (j - i) *
    ((eta - (i + j) / 2) * GreenPoisson.cumulative F x +
      (i + j) / 2 * GreenPoisson.flux F x) - PairCost.meanReward eta i) /
    GreenPoisson.flux F x = _
  rw [hP]
  unfold CycleNumerator.pairResidual EdgeCeiling.residual
  field_simp
  ring

theorem curve_at_crossing {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hm : eta < (i + j) / 2) :
    curve F eta i j (SigmaDerivative.crossing F eta ((i + j) / 2)) =
      PairCost.meanReward eta i := by
  have hz := SigmaDerivative.crossing_pos hF heta hm
  have hd := curve_sub_anchor_div_flux hF hz eta i j
  have hr : CycleNumerator.pairResidual F eta i j
      (SigmaDerivative.crossing F eta ((i + j) / 2)) = 0 := by
    unfold CycleNumerator.pairResidual EdgeCeiling.residual
    rw [SigmaDerivative.theta_crossing hF heta hm]
    have he : ((i + j) / 2 - eta) * (((i + j) / 2) / ((i + j) / 2 - eta)) =
        (i + j) / 2 := by
      field_simp [show i + j - 2 * eta ≠ 0 by linarith]
    rw [he]
    simp
  rw [hr, div_eq_zero_iff] at hd
  rcases hd with hd | hd
  · exact sub_eq_zero.mp hd
  · exact False.elim ((GreenPoisson.flux_pos hF hz).ne' hd)

theorem peak_lt_crossing {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2) :
    peak eta i j < SigmaDerivative.crossing F eta ((i + j) / 2) := by
  have hz := SigmaDerivative.crossing_pos hF heta hm
  have hm0 : 0 < (i + j) / 2 := heta.trans hm
  by_contra h
  have hzp := le_of_not_gt h
  have hstrict := curve_strictMonoOn hF heta hij hm0
    ⟨le_rfl, (peak_pos heta hm0).le⟩ ⟨hz.le, hzp⟩ hz
  rw [curve_zero, curve_at_crossing hF heta hm] at hstrict
  exact lt_irrefl _ hstrict

def bandReward (F eta i j u w : ℝ) : ℝ :=
  ∫ x in u..w, curve F eta i j x / GreenPoisson.flux F x

def bandArea (F eta i j u w g : ℝ) : ℝ :=
  ∫ x in u..w, (curve F eta i j x - g) / GreenPoisson.flux F x

def bandValue (F eta cost i j u w : ℝ) : ℝ :=
  (bandReward F eta i j u w - 2 * cost) / CycleNumerator.duration F u w

theorem bandReward_integrable {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u ≤ w)
    (eta i j : ℝ) :
    IntervalIntegrable (fun x => curve F eta i j x / GreenPoisson.flux F x) volume u w := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huw]
  intro x hx
  have hx0 := hu.trans_le hx.1
  exact ((curve_continuous hF eta i j).continuousAt.div
    (GreenPoisson.flux_hasDerivAt hF hx0).continuousAt (GreenPoisson.flux_pos hF hx0).ne').continuousWithinAt

theorem bandArea_eq {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u ≤ w)
    (eta i j g : ℝ) :
    bandArea F eta i j u w g =
      bandReward F eta i j u w - g * CycleNumerator.duration F u w := by
  have hq := CycleNumerator.reciprocal_flux_intervalIntegrable hF hu huw
  unfold bandArea bandReward CycleNumerator.duration
  simp_rw [sub_div, div_eq_mul_inv]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul]
    rfl
  · simpa only [div_eq_mul_inv] using bandReward_integrable hF hu huw eta i j
  · exact hq.const_mul g

/-- The area on a fixed positive band is affine in the proposed reward. -/
theorem bandArea_hasDerivAt {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u ≤ w)
    (eta i j g : ℝ) :
    HasDerivAt (bandArea F eta i j u w) (-CycleNumerator.duration F u w) g := by
  have heq : bandArea F eta i j u w = fun a =>
      bandReward F eta i j u w - a * CycleNumerator.duration F u w :=
    funext (bandArea_eq hF hu huw eta i j)
  rw [heq]
  simpa using ((hasDerivAt_id g).mul_const (CycleNumerator.duration F u w)).const_sub
    (bandReward F eta i j u w)

theorem bandArea_continuous {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u ≤ w)
    (eta i j : ℝ) : Continuous (bandArea F eta i j u w) :=
  continuous_iff_continuousAt.mpr fun g => (bandArea_hasDerivAt hF hu huw eta i j g).continuousAt

theorem bandArea_strictAnti {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (eta i j : ℝ) : StrictAnti (bandArea F eta i j u w) := by
  intro g h hgh
  rw [bandArea_eq hF hu huw.le, bandArea_eq hF hu huw.le]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right hgh (CycleNumerator.duration_pos hF hu huw)) _

theorem bandValue_eq_iff_area {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (eta cost i j g : ℝ) :
    bandValue F eta cost i j u w = g ↔ bandArea F eta i j u w g = 2 * cost := by
  rw [bandValue, div_eq_iff (CycleNumerator.duration_pos hF hu huw).ne',
    bandArea_eq hF hu huw.le]
  constructor <;> intro h <;> linarith

/-- The two roots are derived by the intermediate value theorem on the
strictly increasing and decreasing pieces of the actual curve. -/
theorem exists_band_roots {F eta i j g : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2)
    (hg : PairCost.meanReward eta i < g) (hgp : g < curve F eta i j (peak eta i j)) :
    ∃ u w, 0 < u ∧ u < peak eta i j ∧ peak eta i j < w ∧
      w < SigmaDerivative.crossing F eta ((i + j) / 2) ∧
      curve F eta i j u = g ∧ curve F eta i j w = g := by
  have hm0 := heta.trans hm
  have hp := peak_pos heta hm0
  have hpz := peak_lt_crossing hF heta hij hm
  obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc hp.le
    (curve_continuous hF eta i j).continuousOn
    (show g ∈ Icc (curve F eta i j 0) (curve F eta i j (peak eta i j)) by
      rw [curve_zero]; exact ⟨hg.le, hgp.le⟩)
  obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc' hpz.le
    (curve_continuous hF eta i j).continuousOn
    (show g ∈ Icc (curve F eta i j (SigmaDerivative.crossing F eta ((i + j) / 2)))
      (curve F eta i j (peak eta i j)) by
      rw [curve_at_crossing hF heta hm]; exact ⟨hg.le, hgp.le⟩)
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by
    intro h; subst u; rw [curve_zero] at hueq; exact hg.ne hueq)
  have hup : u < peak eta i j := lt_of_le_of_ne hu.2 (by
    intro h; rw [h] at hueq; exact hgp.ne' hueq)
  have hpw : peak eta i j < w := lt_of_le_of_ne hw.1 (by
    intro h; rw [← h] at hweq; exact hgp.ne' hweq)
  have hwz : w < SigmaDerivative.crossing F eta ((i + j) / 2) :=
    lt_of_le_of_ne hw.2 (by
      intro h; rw [h, curve_at_crossing hF heta hm] at hweq; exact hg.ne hweq)
  exact ⟨u, w, hu0, hup, hpw, hwz, hueq, hweq⟩

def areaDensity (F eta i j g x : ℝ) : ℝ :=
  max (curve F eta i j x - g) 0 / GreenPoisson.flux F x

/-- The actual superlevel area, written as a positive-part integral on `x>0`. -/
def area (F eta i j g : ℝ) : ℝ := ∫ x in Ioi 0, areaDensity F eta i j g x

theorem areaDensity_continuousOn {F : ℝ} (hF : 1 < F) (eta i j g : ℝ) :
    ContinuousOn (areaDensity F eta i j g) (Ioi 0) := by
  intro x hx
  have hc : ContinuousAt (fun y => max (curve F eta i j y - g) 0 / GreenPoisson.flux F y) x :=
    (((curve_continuous hF eta i j).continuousAt.sub (continuousAt_const (y := g))).max
      (continuousAt_const (y := (0 : ℝ)))).div (GreenPoisson.flux_hasDerivAt hF hx).continuousAt
        (GreenPoisson.flux_pos hF hx).ne'
  exact hc.continuousWithinAt

theorem areaDensity_nonneg {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j g : ℝ) :
    0 ≤ areaDensity F eta i j g x :=
  div_nonneg (le_max_right _ _) (GreenPoisson.flux_pos hF hx).le

theorem areaDensity_antitone {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j : ℝ) :
    Antitone (fun g => areaDensity F eta i j g x) := by
  intro g h hgh
  apply div_le_div_of_nonneg_right _ (GreenPoisson.flux_pos hF hx).le
  exact max_le_max (sub_le_sub_left hgh _) le_rfl

theorem areaDensity_anchor {eta i j : ℝ} (F : ℝ) (hij : i < j)
    (hm : eta < (i + j) / 2) :
    areaDensity F eta i j (PairCost.meanReward eta i) =
      PairCost.integrand (CIRRatio.gammaNormalization F) F eta i j := by
  funext x
  unfold areaDensity PairCost.integrand
  rw [PairCost.max_meanReward_eq_left hij hm]
  rfl

theorem areaDensity_integrable {F eta i j g : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2) (hg : PairCost.meanReward eta i ≤ g) :
    IntegrableOn (areaDensity F eta i j g) (Ioi 0) := by
  have hb : IntegrableOn (areaDensity F eta i j (PairCost.meanReward eta i)) (Ioi 0) := by
    rw [areaDensity_anchor F hij hm]
    exact PairCost.integrand_integrable
      (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF)) hF heta hij hm
  apply hb.mono' ((areaDensity_continuousOn hF eta i j g).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (areaDensity_nonneg hF hx eta i j g)]
  exact areaDensity_antitone hF hx eta i j hg

theorem area_continuousOn {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2) :
    ContinuousOn (area F eta i j) (Ici (PairCost.meanReward eta i)) := by
  intro g hg
  apply continuousWithinAt_of_dominated
    (bound := areaDensity F eta i j (PairCost.meanReward eta i))
  · exact Eventually.of_forall fun h =>
      (areaDensity_continuousOn hF eta i j h).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (areaDensity_nonneg hF hx eta i j h)]
    exact areaDensity_antitone hF hx eta i j hh
  · exact areaDensity_integrable hF heta hij hm le_rfl
  · exact Eventually.of_forall fun x =>
      (((continuous_const.sub continuous_id).max continuous_const).div_const _).continuousWithinAt

theorem area_at_anchor {eta i j : ℝ} (F : ℝ) (hij : i < j)
    (hm : eta < (i + j) / 2) :
    area F eta i j (PairCost.meanReward eta i) = 2 * PairCost.gammaCost F eta i j := by
  unfold area
  rw [areaDensity_anchor F hij hm]
  unfold PairCost.gammaCost PairCost.cost
  ring

theorem area_at_peak {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : 0 < (i + j) / 2) :
    area F eta i j (curve F eta i j (peak eta i j)) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [areaDensity,
    max_eq_right (sub_nonpos.mpr (curve_le_peak hF heta hij hm hx.le)), zero_div, Pi.zero_apply]

theorem area_strictAntiOn {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2) :
    StrictAntiOn (area F eta i j)
      (Icc (PairCost.meanReward eta i) (curve F eta i j (peak eta i j))) := by
  intro g hg h hh hgh
  have hgi := areaDensity_integrable hF heta hij hm hg.1
  have hhi := areaDensity_integrable hF heta hij hm hh.1
  have hp := peak_pos heta (heta.trans hm)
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

/-- Existence and uniqueness of the active area level are consequences of
the actual integral's continuity, strict decrease, and endpoint values. -/
theorem exists_unique_area_level {F eta cost i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2) (hcost : 0 < cost)
    (hbelow : cost < PairCost.gammaCost F eta i j) :
    ∃! g, g ∈ Ioo (PairCost.meanReward eta i) (curve F eta i j (peak eta i j)) ∧
      area F eta i j g = 2 * cost := by
  have hbp := anchor_lt_peak hF heta hij (heta.trans hm)
  have hc := (area_continuousOn hF heta hij hm).mono
    (show Icc (PairCost.meanReward eta i) (curve F eta i j (peak eta i j)) ⊆
      Ici (PairCost.meanReward eta i) from fun _ hx => hx.1)
  obtain ⟨g, hg, heq⟩ := intermediate_value_Icc' hbp.le hc
    (show 2 * cost ∈ Icc (area F eta i j (curve F eta i j (peak eta i j)))
      (area F eta i j (PairCost.meanReward eta i)) by
      rw [area_at_peak hF heta hij (heta.trans hm), area_at_anchor F hij hm]
      constructor <;> linarith)
  have hgl : PairCost.meanReward eta i < g := lt_of_le_of_ne hg.1 (by
    intro h; rw [← h, area_at_anchor F hij hm] at heq; linarith)
  have hgu : g < curve F eta i j (peak eta i j) := lt_of_le_of_ne hg.2 (by
    intro h; rw [h, area_at_peak hF heta hij (heta.trans hm)] at heq; linarith)
  refine ⟨g, ⟨⟨hgl, hgu⟩, heq⟩, ?_⟩
  intro h hh
  exact (area_strictAntiOn hF heta hij hm).injOn ⟨hh.1.1.le, hh.1.2.le⟩ hg
    (hh.2.trans heq.symm)

theorem superlevel_eq_of_roots {F eta i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < peak eta i j) (hpw : peak eta i j < w)
    (hueq : curve F eta i j u = g) (hweq : curve F eta i j w = g) :
    {x : ℝ | 0 < x ∧ g < curve F eta i j x} = Ioo u w := by
  have hmono := curve_strictMonoOn hF heta hij hm
  have hanti := curve_strictAntiOn hF heta hij hm
  ext x
  constructor
  · rintro ⟨hx, hgx⟩
    constructor
    · by_contra h
      have hxu := le_of_not_gt h
      have he := hmono.monotoneOn ⟨hx.le, hxu.trans hup.le⟩ ⟨hu.le, hup.le⟩ hxu
      rw [hueq] at he
      exact not_lt_of_ge he hgx
    · by_contra h
      have hwx := le_of_not_gt h
      have he := hanti.antitoneOn hpw.le (hpw.le.trans hwx) hwx
      rw [hweq] at he
      exact not_lt_of_ge he hgx
  · rintro ⟨hux, hxw⟩
    refine ⟨hu.trans hux, ?_⟩
    rcases le_total x (peak eta i j) with hxp | hpx
    · rw [← hueq]
      exact hmono ⟨hu.le, hup.le⟩ ⟨(hu.trans hux).le, hxp⟩ hux
    · rw [← hweq]
      exact hanti hpx hpw.le hxw

/-- The positive-part integral is exactly the integral over the actual
superlevel band; endpoints have zero Lebesgue measure. -/
theorem area_eq_bandArea_of_roots {F eta i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < peak eta i j) (hpw : peak eta i j < w)
    (hueq : curve F eta i j u = g) (hweq : curve F eta i j w = g) :
    area F eta i j g = bandArea F eta i j u w g := by
  have hs := superlevel_eq_of_roots hF heta hij hm hu hup hpw hueq hweq
  have hsub : Ioo u w ⊆ Ioi (0 : ℝ) := fun _ hx => hu.trans hx.1
  unfold area bandArea
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
  · rw [intervalIntegral.integral_of_le (hup.trans hpw).le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hxg : g < curve F eta i j x := (hs.symm ▸ hx).2
    exact congrArg (fun z => z / GreenPoisson.flux F x) (max_eq_left (sub_nonneg.mpr hxg.le))
  · intro x hx
    have hxg : curve F eta i j x ≤ g := by
      by_contra h
      exact hx.2 (hs ▸ (show 0 < x ∧ g < curve F eta i j x from ⟨hx.1, lt_of_not_ge h⟩))
    simp only [areaDensity, max_eq_right (sub_nonpos.mpr hxg), zero_div]

/-- Positive costs strictly below the actual pair integral produce a unique
area level and two finite positive roots with exactly that band ratio. -/
theorem exists_active_band {F eta cost i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2) (hcost : 0 < cost)
    (hbelow : cost < PairCost.gammaCost F eta i j) :
    ∃ g u w, PairCost.meanReward eta i < g ∧ g < curve F eta i j (peak eta i j) ∧
      0 < u ∧ u < peak eta i j ∧ peak eta i j < w ∧
      curve F eta i j u = g ∧ curve F eta i j w = g ∧
      area F eta i j g = 2 * cost ∧ bandValue F eta cost i j u w = g := by
  obtain ⟨g, ⟨hg, heq⟩, _⟩ := exists_unique_area_level hF heta hij hm hcost hbelow
  obtain ⟨u, w, hu, hup, hpw, _, hueq, hweq⟩ := exists_band_roots hF heta hij hm hg.1 hg.2
  refine ⟨g, u, w, hg.1, hg.2, hu, hup, hpw, hueq, hweq, heq, ?_⟩
  apply (bandValue_eq_iff_area hF hu (hup.trans hpw) eta cost i j g).2
  rw [← area_eq_bandArea_of_roots hF heta hij (heta.trans hm) hu hup hpw hueq hweq]
  exact heq

/-- This is the manuscript's untruncated integral over the actual positive
superlevel set, with the state-space restriction made explicit. -/
theorem area_eq_superlevel {F : ℝ} (hF : 1 < F) (eta i j g : ℝ) :
    area F eta i j g =
      ∫ x in {x : ℝ | 0 < x ∧ g < curve F eta i j x},
        (curve F eta i j x - g) / GreenPoisson.flux F x := by
  have hsub : {x : ℝ | 0 < x ∧ g < curve F eta i j x} ⊆ Ioi 0 := fun _ hx => hx.1
  unfold area
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioi.inter ((isOpen_lt continuous_const
        (curve_continuous hF eta i j)).measurableSet))] with x hx
    exact congrArg (fun z => z / GreenPoisson.flux F x) (max_eq_left (sub_nonneg.mpr hx.2.le))
  · intro x hx
    have hle : curve F eta i j x ≤ g := by
      by_contra h
      exact hx.2 ⟨hx.1, lt_of_not_ge h⟩
    simp only [areaDensity, max_eq_right (sub_nonpos.mpr hle), zero_div]

theorem bandArea_integrable {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u ≤ w)
    (eta i j g : ℝ) :
    IntervalIntegrable (fun x => (curve F eta i j x - g) / GreenPoisson.flux F x)
      volume u w := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huw]
  intro x hx
  have hx0 := hu.trans_le hx.1
  have hc : ContinuousAt (fun y => (curve F eta i j y - g) / GreenPoisson.flux F y) x :=
    (((curve_continuous hF eta i j).continuousAt.sub (continuousAt_const (y := g))).div
    (GreenPoisson.flux_hasDerivAt hF hx0).continuousAt
      (GreenPoisson.flux_pos hF hx0).ne')
  exact hc.continuousWithinAt

/-- Every positive finite trial band has area at most the genuine superlevel
area. The trial band need not have conjugate endpoints. -/
theorem bandArea_le_area {F eta i j g u w : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2) (hg : PairCost.meanReward eta i ≤ g)
    (hu : 0 < u) (huw : u ≤ w) :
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
      apply setIntegral_mono_set (areaDensity_integrable hF heta hij hm hg)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact areaDensity_nonneg hF hx eta i j g
      · exact Eventually.of_forall fun _ hx => hu.trans hx.1

/-- The area solution bounds every positive finite band ratio, separately
from any claim about a stochastic policy class or all balanced measures. -/
theorem bandValue_le_of_area_eq {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2)
    (hg : PairCost.meanReward eta i ≤ g) (heq : area F eta i j g = 2 * cost)
    (hu : 0 < u) (huw : u < w) :
    bandValue F eta cost i j u w ≤ g := by
  have harea := bandArea_le_area hF heta hij hm hg hu huw.le
  rw [heq, bandArea_eq hF hu huw.le] at harea
  rw [bandValue, div_le_iff₀ (CycleNumerator.duration_pos hF hu huw)]
  linarith

end Switching.PairArea
end
