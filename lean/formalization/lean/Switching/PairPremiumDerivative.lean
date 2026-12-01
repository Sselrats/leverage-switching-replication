import Switching.ActivePairMeasureValue
import Switching.PremiumCurvature
import Switching.PhysicalValue

/-!
# Premium derivatives of the actual pair-band objective

The curve and all integrals in this file use normalized state and premium.
The weighted slope is identified with the mean leverage of the actual
balanced occupation vector. Moving-band results explicitly assume
differentiable endpoint functions. They derive the first and second
derivatives of the original two-label balanced-measure value, including
strictly positive curvature; existence of such endpoint functions is not
an implicit function theorem in this module. A final scaling lemma
transfers the first derivative to physical premium. No stochastic
realization is asserted.
-/

noncomputable section

namespace Switching.PairPremiumDerivative

open Set MeasureTheory Filter
open scoped Topology

def leverageCurve (F i j x : ℝ) : ℝ :=
  i + (j - i) * GreenPoisson.cumulative F x

def slopeIntegral (F i j u w : ℝ) : ℝ :=
  ∫ x in u..w, leverageCurve F i j x / GreenPoisson.flux F x

def bandSlope (F i j u w : ℝ) : ℝ :=
  slopeIntegral F i j u w / CycleNumerator.duration F u w

theorem leverageCurve_continuous {F : ℝ} (hF : 1 < F) (i j : ℝ) :
    Continuous (leverageCurve F i j) :=
  continuous_const.add (continuous_const.mul (GreenPoisson.cumulative_continuous hF))

theorem curve_affine (F eta nominal i j x : ℝ) :
    PairArea.curve F eta i j x = PairArea.curve F nominal i j x +
      (eta - nominal) * leverageCurve F i j x := by
  unfold PairArea.curve PairCost.pairCurve PairCost.meanReward leverageCurve
    GreenPoisson.cumulative
  ring

theorem curve_premium_hasDerivAt (F eta i j x : ℝ) :
    HasDerivAt (fun b => PairArea.curve F b i j x) (leverageCurve F i j x) eta := by
  convert (((hasDerivAt_id eta).sub_const eta).mul_const (leverageCurve F i j x)).const_add
    (PairArea.curve F eta i j x) using 1
  · funext b
    exact curve_affine F b eta i j x
  · ring

theorem slopeDensity_continuousOn {F : ℝ} (hF : 1 < F) (i j : ℝ) :
    ContinuousOn (fun x => leverageCurve F i j x / GreenPoisson.flux F x) (Ioi 0) := by
  intro x hx
  exact ((leverageCurve_continuous hF i j).continuousAt.div
    (GreenPoisson.flux_hasDerivAt hF hx).continuousAt
    (GreenPoisson.flux_pos hF hx).ne').continuousWithinAt

theorem slopeDensity_intervalIntegrable {F u w : ℝ} (hF : 1 < F)
    (hu : 0 < u) (huw : u ≤ w) (i j : ℝ) :
    IntervalIntegrable (fun x => leverageCurve F i j x / GreenPoisson.flux F x)
      volume u w := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huw]
  exact (slopeDensity_continuousOn hF i j).mono (fun _ hx => hu.trans_le hx.1)

theorem bandReward_affine {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u ≤ w)
    (eta nominal i j : ℝ) :
    PairArea.bandReward F eta i j u w = PairArea.bandReward F nominal i j u w +
      (eta - nominal) * slopeIntegral F i j u w := by
  unfold PairArea.bandReward slopeIntegral
  simp_rw [curve_affine F eta nominal i j, add_div, mul_div_assoc]
  rw [intervalIntegral.integral_add (PairArea.bandReward_integrable hF hu huw nominal i j)
    ((slopeDensity_intervalIntegrable hF hu huw i j).const_mul (eta - nominal)),
    intervalIntegral.integral_const_mul]

theorem bandValue_affine {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u ≤ w)
    (eta nominal cost i j : ℝ) :
    PairArea.bandValue F eta cost i j u w = PairArea.bandValue F nominal cost i j u w +
      (eta - nominal) * bandSlope F i j u w := by
  unfold PairArea.bandValue bandSlope
  rw [bandReward_affine hF hu huw eta nominal i j]
  ring

theorem bandValue_premium_hasDerivAt {F u w : ℝ} (hF : 1 < F) (hu : 0 < u)
    (huw : u ≤ w) (eta cost i j : ℝ) :
    HasDerivAt (fun b => PairArea.bandValue F b cost i j u w) (bandSlope F i j u w) eta := by
  convert (((hasDerivAt_id eta).sub_const eta).mul_const (bandSlope F i j u w)).const_add
    (PairArea.bandValue F eta cost i j u w) using 1
  · funext b
    exact bandValue_affine hF hu huw b eta cost i j
  · ring

/-- The slope is the occupation mass average of the actual feasible band vector. -/
theorem meanLeverage_eq_bandSlope {F u w : ℝ} (hF : 1 < F) (hu : 0 < u)
    (huw : u < w) (i j : ℝ) :
    BalancedPremium.meanLeverage (PairBandValue.policy hF hu huw) (PairBandValue.levels i j) =
      bandSlope F i j u w := by
  have h := BalancedPremium.gain_affine hF (PairBandValue.levels i j) (fun _ => 0) 0
    (PairBandValue.policy hF hu huw) 0 1
  rw [← PairBandValue.objective_eq_policy_gain hF hu huw,
    ← PairBandValue.objective_eq_policy_gain hF hu huw,
    PairBandValue.objective_eq_bandValue hF hu huw,
    PairBandValue.objective_eq_bandValue hF hu huw,
    bandValue_affine hF hu huw.le 1 0 0 i j] at h
  norm_num at h
  linarith

/-- An actual active optimizer gives this supporting slope without assuming
premium differentiability of the value. -/
theorem bandSlope_supports_value {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hcost : 0 ≤ cost) (hu : 0 < u) (hup : u < PairArea.peak eta i j)
    (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.area F eta i j g = 2 * cost) :
    Premium.IsSupportingSlope
      (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost) eta
      (bandSlope F i j u w) := by
  have huw := hup.trans hpw
  rw [← meanLeverage_eq_bandSlope hF hu huw]
  apply BalancedPremium.optimizer_isSupportingSlope hF _ _ hcost (PairBandValue.policy hF hu huw) eta
  rw [← PairBandValue.objective_eq_policy_gain hF hu huw,
    PairBandValue.objective_eq_of_roots hF heta hij hm hu hup hpw hueq hweq harea,
    ActivePairMeasureValue.value_eq_of_roots hF heta hij hm hu hup hpw hueq hweq harea]

private theorem moving_integral_hasDerivAt {f lower upper : ℝ → ℝ} {b dl du : ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hl : 0 < lower b) (hlu : lower b ≤ upper b)
    (hdl : HasDerivAt lower dl b) (hdu : HasDerivAt upper du b) :
    HasDerivAt (fun t => ∫ x in lower t..upper t, f x)
      (f (upper b) * du - f (lower b) * dl) b := by
  have hp : 0 < upper b := hl.trans_le hlu
  have hi : IntervalIntegrable f volume (lower b) (upper b) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlu]
    exact hc.mono (fun _ hx => hl.trans_le hx.1)
  have hca := hc.continuousAt (isOpen_Ioi.mem_nhds hl)
  have hcb := hc.continuousAt (isOpen_Ioi.mem_nhds hp)
  have hma : StronglyMeasurableAtFilter f (𝓝 (lower b)) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc _ hl
  have hmb : StronglyMeasurableAtFilter f (𝓝 (upper b)) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc _ hp
  have hd := (intervalIntegral.integral_hasFDerivAt hi hma hmb hca hcb).comp_hasDerivAt b
    (hdl.prodMk hdu)
  simpa only [Function.comp_def, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, mul_comm] using hd

theorem reciprocalFlux_continuousOn {F : ℝ} (hF : 1 < F) :
    ContinuousOn (fun x => (GreenPoisson.flux F x)⁻¹) (Ioi 0) := by
  intro x hx
  exact ((GreenPoisson.flux_hasDerivAt hF hx).continuousAt.inv₀
    (GreenPoisson.flux_pos hF hx).ne').continuousWithinAt

theorem duration_moving_hasDerivAt {F b dl du : ℝ} {lower upper : ℝ → ℝ}
    (hF : 1 < F) (hl : 0 < lower b) (hlu : lower b ≤ upper b)
    (hdl : HasDerivAt lower dl b) (hdu : HasDerivAt upper du b) :
    HasDerivAt (fun t => CycleNumerator.duration F (lower t) (upper t))
      ((GreenPoisson.flux F (upper b))⁻¹ * du -
        (GreenPoisson.flux F (lower b))⁻¹ * dl) b :=
  moving_integral_hasDerivAt (reciprocalFlux_continuousOn hF) hl hlu hdl hdu

theorem slopeIntegral_moving_hasDerivAt {F b dl du : ℝ} {lower upper : ℝ → ℝ}
    (hF : 1 < F) (hl : 0 < lower b) (hlu : lower b ≤ upper b)
    (hdl : HasDerivAt lower dl b) (hdu : HasDerivAt upper du b) (i j : ℝ) :
    HasDerivAt (fun t => slopeIntegral F i j (lower t) (upper t))
      (leverageCurve F i j (upper b) / GreenPoisson.flux F (upper b) * du -
        leverageCurve F i j (lower b) / GreenPoisson.flux F (lower b) * dl) b :=
  moving_integral_hasDerivAt (slopeDensity_continuousOn hF i j) hl hlu hdl hdu

theorem bandReward_moving_hasDerivAt {F b dl du : ℝ} {lower upper : ℝ → ℝ}
    (hF : 1 < F) (hl : 0 < lower b) (hlu : lower b < upper b)
    (hdl : HasDerivAt lower dl b) (hdu : HasDerivAt upper du b) (i j : ℝ) :
    HasDerivAt (fun t => PairArea.bandReward F t i j (lower t) (upper t))
      (PairArea.curve F b i j (upper b) / GreenPoisson.flux F (upper b) * du -
        PairArea.curve F b i j (lower b) / GreenPoisson.flux F (lower b) * dl +
        slopeIntegral F i j (lower b) (upper b)) b := by
  have hc : ContinuousOn (fun x => PairArea.curve F b i j x / GreenPoisson.flux F x)
      (Ioi 0) := by
    intro x hx
    exact ((PairArea.curve_continuous hF b i j).continuousAt.div
      (GreenPoisson.flux_hasDerivAt hF hx).continuousAt
      (GreenPoisson.flux_pos hF hx).ne').continuousWithinAt
  have hdR := moving_integral_hasDerivAt hc hl hlu.le hdl hdu
  have hdA := slopeIntegral_moving_hasDerivAt hF hl hlu.le hdl hdu i j
  have hd := hdR.add (((hasDerivAt_id b).sub_const b).mul hdA)
  simp only [id_eq, sub_self, one_mul, zero_mul, add_zero] at hd
  apply hd.congr_of_eventuallyEq
  have hepos : ∀ᶠ t in 𝓝 b, 0 < lower t := hdl.continuousAt.eventually (eventually_gt_nhds hl)
  have heord : ∀ᶠ t in 𝓝 b, lower t < upper t :=
    hdl.continuousAt.tendsto.eventually_lt hdu.continuousAt.tendsto hlu
  filter_upwards [hepos, heord] with t ht htord
  exact bandReward_affine hF ht htord.le t b i j

/-- Endpoint terms cancel at a rooted band. Endpoint differentiability is an
explicit hypothesis; no derivative of a putative optimal level is assumed. -/
theorem bandValue_moving_hasDerivAt {F b cost i j g dl du : ℝ} {lower upper : ℝ → ℝ}
    (hF : 1 < F) (hl : 0 < lower b) (hlu : lower b < upper b)
    (hdl : HasDerivAt lower dl b) (hdu : HasDerivAt upper du b)
    (hleft : PairArea.curve F b i j (lower b) = g)
    (hright : PairArea.curve F b i j (upper b) = g)
    (harea : PairArea.bandArea F b i j (lower b) (upper b) g = 2 * cost) :
    HasDerivAt (fun t => PairArea.bandValue F t cost i j (lower t) (upper t))
      (bandSlope F i j (lower b) (upper b)) b := by
  have hJ := (CycleNumerator.duration_pos hF hl hlu).ne'
  have hd := ((bandReward_moving_hasDerivAt hF hl hlu hdl hdu i j).sub_const (2 * cost)).div
    (duration_moving_hasDerivAt hF hl hlu.le hdl hdu) hJ
  rw [PairArea.bandArea_eq hF hl hlu.le] at harea
  have hB : PairArea.bandReward F b i j (lower b) (upper b) - 2 * cost =
      g * CycleNumerator.duration F (lower b) (upper b) := by linarith
  convert hd using 1
  · rfl
  · rw [hleft, hright, hB]
    unfold bandSlope
    field_simp
    ring

/-- A local family of actual rooted area solutions transfers the derivative
to the full balanced-measure value. The moving-root hypotheses remain explicit. -/
theorem value_hasDerivAt_of_moving_roots {F b cost i j dl du : ℝ}
    {lower upper level : ℝ → ℝ}
    (hF : 1 < F) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hdl : HasDerivAt lower dl b) (hdu : HasDerivAt upper du b)
    (hroots : ∀ᶠ t in 𝓝 b, 0 < t ∧ 0 < lower t ∧
      lower t < PairArea.peak t i j ∧ PairArea.peak t i j < upper t ∧
      PairArea.curve F t i j (lower t) = level t ∧
      PairArea.curve F t i j (upper t) = level t ∧
      PairArea.area F t i j (level t) = 2 * cost) :
    HasDerivAt (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost)
      (bandSlope F i j (lower b) (upper b)) b := by
  obtain ⟨hb, hl, hlp, hpu, hleft, hright, harea⟩ := hroots.self_of_nhds
  have hband : PairArea.bandArea F b i j (lower b) (upper b) (level b) = 2 * cost := by
    rw [← PairArea.area_eq_bandArea_of_roots hF hb hij hm hl hlp hpu hleft hright]
    exact harea
  apply (bandValue_moving_hasDerivAt hF hl (hlp.trans hpu) hdl hdu hleft hright hband).congr_of_eventuallyEq
  filter_upwards [hroots] with t ht
  obtain ⟨ht, hl, hlp, hpu, hleft, hright, harea⟩ := ht
  rw [ActivePairMeasureValue.value_eq_of_roots hF ht hij hm hl hlp hpu hleft hright harea,
    ← PairBandValue.objective_eq_bandValue hF hl (hlp.trans hpu),
    PairBandValue.objective_eq_of_roots hF ht hij hm hl hlp hpu hleft hright harea]

theorem value_hasDerivAt_meanLeverage_of_moving_roots {F b cost i j dl du : ℝ}
    {lower upper level : ℝ → ℝ}
    (hF : 1 < F) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hdl : HasDerivAt lower dl b) (hdu : HasDerivAt upper du b)
    (hroots : ∀ᶠ t in 𝓝 b, 0 < t ∧ 0 < lower t ∧
      lower t < PairArea.peak t i j ∧ PairArea.peak t i j < upper t ∧
      PairArea.curve F t i j (lower t) = level t ∧
      PairArea.curve F t i j (upper t) = level t ∧
      PairArea.area F t i j (level t) = 2 * cost) :
    HasDerivAt (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost)
      (BalancedPremium.meanLeverage (PairBandValue.policy hF
        hroots.self_of_nhds.2.1 (hroots.self_of_nhds.2.2.1.trans hroots.self_of_nhds.2.2.2.1))
        (PairBandValue.levels i j)) b := by
  rw [meanLeverage_eq_bandSlope]
  exact value_hasDerivAt_of_moving_roots hF hij hm hdl hdu hroots

def stateSlope (F eta i j x : ℝ) : ℝ :=
  GammaMeasure.density F x * (j - i) * (eta - (i + j) / 2 * x)

theorem curve_moving_hasDerivAt {F b dx : ℝ} {root : ℝ → ℝ}
    (hF : 1 < F) (hx : 0 < root b) (hdx : HasDerivAt root dx b) (i j : ℝ) :
    HasDerivAt (fun t => PairArea.curve F t i j (root t))
      (stateSlope F b i j (root b) * dx + leverageCurve F i j (root b)) b := by
  have hdG := (PairArea.curve_hasDerivAt hF hx b i j).comp b hdx
  have hdL := (((GreenPoisson.cumulative_hasDerivAt hF (root b)).const_mul
    (j - i)).const_add i).comp b hdx
  have hd := hdG.add (((hasDerivAt_id b).sub_const b).mul hdL)
  simp only [id_eq, sub_self, one_mul, zero_mul, add_zero] at hd
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall (fun t => curve_affine F t b i j (root t))

/-- The derivative of a simple actual curve root, conditional on its given
differentiable parameterization. -/
theorem root_derivative_eq {F b dx dg i j : ℝ} {root level : ℝ → ℝ}
    (hF : 1 < F) (hx : 0 < root b) (hdx : HasDerivAt root dx b)
    (hdg : HasDerivAt level dg b)
    (heq : ∀ᶠ t in 𝓝 b, PairArea.curve F t i j (root t) = level t)
    (hsimple : stateSlope F b i j (root b) ≠ 0) :
    dx = (dg - leverageCurve F i j (root b)) / stateSlope F b i j (root b) := by
  have hd := (curve_moving_hasDerivAt hF hx hdx i j).congr_of_eventuallyEq (heq.mono fun _ h => h.symm)
  have he := hd.unique hdg
  apply (eq_div_iff hsimple).2
  linarith

theorem stateSlope_pos {F eta i j x : ℝ} (hF : 1 < F) (hij : i < j)
    (hm : 0 < (i + j) / 2) (hx : 0 < x) (hxp : x < PairArea.peak eta i j) :
    0 < stateSlope F eta i j x := by
  unfold stateSlope
  apply mul_pos (mul_pos (GammaMeasure.density_pos hF hx) (sub_pos.mpr hij))
  exact sub_pos.mpr (by simpa only [mul_comm] using (lt_div_iff₀ hm).mp hxp)

theorem stateSlope_neg {F eta i j x : ℝ} (hF : 1 < F) (hij : i < j)
    (hm : 0 < (i + j) / 2) (hx : 0 < x) (hpx : PairArea.peak eta i j < x) :
    stateSlope F eta i j x < 0 := by
  unfold stateSlope
  apply mul_neg_of_pos_of_neg (mul_pos (GammaMeasure.density_pos hF hx) (sub_pos.mpr hij))
  exact sub_neg.mpr (by simpa only [mul_comm] using (div_lt_iff₀ hm).mp hpx)

theorem bandSlope_moving_hasDerivAt {F b dl du : ℝ} {lower upper : ℝ → ℝ}
    (hF : 1 < F) (hl : 0 < lower b) (hlu : lower b < upper b)
    (hdl : HasDerivAt lower dl b) (hdu : HasDerivAt upper du b) (i j : ℝ) :
    HasDerivAt (fun t => bandSlope F i j (lower t) (upper t))
      (((leverageCurve F i j (upper b) - bandSlope F i j (lower b) (upper b)) /
          GreenPoisson.flux F (upper b) * du -
        (leverageCurve F i j (lower b) - bandSlope F i j (lower b) (upper b)) /
          GreenPoisson.flux F (lower b) * dl) / CycleNumerator.duration F (lower b) (upper b)) b := by
  have hJ := (CycleNumerator.duration_pos hF hl hlu).ne'
  have hd := (slopeIntegral_moving_hasDerivAt hF hl hlu.le hdl hdu i j).div
    (duration_moving_hasDerivAt hF hl hlu.le hdl hdu) hJ
  convert hd using 1
  · rfl
  · unfold bandSlope
    field_simp
    ring

def curvature (F eta i j u w : ℝ) : ℝ :=
  (((bandSlope F i j u w - leverageCurve F i j u) ^ 2 /
      (GreenPoisson.flux F u * stateSlope F eta i j u)) -
    ((leverageCurve F i j w - bandSlope F i j u w) ^ 2 /
      (GreenPoisson.flux F w * stateSlope F eta i j w))) /
    CycleNumerator.duration F u w

/-- Differentiating the actual weighted slope gives the two boundary terms
in the curvature formula once the simple-root derivative equations hold. -/
theorem bandSlope_hasDerivAt_curvature {F b dl du i j : ℝ} {lower upper : ℝ → ℝ}
    (hF : 1 < F) (hl : 0 < lower b) (hlu : lower b < upper b)
    (hdl : HasDerivAt lower dl b) (hdu : HasDerivAt upper du b)
    (hdl_eq : dl = (bandSlope F i j (lower b) (upper b) - leverageCurve F i j (lower b)) /
      stateSlope F b i j (lower b))
    (hdu_eq : du = (bandSlope F i j (lower b) (upper b) - leverageCurve F i j (upper b)) /
      stateSlope F b i j (upper b)) :
    HasDerivAt (fun t => bandSlope F i j (lower t) (upper t))
      (curvature F b i j (lower b) (upper b)) b := by
  convert bandSlope_moving_hasDerivAt hF hl hlu hdl hdu i j using 1
  rw [hdl_eq, hdu_eq]
  unfold curvature
  ring

theorem leverageCurve_hasDerivAt {F : ℝ} (hF : 1 < F) (i j x : ℝ) :
    HasDerivAt (leverageCurve F i j) ((j - i) * GammaMeasure.density F x) x :=
  ((GreenPoisson.cumulative_hasDerivAt hF x).const_mul (j - i)).const_add i

theorem leverageCurve_strictMonoOn {F i j : ℝ} (hF : 1 < F) (hij : i < j) :
    StrictMonoOn (leverageCurve F i j) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (leverageCurve_continuous hF i j).continuousOn
  intro x hx
  rw [interior_Ioi] at hx
  rw [(leverageCurve_hasDerivAt hF i j x).deriv]
  exact mul_pos (sub_pos.mpr hij) (GammaMeasure.density_pos hF hx)

/-- A nondegenerate band average lies strictly between its endpoint slopes. -/
theorem bandSlope_between {F i j u w : ℝ} (hF : 1 < F) (hij : i < j)
    (hu : 0 < u) (huw : u < w) :
    leverageCurve F i j u < bandSlope F i j u w ∧
      bandSlope F i j u w < leverageCurve F i j w := by
  have hJ := CycleNumerator.duration_pos hF hu huw
  have hw := hu.trans huw
  have hmono := leverageCurve_strictMonoOn hF hij
  have hsub : Icc u w ⊆ Ioi 0 := fun _ hx => hu.trans_le hx.1
  have hq := (reciprocalFlux_continuousOn hF).mono hsub
  have hs := (slopeDensity_continuousOn hF i j).mono hsub
  have hleft : leverageCurve F i j u * CycleNumerator.duration F u w <
      slopeIntegral F i j u w := by
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt huw
      (hq.const_mul (leverageCurve F i j u)) hs
      (fun x hx => by
        rw [← div_eq_mul_inv]
        exact (div_le_div_iff_of_pos_right (GreenPoisson.flux_pos hF (hu.trans hx.1))).2
          (hmono.monotoneOn hu (hu.trans hx.1) hx.1.le))
      ⟨w, ⟨huw.le, le_rfl⟩, by
        rw [← div_eq_mul_inv]
        exact (div_lt_div_iff_of_pos_right (GreenPoisson.flux_pos hF hw)).2
          (hmono hu hw huw)⟩
    simpa only [intervalIntegral.integral_const_mul, slopeIntegral,
      CycleNumerator.duration, GreenPoisson.flux] using h
  have hright : slopeIntegral F i j u w <
      leverageCurve F i j w * CycleNumerator.duration F u w := by
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt huw
      hs (hq.const_mul (leverageCurve F i j w))
      (fun x hx => by
        rw [← div_eq_mul_inv]
        exact (div_le_div_iff_of_pos_right (GreenPoisson.flux_pos hF (hu.trans hx.1))).2
          (hmono.monotoneOn (hu.trans hx.1) hw hx.2))
      ⟨u, ⟨le_rfl, huw.le⟩, by
        rw [← div_eq_mul_inv]
        exact (div_lt_div_iff_of_pos_right (GreenPoisson.flux_pos hF hu)).2
          (hmono hu hw huw)⟩
    simpa only [intervalIntegral.integral_const_mul, slopeIntegral,
      CycleNumerator.duration, GreenPoisson.flux] using h
  exact ⟨(lt_div_iff₀ hJ).2 hleft, (div_lt_iff₀ hJ).2 hright⟩

theorem curvature_pos {F eta i j u w : ℝ} (hF : 1 < F) (hij : i < j)
    (hm : 0 < (i + j) / 2) (hu : 0 < u)
    (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w) :
    0 < curvature F eta i j u w := by
  have huw := hup.trans hpw
  have hs := bandSlope_between hF hij hu huw
  have hleft : 0 < (bandSlope F i j u w - leverageCurve F i j u) ^ 2 /
      (GreenPoisson.flux F u * stateSlope F eta i j u) :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hs.1))
      (mul_pos (GreenPoisson.flux_pos hF hu) (stateSlope_pos hF hij hm hu hup))
  have hright : (leverageCurve F i j w - bandSlope F i j u w) ^ 2 /
      (GreenPoisson.flux F w * stateSlope F eta i j w) < 0 :=
    div_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hs.2))
      (mul_neg_of_pos_of_neg (GreenPoisson.flux_pos hF (hu.trans huw))
        (stateSlope_neg hF hij hm (hu.trans huw) hpw))
  exact div_pos (sub_pos.mpr (hright.trans hleft)) (CycleNumerator.duration_pos hF hu huw)

/-- Conditional second derivative of the actual full two-label measure value.
The input is a differentiable local parameterization of both roots satisfying
the actual area equation, not an assumed derivative or curvature of the value. -/
theorem value_second_hasDerivAt_of_moving_roots {F b cost i j : ℝ}
    {lower upper level : ℝ → ℝ}
    (hF : 1 < F) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hdiff : ∀ᶠ t in 𝓝 b, DifferentiableAt ℝ lower t ∧ DifferentiableAt ℝ upper t)
    (hroots : ∀ᶠ t in 𝓝 b, 0 < t ∧ 0 < lower t ∧
      lower t < PairArea.peak t i j ∧ PairArea.peak t i j < upper t ∧
      PairArea.curve F t i j (lower t) = level t ∧
      PairArea.curve F t i j (upper t) = level t ∧
      PairArea.area F t i j (level t) = 2 * cost) :
    HasDerivAt (deriv (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost))
      (curvature F b i j (lower b) (upper b)) b ∧
      0 < curvature F b i j (lower b) (upper b) := by
  obtain ⟨hb, hl, hlp, hpu, hleft, hright, harea⟩ := hroots.self_of_nhds
  have hlu := hlp.trans hpu
  have hdl := hdiff.self_of_nhds.1.hasDerivAt
  have hdu := hdiff.self_of_nhds.2.hasDerivAt
  have hdv := value_hasDerivAt_of_moving_roots hF hij hm hdl hdu hroots
  have hdg : HasDerivAt level (bandSlope F i j (lower b) (upper b)) b := by
    apply hdv.congr_of_eventuallyEq
    filter_upwards [hroots] with t ht
    obtain ⟨ht, hl, hlp, hpu, hleft, hright, harea⟩ := ht
    exact (ActivePairMeasureValue.value_eq_of_roots hF ht hij hm hl hlp hpu hleft hright harea).symm
  have hdl_eq := root_derivative_eq hF hl hdl hdg
    (hroots.mono fun _ h => h.2.2.2.2.1) (stateSlope_pos hF hij hm hl hlp).ne'
  have hdu_eq := root_derivative_eq hF (hl.trans hlu) hdu hdg
    (hroots.mono fun _ h => h.2.2.2.2.2.1) (stateSlope_neg hF hij hm (hl.trans hlu) hpu).ne
  refine ⟨?_, curvature_pos hF hij hm hl hlp hpu⟩
  apply (bandSlope_hasDerivAt_curvature hF hl hlu hdl hdu hdl_eq hdu_eq).congr_of_eventuallyEq
  filter_upwards [hdiff, hroots.eventually_nhds] with t hdt hrt
  exact (value_hasDerivAt_of_moving_roots hF hij hm hdt.1.hasDerivAt hdt.2.hasDerivAt hrt).deriv

/-- Physical premium is `b`, normalized premium is `b / theta`, and
normalized switching cost is `kappa * cost / theta`. The two scaling
factors cancel in the first premium derivative. -/
theorem physical_value_hasDerivAt_of_normalized {F theta kappa cost b slope i j : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hcost : 0 ≤ cost)
    (hd : HasDerivAt
      (BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) (kappa * cost / theta))
      slope (b / theta)) :
    HasDerivAt (PhysicalValue.value F theta kappa 1 (PairBandValue.levels i j) (fun _ => 0) cost)
      slope b := by
  have hd' := (hd.comp b ((hasDerivAt_id b).div_const theta)).const_mul theta
  have heq : (fun x => theta * BalancedPremium.value F 1 (PairBandValue.levels i j)
      (fun _ => 0) (kappa * cost / theta) (x / theta)) =
      PhysicalValue.value F theta kappa 1 (PairBandValue.levels i j) (fun _ => 0) cost := by
    funext x
    simpa only [zero_div] using (PhysicalValue.value_eq_normalized hF hθ hκ
      (PairBandValue.levels i j) (fun _ => 0) hcost x).symm
  convert hd' using 1
  · exact heq.symm
  · field_simp

end Switching.PairPremiumDerivative
end
