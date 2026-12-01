import Switching.PairArea
import Switching.ThetaDerivative
import Switching.GammaTailRatio
import Switching.GeneratorIntegrability
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Explicit biases for an active pair

The entrance and tail Poisson slopes are glued at the two actual area roots.
Their primitives are genuine C1 functions, including at the switching states.
The strip and generator inequalities below are analytic certificates. Applying
them to a compact-balanced measure requires the separate smooth-test extension;
no generalized balance identity or stochastic verification is assumed here.
-/

noncomputable section
namespace Switching.ActivePairBias
open Set MeasureTheory Filter
open scoped Topology

def entranceSlope (F eta j g x : ℝ) : ℝ :=
  (g - PairCost.meanReward eta j) * ThetaKernel.theta F x - j ^ 2 / 2

def tailSlope (F eta i g x : ℝ) : ℝ :=
  -(g - PairCost.meanReward eta i) * GreenPoisson.downwardDensity F x - i ^ 2 / 2

def slope (F eta i j g r x : ℝ) : ℝ :=
  if x ≤ r then entranceSlope F eta j g x else tailSlope F eta i g x

def primitive (F eta i j g r x : ℝ) : ℝ :=
  ∫ y in 0..x, slope F eta i j g r y

def lowerBias (F eta cost i j g u x : ℝ) : ℝ :=
  -cost + primitive F eta i j g u x

def upperBias (F eta i j g w x : ℝ) : ℝ := primitive F eta i j g w x

def difference (F eta cost i j g u w x : ℝ) : ℝ :=
  upperBias F eta i j g w x - lowerBias F eta cost i j g u x

theorem entranceSlope_hasDerivAt {F : ℝ} (hF : 1 < F) (eta j g x : ℝ) :
    HasDerivAt (entranceSlope F eta j g)
      ((g - PairCost.meanReward eta j) * ThetaDerivative.thetaPrime F x) x :=
  ((ThetaDerivative.theta_hasDerivAt hF x).const_mul _).sub_const _

theorem entranceSlope_contDiff_one {F : ℝ} (hF : 1 < F) (eta j g : ℝ) :
    ContDiff ℝ 1 (entranceSlope F eta j g) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (entranceSlope_hasDerivAt hF eta j g x).differentiableAt, ?_⟩
  have heq : deriv (entranceSlope F eta j g) = fun x =>
      (g - PairCost.meanReward eta j) * ThetaDerivative.thetaPrime F x :=
    funext fun x => (entranceSlope_hasDerivAt hF eta j g x).deriv
  rw [heq]
  exact continuous_const.mul (ThetaDerivative.thetaPrime_continuous hF)

theorem downwardDensity_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    HasDerivAt (GreenPoisson.downwardDensity F)
      (F / x * (-1 - (1 - x) * GreenPoisson.downwardDensity F x)) x := by
  have hd := ((GreenPoisson.cumulative_hasDerivAt hF x).const_sub 1).div
    (GreenPoisson.flux_hasDerivAt hF hx) (GreenPoisson.flux_pos hF hx).ne'
  convert hd using 1
  · rfl
  · unfold GreenPoisson.downwardDensity
    have hq : GreenPoisson.flux F x = x * GammaMeasure.density F x / F := rfl
    rw [hq]
    field_simp [(GammaMeasure.density_pos hF hx).ne', hx.ne',
      (ThetaKernel.parameter_pos hF).ne']

theorem tailSlope_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i g : ℝ) :
    HasDerivAt (tailSlope F eta i g)
      (-(g - PairCost.meanReward eta i) *
        (F / x * (-1 - (1 - x) * GreenPoisson.downwardDensity F x))) x :=
  ((downwardDensity_hasDerivAt hF hx).const_mul _).sub_const _

theorem tailSlope_contDiffOn_one {F : ℝ} (hF : 1 < F) (eta i g : ℝ) :
    ContDiffOn ℝ 1 (tailSlope F eta i g) (Ioi 0) := by
  intro x hx
  have hP : ContDiff ℝ 1 (GreenPoisson.cumulative F) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun y => (GreenPoisson.cumulative_hasDerivAt hF y).differentiableAt, ?_⟩
    have hd : deriv (GreenPoisson.cumulative F) = GammaMeasure.density F :=
      funext (fun y => (GreenPoisson.cumulative_hasDerivAt hF y).deriv)
    rw [hd]
    exact GammaMeasure.density_continuous hF
  exact ((contDiffAt_const.mul ((contDiffAt_const.sub hP.contDiffAt).div
    (GammaStationarity.flux_contDiffAt F hx) (GreenPoisson.flux_pos hF hx).ne')).sub
      contDiffAt_const).contDiffWithinAt

/-- The Poisson slopes meet precisely at a level-set root of the pair curve. -/
theorem slope_sub_eq {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta i j g : ℝ) :
    entranceSlope F eta j g x - tailSlope F eta i g x =
      (g - PairArea.curve F eta i j x) / GreenPoisson.flux F x := by
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  have htheta := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at htheta
  rw [entranceSlope, tailSlope, ← htheta]
  unfold GreenPoisson.downwardDensity PairArea.curve PairCost.pairCurve PairCost.meanReward
  change (g - (eta * j - j ^ 2 / 2)) * (GreenPoisson.cumulative F x / GreenPoisson.flux F x) -
    j ^ 2 / 2 - (-(g - (eta * i - i ^ 2 / 2)) *
      ((1 - GreenPoisson.cumulative F x) / GreenPoisson.flux F x) - i ^ 2 / 2) =
    (g - (eta * i - i ^ 2 / 2 + (j - i) *
      ((eta - (i + j) / 2) * GreenPoisson.cumulative F x +
        (i + j) / 2 * GreenPoisson.flux F x))) / GreenPoisson.flux F x
  field_simp
  ring

theorem slopes_match {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) :
    entranceSlope F eta j g r = tailSlope F eta i g r := by
  have h := slope_sub_eq hF hr eta i j g
  rw [hroot, sub_self, zero_div] at h
  exact sub_eq_zero.mp h

theorem slope_continuous {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) : Continuous (slope F eta i j g r) := by
  apply continuous_if
  · intro x hx
    have hx' : x = r := by simpa only [show {x : ℝ | x ≤ r} = Iic r from rfl,
      frontier_Iic, mem_singleton_iff] using hx
    subst x
    exact slopes_match hF hr hroot
  · exact (entranceSlope_contDiff_one hF eta j g).continuous.continuousOn
  · have hc := (tailSlope_contDiffOn_one hF eta i g).continuousOn
    apply hc.mono
    simpa only [show {x : ℝ | ¬x ≤ r} = Ioi r from by ext x; simp,
      closure_Ioi] using (show Ici r ⊆ Ioi (0 : ℝ) from fun x hx => hr.trans_le hx)

theorem primitive_hasDerivAt {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) (x : ℝ) :
    HasDerivAt (primitive F eta i j g r) (slope F eta i j g r x) x :=
  ((slope_continuous hF hr hroot).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem primitive_deriv {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) :
    deriv (primitive F eta i j g r) = slope F eta i j g r :=
  funext (fun x => (primitive_hasDerivAt hF hr hroot x).deriv)

theorem primitive_C1 {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) : ContDiff ℝ 1 (primitive F eta i j g r) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (primitive_hasDerivAt hF hr hroot x).differentiableAt, ?_⟩
  rw [primitive_deriv hF hr hroot]
  exact slope_continuous hF hr hroot

theorem entranceSlope_hasDerivAt_pos {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta j g : ℝ) : HasDerivAt (entranceSlope F eta j g)
      ((g - PairCost.meanReward eta j) * GeneratorIdentity.thetaSlope F x) x :=
  ((GeneratorIdentity.theta_hasDerivAt hF hx).const_mul _).sub_const _

theorem primitive_second_hasDerivAt_of_lt {F eta i j g r x : ℝ}
    (hF : 1 < F) (hr : 0 < r) (hroot : PairArea.curve F eta i j r = g)
    (hx : 0 < x) (hxr : x < r) : HasDerivAt (deriv (primitive F eta i j g r))
      ((g - PairCost.meanReward eta j) * GeneratorIdentity.thetaSlope F x) x := by
  rw [primitive_deriv hF hr hroot]
  apply (entranceSlope_hasDerivAt_pos hF hx eta j g).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hxr] with y hy
  simp only [slope, ite_eq_left hy.le]

theorem primitive_second_hasDerivAt_of_gt {F eta i j g r x : ℝ}
    (hF : 1 < F) (hr : 0 < r) (hroot : PairArea.curve F eta i j r = g)
    (hrx : r < x) : HasDerivAt (deriv (primitive F eta i j g r))
      (-(g - PairCost.meanReward eta i) *
        (F / x * (-1 - (1 - x) * GreenPoisson.downwardDensity F x))) x := by
  rw [primitive_deriv hF hr hroot]
  apply (tailSlope_hasDerivAt hF (hr.trans hrx) eta i g).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hrx] with y hy
  simp only [slope, ite_eq_right (not_le.mpr hy)]

theorem generator_primitive_of_lt {F eta i j g r x : ℝ}
    (hF : 1 < F) (hr : 0 < r) (hroot : PairArea.curve F eta i j r = g)
    (hx : 0 < x) (hxr : x < r) :
    GeneratorIdentity.generator F (primitive F eta i j g r) x =
      g - GeneratorIdentity.reward eta j x := by
  unfold GeneratorIdentity.generator
  rw [(primitive_second_hasDerivAt_of_lt hF hr hroot hx hxr).deriv,
    primitive_deriv hF hr hroot]
  simp only [slope, ite_eq_left hxr.le, entranceSlope, GeneratorIdentity.thetaSlope,
    PairCost.meanReward, GeneratorIdentity.reward]
  field_simp [hx.ne', (ThetaKernel.parameter_pos hF).ne']
  ring

theorem generator_primitive_of_gt {F eta i j g r x : ℝ}
    (hF : 1 < F) (hr : 0 < r) (hroot : PairArea.curve F eta i j r = g)
    (hrx : r < x) : GeneratorIdentity.generator F (primitive F eta i j g r) x =
      g - GeneratorIdentity.reward eta i x := by
  unfold GeneratorIdentity.generator
  rw [(primitive_second_hasDerivAt_of_gt hF hr hroot hrx).deriv,
    primitive_deriv hF hr hroot]
  simp only [slope, ite_eq_right (not_le.mpr hrx), tailSlope,
    PairCost.meanReward, GeneratorIdentity.reward]
  field_simp [(hr.trans hrx).ne', (ThetaKernel.parameter_pos hF).ne']
  ring

theorem lowerBias_C1 {F eta i j g u : ℝ} (hF : 1 < F) (hu : 0 < u)
    (hroot : PairArea.curve F eta i j u = g) (cost : ℝ) :
    ContDiff ℝ 1 (lowerBias F eta cost i j g u) :=
  contDiff_const.add (primitive_C1 hF hu hroot)

theorem upperBias_C1 {F eta i j g w : ℝ} (hF : 1 < F) (hw : 0 < w)
    (hroot : PairArea.curve F eta i j w = g) : ContDiff ℝ 1 (upperBias F eta i j g w) :=
  primitive_C1 hF hw hroot

theorem lowerBias_hasDerivAt {F eta i j g u : ℝ} (hF : 1 < F) (hu : 0 < u)
    (hroot : PairArea.curve F eta i j u = g) (cost x : ℝ) :
    HasDerivAt (lowerBias F eta cost i j g u) (slope F eta i j g u x) x :=
  (primitive_hasDerivAt hF hu hroot x).const_add (-cost)

theorem upperBias_hasDerivAt {F eta i j g w : ℝ} (hF : 1 < F) (hw : 0 < w)
    (hroot : PairArea.curve F eta i j w = g) (x : ℝ) :
    HasDerivAt (upperBias F eta i j g w) (slope F eta i j g w x) x :=
  primitive_hasDerivAt hF hw hroot x

theorem difference_hasDerivAt {F eta i j g u w : ℝ}
    (hF : 1 < F) (hu : 0 < u) (hw : 0 < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (cost x : ℝ) : HasDerivAt (difference F eta cost i j g u w)
      (slope F eta i j g w x - slope F eta i j g u x) x :=
  (upperBias_hasDerivAt hF hw hweq x).sub (lowerBias_hasDerivAt hF hu hueq cost x)

theorem difference_eq_cost_of_le {F eta cost i j g u w x : ℝ}
    (hu : 0 < u) (huw : u ≤ w) (hxu : x ≤ u) : difference F eta cost i j g u w x = cost := by
  have heq : primitive F eta i j g w x = primitive F eta i j g u x := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hyu : y ≤ u := hy.2.trans (max_le hu.le hxu)
    simp only [slope, ite_eq_left hyu, ite_eq_left (hyu.trans huw)]
  unfold difference upperBias lowerBias
  rw [heq]
  ring

/-- Smooth fit is actual equality of the two derivatives at either root. -/
theorem endpoint_smooth_fit {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) :
    deriv (primitive F eta i j g r) r = entranceSlope F eta j g r ∧
    deriv (primitive F eta i j g r) r = tailSlope F eta i g r := by
  rw [primitive_deriv hF hr hroot]
  simp only [slope, ite_eq_left le_rfl]
  exact ⟨trivial, slopes_match hF hr hroot⟩

theorem slope_eq_tail_of_ge {F eta i j g r x : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) (hrx : r ≤ x) :
    slope F eta i j g r x = tailSlope F eta i g x := by
  rcases hrx.eq_or_lt with rfl | hrx
  · simpa only [slope, ite_eq_left le_rfl] using slopes_match hF hr hroot
  · simp only [slope, ite_eq_right (not_le.mpr hrx)]

theorem slope_difference_on_band {F eta i j g u w x : ℝ}
    (hF : 1 < F) (hu : 0 < u) (hueq : PairArea.curve F eta i j u = g)
    (hux : u ≤ x) (hxw : x ≤ w) :
    slope F eta i j g w x - slope F eta i j g u x =
      (g - PairArea.curve F eta i j x) / GreenPoisson.flux F x := by
  rw [slope_eq_tail_of_ge hF hu hueq hux]
  simp only [slope, ite_eq_left hxw]
  exact slope_sub_eq hF (hu.trans_le hux) eta i j g

theorem integral_slope_difference {F eta i j g u w : ℝ}
    (hF : 1 < F) (hu : 0 < u) (hw : 0 < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (cost a b : ℝ) :
    (∫ x in a..b, slope F eta i j g w x - slope F eta i j g u x) =
      difference F eta cost i j g u w b - difference F eta cost i j g u w a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => difference_hasDerivAt hF hu hw hueq hweq cost x)
    (((slope_continuous hF hw hweq).sub (slope_continuous hF hu hueq)).intervalIntegrable a b)

theorem difference_right_endpoint {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.bandArea F eta i j u w g = 2 * cost) :
    difference F eta cost i j g u w w = -cost := by
  have h := integral_slope_difference hF hu (hu.trans huw) hueq hweq cost u w
  have hi : (∫ x in u..w, slope F eta i j g w x - slope F eta i j g u x) =
      -PairArea.bandArea F eta i j u w g := by
    unfold PairArea.bandArea
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le huw.le] at hx
    dsimp only
    rw [slope_difference_on_band hF hu hueq hx.1 hx.2]
    ring
  rw [hi, harea, difference_eq_cost_of_le hu huw.le le_rfl] at h
  linarith

theorem difference_eq_right_endpoint_of_ge {F eta cost i j g u w x : ℝ}
    (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (hwx : w ≤ x) :
    difference F eta cost i j g u w x = difference F eta cost i j g u w w := by
  have h := integral_slope_difference hF hu (hu.trans huw) hueq hweq cost w x
  have hz : (∫ y in w..x, slope F eta i j g w y - slope F eta i j g u y) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply Eventually.of_forall
    intro y hy
    have hwy : w ≤ y := (min_eq_left hwx ▸ hy.1).le
    rw [slope_eq_tail_of_ge hF (hu.trans huw) hweq hwy,
      slope_eq_tail_of_ge hF hu hueq (huw.le.trans hwy), sub_self]
  rw [hz] at h
  exact sub_eq_zero.mp h.symm

theorem curve_ge_on_band {F eta i j g u w x : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (hux : u ≤ x) (hxw : x ≤ w) : g ≤ PairArea.curve F eta i j x := by
  rcases hux.eq_or_lt with rfl | hux
  · exact hueq.ge
  rcases hxw.eq_or_lt with rfl | hxw
  · exact hweq.ge
  have hs := PairArea.superlevel_eq_of_roots hF heta hij hm hu hup hpw hueq hweq
  have hxmem : x ∈ {x : ℝ | 0 < x ∧ g < PairArea.curve F eta i j x} := by
    rw [hs]
    exact ⟨hux, hxw⟩
  exact hxmem.2.le

theorem difference_antitone {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g) :
    Antitone (difference F eta cost i j g u w) := by
  have huw := hup.trans hpw
  apply antitone_of_hasDerivAt_nonpos (fun x =>
    difference_hasDerivAt hF hu (hu.trans huw) hueq hweq cost x)
  intro x
  change slope F eta i j g w x - slope F eta i j g u x ≤ 0
  by_cases hxu : x ≤ u
  · simp only [slope, ite_eq_left hxu, ite_eq_left (hxu.trans huw.le), sub_self,
      le_refl]
  by_cases hxw : x ≤ w
  · rw [slope_difference_on_band hF hu hueq (le_of_not_ge hxu) hxw]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (curve_ge_on_band hF heta hij hm hu hup hpw hueq hweq
        (le_of_not_ge hxu) hxw)) (GreenPoisson.flux_pos hF (hu.trans (lt_of_not_ge hxu))).le
  · simp only [slope, ite_eq_right hxu, ite_eq_right hxw, sub_self, le_refl]

/-- The actual primitives obey the common switching strip at every real state. -/
theorem difference_mem_strip {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.bandArea F eta i j u w g = 2 * cost) (x : ℝ) :
    -cost ≤ difference F eta cost i j g u w x ∧ difference F eta cost i j g u w x ≤ cost := by
  have huw := hup.trans hpw
  have hant := difference_antitone hF heta hij hm hu hup hpw hueq hweq (cost := cost)
  have hleft := difference_eq_cost_of_le (F := F) (eta := eta) (cost := cost)
    (i := i) (j := j) (g := g) hu huw.le le_rfl
  have hright := difference_right_endpoint hF hu huw hueq hweq harea
  constructor
  · by_cases hwx : w ≤ x
    · rw [difference_eq_right_endpoint_of_ge hF hu huw hueq hweq hwx, hright]
    · simpa only [hright] using hant (le_of_not_ge hwx)
  · by_cases hxu : x ≤ u
    · rw [difference_eq_cost_of_le hu huw.le hxu]
    · simpa only [hleft] using hant (le_of_not_ge hxu)

theorem reward_le_above_of_le_peak {eta i j x : ℝ} (hij : i ≤ j)
    (hm : 0 < (i + j) / 2) (hx : x ≤ PairArea.peak eta i j) :
    GeneratorIdentity.reward eta i x ≤ GeneratorIdentity.reward eta j x := by
  have hb := (le_div_iff₀ hm).mp hx
  have he : GeneratorIdentity.reward eta j x - GeneratorIdentity.reward eta i x =
      (j - i) * (eta - (i + j) / 2 * x) := by unfold GeneratorIdentity.reward; ring
  have hp := mul_nonneg (sub_nonneg.mpr hij) (show 0 ≤ eta - (i + j) / 2 * x by nlinarith)
  linarith

theorem reward_le_below_of_peak_le {eta i j x : ℝ} (hij : i ≤ j)
    (hm : 0 < (i + j) / 2) (hx : PairArea.peak eta i j ≤ x) :
    GeneratorIdentity.reward eta j x ≤ GeneratorIdentity.reward eta i x := by
  have hb := (div_le_iff₀ hm).mp hx
  have he : GeneratorIdentity.reward eta j x - GeneratorIdentity.reward eta i x =
      (j - i) * (eta - (i + j) / 2 * x) := by unfold GeneratorIdentity.reward; ring
  have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hij)
    (show eta - (i + j) / 2 * x ≤ 0 by nlinarith)
  linarith

theorem generator_lowerBias (F eta cost i j g u x : ℝ) :
    GeneratorIdentity.generator F (lowerBias F eta cost i j g u) x =
      GeneratorIdentity.generator F (primitive F eta i j g u) x := by
  exact GeneratorIntegrability.generator_const_add F (primitive F eta i j g u) (-cost) x

/-- The lower-label generator inequality uses the reward crossing below `u`. -/
theorem generator_lowerBias_le {F eta cost i j g u x : ℝ}
    (hF : 1 < F) (hij : i ≤ j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u ≤ PairArea.peak eta i j)
    (hueq : PairArea.curve F eta i j u = g) (hx : 0 < x) (hne : x ≠ u) :
    GeneratorIdentity.generator F (lowerBias F eta cost i j g u) x +
      GeneratorIdentity.reward eta i x ≤ g := by
  rw [generator_lowerBias]
  rcases lt_or_gt_of_ne hne with hxu | hux
  · rw [generator_primitive_of_lt hF hu hueq hx hxu]
    linarith [reward_le_above_of_le_peak hij hm (hxu.le.trans hup)]
  · rw [generator_primitive_of_gt hF hu hueq hux]
    linarith

/-- The upper-label generator inequality uses the reward crossing above `w`. -/
theorem generator_upperBias_le {F eta i j g w x : ℝ}
    (hF : 1 < F) (hij : i ≤ j) (hm : 0 < (i + j) / 2)
    (hw : 0 < w) (hpw : PairArea.peak eta i j ≤ w)
    (hweq : PairArea.curve F eta i j w = g) (hx : 0 < x) (hne : x ≠ w) :
    GeneratorIdentity.generator F (upperBias F eta i j g w) x +
      GeneratorIdentity.reward eta j x ≤ g := by
  change GeneratorIdentity.generator F (primitive F eta i j g w) x + _ ≤ g
  rcases lt_or_gt_of_ne hne with hxw | hwx
  · rw [generator_primitive_of_lt hF hw hweq hx hxw]
    linarith
  · rw [generator_primitive_of_gt hF hw hweq hwx]
    linarith [reward_le_below_of_peak_le hij hm (hpw.trans hwx.le)]

theorem generator_lowerBias_le_ae {μ : Measure ℝ} {F eta cost i j g u : ℝ}
    (hF : 1 < F) (hij : i ≤ j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u ≤ PairArea.peak eta i j)
    (hueq : PairArea.curve F eta i j u = g) (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, GeneratorIdentity.generator F (lowerBias F eta cost i j g u) x +
      GeneratorIdentity.reward eta i x ≤ g := by
  apply hμ.ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    (volume.restrict (Ioi (0 : ℝ))).ae_ne u] with x hx hne
  exact generator_lowerBias_le hF hij hm hu hup hueq hx hne

theorem generator_upperBias_le_ae {μ : Measure ℝ} {F eta i j g w : ℝ}
    (hF : 1 < F) (hij : i ≤ j) (hm : 0 < (i + j) / 2)
    (hw : 0 < w) (hpw : PairArea.peak eta i j ≤ w)
    (hweq : PairArea.curve F eta i j w = g) (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, GeneratorIdentity.generator F (upperBias F eta i j g w) x +
      GeneratorIdentity.reward eta j x ≤ g := by
  apply hμ.ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    (volume.restrict (Ioi (0 : ℝ))).ae_ne w] with x hx hne
  exact generator_upperBias_le hF hij hm hw hpw hweq hx hne

theorem primitive_twice_differentiable_ae {μ : Measure ℝ} {F eta i j g r : ℝ}
    (hF : 1 < F) (hr : 0 < r) (hroot : PairArea.curve F eta i j r = g)
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (primitive F eta i j g r)) x := by
  apply hμ.ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    (volume.restrict (Ioi (0 : ℝ))).ae_ne r] with x hx hne
  rcases lt_or_gt_of_ne hne with hxr | hrx
  · exact (primitive_second_hasDerivAt_of_lt hF hr hroot hx hxr).differentiableAt
  · exact (primitive_second_hasDerivAt_of_gt hF hr hroot hrx).differentiableAt

theorem generator_primitive_eq_branches_ae {μ : Measure ℝ} {F eta i j g r : ℝ}
    (hF : 1 < F) (hr : 0 < r) (hroot : PairArea.curve F eta i j r = g)
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    (fun x => GeneratorIdentity.generator F (primitive F eta i j g r) x) =ᵐ[μ]
      (fun x => if x < r then g - GeneratorIdentity.reward eta j x
        else g - GeneratorIdentity.reward eta i x) := by
  apply hμ.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    (volume.restrict (Ioi (0 : ℝ))).ae_ne r] with x hx hne
  rcases lt_or_gt_of_ne hne with hxr | hrx
  · rw [ite_eq_left hxr]
    exact generator_primitive_of_lt hF hr hroot hx hxr
  · rw [ite_eq_right (not_lt.mpr hrx.le)]
    exact generator_primitive_of_gt hF hr hroot hrx

theorem generator_primitive_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g)
    (hid : Integrable (fun x : ℝ => x) μ) (hμ : μ ≪ volume.restrict (Ioi 0)) :
    Integrable (fun x => GeneratorIdentity.generator F (primitive F eta i j g r) x) μ := by
  have hj : Integrable (fun x => g - GeneratorIdentity.reward eta j x) μ :=
    (integrable_const g).sub (GeneratorIntegrability.reward_integrable hid eta j)
  have hi : Integrable (fun x => g - GeneratorIdentity.reward eta i x) μ :=
    (integrable_const g).sub (GeneratorIntegrability.reward_integrable hid eta i)
  exact (Integrable.piecewise measurableSet_Iio hj.integrableOn hi.integrableOn).congr
    (generator_primitive_eq_branches_ae hF hr hroot hμ).symm

theorem slope_bounded {F r : ℝ} (hF : 1 < F) (hr : 0 < r) (eta i j g : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |slope F eta i j g r x| ≤ K := by
  obtain ⟨A, hA⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) r)).bddAbove_image
    (entranceSlope_contDiff_one hF eta j g).continuous.abs.continuousOn
  obtain ⟨B, hB⟩ := GammaTailRatio.downwardDensity_bounded_on_Ici hF hr
  refine ⟨max 0 (max A (|g - PairCost.meanReward eta i| * B + |i ^ 2 / 2|)),
    le_max_left _ _, ?_⟩
  intro x hx
  by_cases hxr : x ≤ r
  · simp only [slope, ite_eq_left hxr]
    exact (hA ⟨x, ⟨hx, hxr⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · simp only [slope, ite_eq_right hxr, tailSlope]
    calc
      |-(g - PairCost.meanReward eta i) * GreenPoisson.downwardDensity F x - i ^ 2 / 2|
          ≤ |-(g - PairCost.meanReward eta i) * GreenPoisson.downwardDensity F x| +
            |i ^ 2 / 2| := by
              simpa only [sub_zero, zero_sub, abs_neg] using
                (abs_sub_le (-(g - PairCost.meanReward eta i) * GreenPoisson.downwardDensity F x)
                  0 (i ^ 2 / 2))
      _ = |g - PairCost.meanReward eta i| * |GreenPoisson.downwardDensity F x| +
            |i ^ 2 / 2| := by rw [abs_mul, abs_neg]
      _ ≤ |g - PairCost.meanReward eta i| * B + |i ^ 2 / 2| :=
        add_le_add (mul_le_mul_of_nonneg_left (hB x (le_of_not_ge hxr)) (abs_nonneg _)) le_rfl
      _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)

theorem primitive_bounds {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x →
      |deriv (primitive F eta i j g r) x| ≤ K ∧ |primitive F eta i j g r x| ≤ K * x := by
  obtain ⟨K, hK, hbound⟩ := slope_bounded hF hr eta i j g
  have hd : ∀ x, 0 ≤ x → |deriv (primitive F eta i j g r) x| ≤ K := by
    simpa only [primitive_deriv hF hr hroot] using hbound
  refine ⟨K, hK, fun x hx => ⟨hd x hx, ?_⟩⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := primitive F eta i j g r) (s := Ici 0)
    (fun y _ => (primitive_hasDerivAt hF hr hroot y).differentiableAt)
    (fun y hy => by simpa only [Real.norm_eq_abs] using hd y hy)
    (convex_Ici 0) (show (0 : ℝ) ∈ Ici 0 by norm_num) hx
  simpa only [primitive, intervalIntegral.integral_same, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg hx] using h

theorem lowerBias_twice_differentiable_ae {μ : Measure ℝ} {F eta cost i j g u : ℝ}
    (hF : 1 < F) (hu : 0 < u) (hroot : PairArea.curve F eta i j u = g)
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (lowerBias F eta cost i j g u)) x := by
  have heq : deriv (lowerBias F eta cost i j g u) = deriv (primitive F eta i j g u) :=
    deriv_const_add' (-cost)
  rw [heq]
  exact primitive_twice_differentiable_ae hF hu hroot hμ

theorem upperBias_twice_differentiable_ae {μ : Measure ℝ} {F eta i j g w : ℝ}
    (hF : 1 < F) (hw : 0 < w) (hroot : PairArea.curve F eta i j w = g)
    (hμ : μ ≪ volume.restrict (Ioi 0)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv (upperBias F eta i j g w)) x :=
  primitive_twice_differentiable_ae hF hw hroot hμ

theorem generator_lowerBias_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F eta cost i j g u : ℝ} (hF : 1 < F) (hu : 0 < u)
    (hroot : PairArea.curve F eta i j u = g)
    (hid : Integrable (fun x : ℝ => x) μ) (hμ : μ ≪ volume.restrict (Ioi 0)) :
    Integrable (fun x => GeneratorIdentity.generator F (lowerBias F eta cost i j g u) x) μ := by
  simpa only [generator_lowerBias] using generator_primitive_integrable hF hu hroot hid hμ

theorem generator_upperBias_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F eta i j g w : ℝ} (hF : 1 < F) (hw : 0 < w)
    (hroot : PairArea.curve F eta i j w = g)
    (hid : Integrable (fun x : ℝ => x) μ) (hμ : μ ≪ volume.restrict (Ioi 0)) :
    Integrable (fun x => GeneratorIdentity.generator F (upperBias F eta i j g w) x) μ :=
  generator_primitive_integrable hF hw hroot hid hμ

theorem lowerBias_bounds {F eta i j g u : ℝ} (hF : 1 < F) (hu : 0 < u)
    (hroot : PairArea.curve F eta i j u = g) (cost : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x →
      |deriv (lowerBias F eta cost i j g u) x| ≤ K ∧
      |lowerBias F eta cost i j g u x| ≤ K * (1 + x) := by
  obtain ⟨K, hK, hb⟩ := primitive_bounds hF hu hroot
  refine ⟨K + |cost|, add_nonneg hK (abs_nonneg _), ?_⟩
  intro x hx
  constructor
  · rw [(lowerBias_hasDerivAt hF hu hroot cost x).deriv]
    have hd := (hb x hx).1
    rw [primitive_deriv hF hu hroot] at hd
    exact hd.trans (le_add_of_nonneg_right (abs_nonneg _))
  · have hv := (hb x hx).2
    calc
      |lowerBias F eta cost i j g u x| ≤ |cost| + |primitive F eta i j g u x| := by
        simpa only [lowerBias, abs_neg] using abs_add_le (-cost) (primitive F eta i j g u x)
      _ ≤ (K + |cost|) * (1 + x) := by nlinarith [mul_nonneg (abs_nonneg cost) hx]

theorem upperBias_bounds {F eta i j g w : ℝ} (hF : 1 < F) (hw : 0 < w)
    (hroot : PairArea.curve F eta i j w = g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x →
      |deriv (upperBias F eta i j g w) x| ≤ K ∧
      |upperBias F eta i j g w x| ≤ K * (1 + x) := by
  obtain ⟨K, hK, hb⟩ := primitive_bounds hF hw hroot
  exact ⟨K, hK, fun x hx => ⟨(hb x hx).1, (hb x hx).2.trans (by nlinarith)⟩⟩

/-- Bounded actual slopes give a Lipschitz estimate on the entire state space. -/
theorem primitive_abs_sub_bound {F eta i j g r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (hroot : PairArea.curve F eta i j r = g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → ∀ y, 0 ≤ y →
      |primitive F eta i j g r x - primitive F eta i j g r y| ≤ K * |x - y| := by
  obtain ⟨K, hK, hb⟩ := primitive_bounds hF hr hroot
  refine ⟨K, hK, ?_⟩
  intro x hx y hy
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := primitive F eta i j g r) (s := Ici 0)
    (fun z _ => (primitive_hasDerivAt hF hr hroot z).differentiableAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using (hb z hz).1)
    (convex_Ici 0) hy hx
  simpa only [Real.norm_eq_abs] using h

/-- The actual moving-superlevel area equation supplies the strip directly. -/
theorem difference_abs_le_of_area {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.area F eta i j g = 2 * cost) (x : ℝ) :
    |difference F eta cost i j g u w x| ≤ cost := by
  have hband : PairArea.bandArea F eta i j u w g = 2 * cost := by
    rw [← PairArea.area_eq_bandArea_of_roots hF heta hij hm hu hup hpw hueq hweq]
    exact harea
  exact abs_le.mpr (difference_mem_strip hF heta hij hm hu hup hpw hueq hweq hband x)

/-- Both actual switching endpoints have zero intervention slack. -/
theorem endpoint_slacks_zero {F eta cost i j g u w : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (hu : 0 < u) (hup : u < PairArea.peak eta i j) (hpw : PairArea.peak eta i j < w)
    (hueq : PairArea.curve F eta i j u = g) (hweq : PairArea.curve F eta i j w = g)
    (harea : PairArea.area F eta i j g = 2 * cost) :
    cost + lowerBias F eta cost i j g u u - upperBias F eta i j g w u = 0 ∧
    cost + upperBias F eta i j g w w - lowerBias F eta cost i j g u w = 0 := by
  have hband : PairArea.bandArea F eta i j u w g = 2 * cost := by
    rw [← PairArea.area_eq_bandArea_of_roots hF heta hij hm hu hup hpw hueq hweq]
    exact harea
  have hl := difference_eq_cost_of_le (F := F) (eta := eta) (cost := cost)
    (i := i) (j := j) (g := g) hu (hup.trans hpw).le le_rfl
  have hr := difference_right_endpoint hF hu (hup.trans hpw) hueq hweq hband
  unfold difference at hl hr
  constructor <;> linarith

end Switching.ActivePairBias
end
