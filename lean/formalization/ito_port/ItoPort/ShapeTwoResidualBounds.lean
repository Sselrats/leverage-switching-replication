import ItoPort.ShapeTwoIntervalKernel
import ItoPort.CIRScaleCoordinate

/-!
# Finite boxes for the actual nearest-neighbour contact residual

The coupling is evaluated at the sum of the actual adjacent gains, with the
actual root variables in certified boxes. This file bounds that expression
by finite rational Taylor and logarithm expressions. The direction of every
bound accounts for the negative coefficient of the upper-band duration.
-/

noncomputable section
namespace ItoPort.ShapeTwoResidualBounds
open Switching Set MeasureTheory Filter
open ShapeTwoIntervalKernel

theorem duration_mono_interval {F c a b d : ℝ} (hF : 1 < F)
    (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    CycleNumerator.duration F a b ≤ CycleNumerator.duration F c d := by
  have ha : 0 < a := hc.trans_le hca
  have hb : 0 < b := ha.trans_le hab
  have hd : 0 < d := hb.trans_le hbd
  rw [← ContactArea.E_sub_eq_duration hF ha hb,
    ← ContactArea.E_sub_eq_duration hF hc hd]
  exact sub_le_sub ((CIRScaleCoordinate.E_strictMonoOn hF).monotoneOn hb hd hbd)
    ((CIRScaleCoordinate.E_strictMonoOn hF).monotoneOn hc ha hca)

theorem duration_nonneg {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ CycleNumerator.duration F a b := by
  rw [← ContactArea.E_sub_eq_duration hF ha (ha.trans_le hab)]
  exact sub_nonneg.mpr ((CIRScaleCoordinate.E_strictMonoOn hF).monotoneOn
    ha (ha.trans_le hab) hab)

theorem thetaIntegral_sub_mono {c a b d : ℝ} (hc : 0 ≤ c)
    (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    ThreeLevelDuration.thetaIntegral b - ThreeLevelDuration.thetaIntegral a ≤
      ThreeLevelDuration.thetaIntegral d - ThreeLevelDuration.thetaIntegral c := by
  rw [← ThreeLevelDuration.theta_integral_sub, ← ThreeLevelDuration.theta_integral_sub]
  apply intervalIntegral.integral_mono_interval hca hab hbd
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 ≤ x := hc.trans hx.1.le
    change (0 : ℝ) ≤ ThetaKernel.theta 2 x
    simpa only [ThetaPolynomial.poly, Finset.range_zero, Finset.sum_empty] using
      ThetaTaylor.theta_poly_le 0 hx0
  · exact (ThetaKernel.theta_continuous (by norm_num : (1 : ℝ) < 2)).intervalIntegrable c d

/-- Enclose a positive duration whose two endpoints vary independently. -/
theorem duration_box_bounds (N M : ℕ) {aL a aU bL b bU : ℝ}
    (haL : 0 < aL) (ha : a ∈ Icc aL aU) (hb : b ∈ Icc bL bU)
    (hab : aU ≤ bL) (hratio : 2 * bU / ((N : ℝ) + 1) ≤ 1 / 2) :
    durationLower N M aU bL ≤ CycleNumerator.duration 2 a b ∧
      CycleNumerator.duration 2 a b ≤ durationUpper N M aL bU := by
  have haa : aL ≤ aU := ha.1.trans ha.2
  have hbb : bL ≤ bU := hb.1.trans hb.2
  have hr : 2 * bL / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (by linarith : 2 * bL ≤ 2 * bU) (by positivity)).trans hratio
  have hl := (ShapeTwoIntervalKernel.duration_bounds N M (haL.trans_le haa) hab hr).1
  have hu := (ShapeTwoIntervalKernel.duration_bounds N M haL
    (haa.trans (hab.trans hbb)) hratio).2
  exact ⟨hl.trans (duration_mono_interval (by norm_num) (haL.trans_le ha.1) ha.2 hab hb.1),
    (duration_mono_interval (by norm_num) haL ha.1 (ha.2.trans (hab.trans hb.1)) hb.2).trans hu⟩

theorem thetaIntegral_box_bounds (N : ℕ) {aL a aU bL b bU : ℝ}
    (haL : 0 ≤ aL) (ha : a ∈ Icc aL aU) (hb : b ∈ Icc bL bU)
    (hab : aU ≤ bL) (hratio : 2 * bU / ((N : ℝ) + 1) ≤ 1 / 2) :
    thetaIntegralLower N aU bL ≤
        ThreeLevelDuration.thetaIntegral b - ThreeLevelDuration.thetaIntegral a ∧
      ThreeLevelDuration.thetaIntegral b - ThreeLevelDuration.thetaIntegral a ≤
        thetaIntegralUpper N aL bU := by
  have haa : aL ≤ aU := ha.1.trans ha.2
  have hbb : bL ≤ bU := hb.1.trans hb.2
  have hr : 2 * bL / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (by linarith : 2 * bL ≤ 2 * bU) (by positivity)).trans hratio
  have hl := (ShapeTwoIntervalKernel.thetaIntegral_bounds N (haL.trans haa) hab hr).1
  have hu := (ShapeTwoIntervalKernel.thetaIntegral_bounds N haL
    (haa.trans (hab.trans hbb)) hratio).2
  exact ⟨hl.trans (thetaIntegral_sub_mono (haL.trans ha.1) ha.2 hab hb.1),
    (thetaIntegral_sub_mono haL ha.1 (ha.2.trans (hab.trans hb.1)) hb.2).trans hu⟩

/-- Exact formula at eta=3/2. `g12` and `g23` remain arbitrary real heights;
later consumers substitute their certified actual adjacent pair values. -/
theorem coupling_eq {gamma a beta : ℝ} (hg : 0 < gamma) (ha : 0 < a)
    (hb : 0 < beta) (g12 g23 : ℝ) :
    CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta =
      -(g12 - 1) * CycleNumerator.duration 2 a beta +
        (g23 - 1) * CycleNumerator.duration 2 gamma a +
        (ThreeLevelDuration.thetaIntegral a - ThreeLevelDuration.thetaIntegral gamma) +
        3 / 2 * beta - 4 * a + 5 / 2 * gamma := by
  rw [ShapeTwoIntervalKernel.coupling_eq_areas,
    ShapeTwoIntervalKernel.bandArea_eq _ _ _ _ ha hb,
    ShapeTwoIntervalKernel.bandArea_eq _ _ _ _ hg ha]
  norm_num [PairCost.meanReward]
  ring

/-- Lower finite expression for Q on five gain/state boxes. -/
def couplingBoxLower (N M : ℕ) (G12 G23 gammaBox aBox betaBox : ℝ × ℝ) : ℝ :=
  -(G12.2 - 1) * durationUpper N M aBox.1 betaBox.2 +
    (G23.1 - 1) * durationLower N M gammaBox.2 aBox.1 +
    thetaIntegralLower N gammaBox.2 aBox.1 +
    3 / 2 * betaBox.1 - 4 * aBox.2 + 5 / 2 * gammaBox.1

/-- Upper finite expression for Q, with every coefficient sign respected. -/
def couplingBoxUpper (N M : ℕ) (G12 G23 gammaBox aBox betaBox : ℝ × ℝ) : ℝ :=
  -(G12.1 - 1) * durationLower N M aBox.2 betaBox.1 +
    (G23.2 - 1) * durationUpper N M gammaBox.1 aBox.2 +
    thetaIntegralUpper N gammaBox.1 aBox.2 +
    3 / 2 * betaBox.2 - 4 * aBox.1 + 5 / 2 * gammaBox.2

private theorem nonneg_mul_bounds {cL c cU xL x xU : ℝ}
    (hcL : 0 ≤ cL) (hc : c ∈ Icc cL cU) (hx0 : 0 ≤ x) (hx : x ∈ Icc xL xU) :
    cL * xL ≤ c * x ∧ c * x ≤ cU * xU := by
  exact ⟨(mul_le_mul_of_nonneg_left hx.1 hcL).trans
      (mul_le_mul_of_nonneg_right hc.1 hx0),
    (mul_le_mul_of_nonneg_right hc.2 hx0).trans
      (mul_le_mul_of_nonneg_left hx.2 (hcL.trans (hc.1.trans hc.2)))⟩

/-- A finite box certificate for the actual coupling, without any root,
value, or residual sign being assumed as the conclusion. -/
theorem coupling_box_bounds (N M : ℕ) {G12 G23 gammaBox aBox betaBox : ℝ × ℝ}
    {g12 g23 gamma a beta : ℝ}
    (h12 : g12 ∈ Icc G12.1 G12.2) (h23 : g23 ∈ Icc G23.1 G23.2)
    (hg : gamma ∈ Icc gammaBox.1 gammaBox.2) (ha : a ∈ Icc aBox.1 aBox.2)
    (hb : beta ∈ Icc betaBox.1 betaBox.2)
    (h12L : 1 ≤ G12.1) (h23L : 1 ≤ G23.1) (hgL : 0 < gammaBox.1)
    (hga : gammaBox.2 ≤ aBox.1) (hab : aBox.2 ≤ betaBox.1)
    (hratio : 2 * betaBox.2 / ((N : ℝ) + 1) ≤ 1 / 2) :
    couplingBoxLower N M G12 G23 gammaBox aBox betaBox ≤
      CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta ∧
    CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta ≤
      couplingBoxUpper N M G12 G23 gammaBox aBox betaBox := by
  have hg0 : 0 < gamma := hgL.trans_le hg.1
  have hga' : gamma ≤ a := hg.2.trans (hga.trans ha.1)
  have hab' : a ≤ beta := ha.2.trans (hab.trans hb.1)
  have haL : 0 < aBox.1 := hgL.trans_le (hg.1.trans (hg.2.trans hga))
  have hra : 2 * aBox.2 / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (by linarith [hb.1, hb.2] : 2 * aBox.2 ≤ 2 * betaBox.2)
      (by positivity)).trans hratio
  have hJ12 := duration_box_bounds N M haL ha hb hab hratio
  have hJ23 := duration_box_bounds N M hgL hg ha hga hra
  have htheta := thetaIntegral_box_bounds N hgL.le hg ha hga hra
  have hp12 := nonneg_mul_bounds (sub_nonneg.mpr h12L)
    (show g12 - 1 ∈ Icc (G12.1 - 1) (G12.2 - 1) from
      ⟨sub_le_sub_right h12.1 1, sub_le_sub_right h12.2 1⟩)
    (duration_nonneg (by norm_num) (hg0.trans_le hga') hab') hJ12
  have hp23 := nonneg_mul_bounds (sub_nonneg.mpr h23L)
    (show g23 - 1 ∈ Icc (G23.1 - 1) (G23.2 - 1) from
      ⟨sub_le_sub_right h23.1 1, sub_le_sub_right h23.2 1⟩)
    (duration_nonneg (by norm_num) hg0 hga') hJ23
  rw [coupling_eq hg0 (hg0.trans_le hga') (hg0.trans_le (hga'.trans hab'))]
  constructor <;> dsimp [couplingBoxLower, couplingBoxUpper] <;>
    linarith [hp12.1, hp12.2, hp23.1, hp23.2, htheta.1, htheta.2,
      ha.1, ha.2, hb.1, hb.2, hg.1, hg.2]

end ItoPort.ShapeTwoResidualBounds
