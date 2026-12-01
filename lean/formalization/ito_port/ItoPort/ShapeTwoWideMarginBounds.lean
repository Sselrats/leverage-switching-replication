import ItoPort.ShapeTwoCurveBounds
import ItoPort.ShapeTwoResidualBounds
import ItoPort.WideAdjacentHuber

/-!
# Finite state-cell bounds for the wide quadratic smoothing margin

The bounds below concern the actual shape-two curve and active-pair bias.
Finite rational endpoints can be proposed externally; all numerical tests
are expressed using the proved finite Theta and logarithm bounds.
-/

noncomputable section
namespace ItoPort.ShapeTwoWideMarginBounds
open Switching Set ShapeTwoCurveBounds ShapeTwoIntervalKernel

def inversePart (x : ℝ) : ℝ := (2 * x ^ 2)⁻¹ + x⁻¹

theorem inversePart_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    inversePart b ≤ inversePart a := by
  have hb := ha.trans_le hab
  apply add_le_add
  · apply (inv_le_inv₀ (by positivity : 0 < 2 * b ^ 2) (by positivity)).mpr
    nlinarith
  · exact (inv_le_inv₀ hb ha).mpr hab

def curveBoxLower (N : ℕ) (eta i j : ℝ) (G X : ℝ × ℝ) : ℝ :=
  (PairCost.meanReward eta i - G.2) * inversePart X.1 + (j - i) * ((i + j) / 2) +
    (PairCost.meanReward eta j - G.2) *
      (ThetaPolynomial.poly N X.2 + 2 * ThetaPolynomial.term N X.2)

def curveBoxUpper (N : ℕ) (eta i j : ℝ) (G X : ℝ × ℝ) : ℝ :=
  (PairCost.meanReward eta i - G.1) * inversePart X.2 + (j - i) * ((i + j) / 2) +
    (PairCost.meanReward eta j - G.1) * ThetaPolynomial.poly N X.1

/-- State and gain boxes bound the actual normalized curve. Both reward
coefficients have their signs checked explicitly. -/
theorem curve_box_bounds (N : ℕ) {eta i j g x : ℝ} {G X : ℝ × ℝ}
    (hg : g ∈ Icc G.1 G.2) (hx : x ∈ Icc X.1 X.2) (hX : 0 < X.1)
    (hi : PairCost.meanReward eta i ≤ G.1) (hj : PairCost.meanReward eta j ≤ G.1)
    (hratio : 2 * X.2 / ((N : ℝ) + 1) ≤ 1 / 2) :
    curveBoxLower N eta i j G X ≤
        (PairArea.curve 2 eta i j x - g) / GreenPoisson.flux 2 x ∧
      (PairArea.curve 2 eta i j x - g) / GreenPoisson.flux 2 x ≤
        curveBoxUpper N eta i j G X := by
  have hx0 := hX.trans_le hx.1
  have hXu := hx0.trans_le hx.2
  have hinv : inversePart X.2 ≤ inversePart x ∧ inversePart x ≤ inversePart X.1 :=
    ⟨inversePart_antitone hx0 hx.2, inversePart_antitone hX hx.1⟩
  have hinv0 : 0 ≤ inversePart x := by unfold inversePart; positivity
  have ht : ThetaPolynomial.poly N X.1 ≤ ThetaKernel.theta 2 x ∧
      ThetaKernel.theta 2 x ≤ ThetaPolynomial.poly N X.2 + 2 * ThetaPolynomial.term N X.2 :=
    ⟨(ThetaTaylor.theta_poly_le N hX.le).trans ((ThetaKernel.theta_monotone (by norm_num)) hx.1),
      ((ThetaKernel.theta_monotone (by norm_num)) hx.2).trans
        (ThetaTaylor.theta_le_poly_add N hXu.le hratio)⟩
  have ht0 : 0 ≤ ThetaKernel.theta 2 x := by
    have hh := (ThetaKernel.theta_monotone (by norm_num : (1 : ℝ) < 2)) hx0.le
    rw [ThetaKernel.theta_zero (by norm_num)] at hh
    linarith
  have hIL : (PairCost.meanReward eta i - G.2) * inversePart X.1 ≤
      (PairCost.meanReward eta i - g) * inversePart x :=
    (mul_le_mul_of_nonpos_left hinv.2 (sub_nonpos.mpr (hi.trans (hg.1.trans hg.2)))).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hg.2 _) hinv0)
  have hIU : (PairCost.meanReward eta i - g) * inversePart x ≤
      (PairCost.meanReward eta i - G.1) * inversePart X.2 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hg.1 _) hinv0).trans
      (mul_le_mul_of_nonpos_left hinv.1 (sub_nonpos.mpr hi))
  have hTL : (PairCost.meanReward eta j - G.2) *
        (ThetaPolynomial.poly N X.2 + 2 * ThetaPolynomial.term N X.2) ≤
      (PairCost.meanReward eta j - g) * ThetaKernel.theta 2 x :=
    (mul_le_mul_of_nonpos_left ht.2 (sub_nonpos.mpr (hj.trans (hg.1.trans hg.2)))).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hg.2 _) ht0)
  have hTU : (PairCost.meanReward eta j - g) * ThetaKernel.theta 2 x ≤
      (PairCost.meanReward eta j - G.1) * ThetaPolynomial.poly N X.1 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hg.1 _) ht0).trans
      (mul_le_mul_of_nonpos_left ht.1 (sub_nonpos.mpr hj))
  rw [div_eq_mul_inv, curve_ratio_eq hx0]
  constructor <;> dsimp [curveBoxLower, curveBoxUpper, rationalPart, inversePart] at * <;> linarith

/-- Actual bias difference as a partial band area, with its normalization
fixed by the genuine lower intervention endpoint. -/
theorem difference_eq_partial_area {F eta cost i j g u w x : ℝ}
    (hb : ActivePairHuber.Band F eta cost i j g u w) (hx : x ∈ Icc u w) :
    ActivePairBias.difference F eta cost i j g u w x =
      cost - PairArea.bandArea F eta i j u x g := by
  have hi := ActivePairBias.integral_slope_difference hb.parameter hb.lower_pos hb.upper_pos
    hb.lower_root hb.upper_root cost u x
  have he : (∫ y in u..x, ActivePairBias.slope F eta i j g w y -
        ActivePairBias.slope F eta i j g u y) = -PairArea.bandArea F eta i j u x g := by
    rw [PairArea.bandArea, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    dsimp only
    rw [ActivePairBias.slope_difference_on_band hb.parameter hb.lower_pos hb.lower_root
      hy.1 (hy.2.trans hx.2)]
    ring
  rw [he, ActivePairBias.difference_eq_cost_of_le hb.lower_pos hb.ordered.le le_rfl] at hi
  linarith

/-- Bilinear inactive reward gap, evaluated at a smoothing weight. -/
def rewardGap (eta i j k x t : ℝ) : ℝ :=
  (1 - t) * GeneratorIdentity.reward eta i x +
    t * GeneratorIdentity.reward eta j x - GeneratorIdentity.reward eta k x

def gapBoxLower (eta i j k : ℝ) (X W : ℝ × ℝ) : ℝ :=
  min (min (rewardGap eta i j k X.1 W.1) (rewardGap eta i j k X.1 W.2))
    (min (rewardGap eta i j k X.2 W.1) (rewardGap eta i j k X.2 W.2))

private theorem affine_lower_bound {A B L l x h : ℝ} (hx : x ∈ Icc l h)
    (hl : L ≤ A * l + B) (hh : L ≤ A * h + B) : L ≤ A * x + B := by
  by_cases hA : 0 ≤ A
  · linarith [mul_le_mul_of_nonneg_left hx.1 hA]
  · linarith [mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hA)]

/-- The minimum of four corner values bounds the genuine bilinear gap
throughout the full state/weight rectangle. -/
theorem reward_gap_lower {eta i j k x t : ℝ} {X W : ℝ × ℝ}
    (hx : x ∈ Icc X.1 X.2) (ht : t ∈ Icc W.1 W.2) :
    gapBoxLower eta i j k X W ≤ rewardGap eta i j k x t := by
  let L := gapBoxLower eta i j k X W
  have hc1 : L ≤ rewardGap eta i j k X.1 W.1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : L ≤ rewardGap eta i j k X.1 W.2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : L ≤ rewardGap eta i j k X.2 W.1 := (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : L ≤ rewardGap eta i j k X.2 W.2 := (min_le_right _ _).trans (min_le_right _ _)
  have ht1 : L ≤ rewardGap eta i j k X.1 t := by
    have hh := affine_lower_bound (L := L) (A := GeneratorIdentity.reward eta j X.1 -
      GeneratorIdentity.reward eta i X.1) (B := GeneratorIdentity.reward eta i X.1 -
      GeneratorIdentity.reward eta k X.1) ht (by dsimp [rewardGap] at hc1; nlinarith)
      (by dsimp [rewardGap] at hc2; nlinarith)
    dsimp [rewardGap]
    nlinarith
  have ht2 : L ≤ rewardGap eta i j k X.2 t := by
    have hh := affine_lower_bound (L := L) (A := GeneratorIdentity.reward eta j X.2 -
      GeneratorIdentity.reward eta i X.2) (B := GeneratorIdentity.reward eta i X.2 -
      GeneratorIdentity.reward eta k X.2) ht (by dsimp [rewardGap] at hc3; nlinarith)
      (by dsimp [rewardGap] at hc4; nlinarith)
    dsimp [rewardGap]
    nlinarith
  have hh := affine_lower_bound (L := L) (A := -((1-t)*i^2+t*j^2-k^2)/2)
    (B := eta*((1-t)*i+t*j-k)) hx
    (by dsimp [rewardGap, GeneratorIdentity.reward] at ht1; nlinarith)
    (by dsimp [rewardGap, GeneratorIdentity.reward] at ht2; nlinarith)
  dsimp [rewardGap, GeneratorIdentity.reward]
  nlinarith

/-- A finite nonnegative bound on the absolute normalized curve. -/
def slopeBound (N : ℕ) (eta i j : ℝ) (G X : ℝ × ℝ) : ℝ :=
  max |curveBoxLower N eta i j G X| |curveBoxUpper N eta i j G X|

theorem slope_abs_le (N : ℕ) {eta i j g x : ℝ} {G X : ℝ × ℝ}
    (hg : g ∈ Icc G.1 G.2) (hx : x ∈ Icc X.1 X.2) (hX : 0 < X.1)
    (hi : PairCost.meanReward eta i ≤ G.1) (hj : PairCost.meanReward eta j ≤ G.1)
    (hratio : 2 * X.2 / ((N : ℝ) + 1) ≤ 1 / 2) :
    |(PairArea.curve 2 eta i j x - g) / GreenPoisson.flux 2 x| ≤
      slopeBound N eta i j G X := by
  have hh := curve_box_bounds N hg hx hX hi hj hratio
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hh.1)
  · exact hh.2.trans ((le_abs_self _).trans (le_max_right _ _))

/-- One exact arithmetic inequality implies the actual wide quadratic
inactive-generator margin at every point in the supplied boxes. -/
theorem cell_margin (N : ℕ) {eta cost i j k g u w x t cL : ℝ} {G X W : ℝ × ℝ}
    (hb : ActivePairHuber.Band 2 eta cost i j g u w) (hband : x ∈ Icc u w)
    (hg : g ∈ Icc G.1 G.2) (hx : x ∈ Icc X.1 X.2) (ht : t ∈ Icc W.1 W.2)
    (hX : 0 < X.1) (hi : PairCost.meanReward eta i ≤ G.1)
    (hj : PairCost.meanReward eta j ≤ G.1)
    (hratio : 2 * X.2 / ((N : ℝ) + 1) ≤ 1 / 2) (hcL : 0 < cL) (hc : cL ≤ cost)
    (hnum : X.2 / (4 * cL) * (slopeBound N eta i j G X)^2 ≤ gapBoxLower eta i j k X W) :
    (x / 2) / (2 * cost) *
      (deriv (ActivePairBias.difference 2 eta cost i j g u w) x)^2 ≤
      rewardGap eta i j k x t := by
  have hx0 := hX.trans_le hx.1
  have hcost := hb.cost_pos
  have hs := slope_abs_le N hg hx hX hi hj hratio
  have hB : 0 ≤ slopeBound N eta i j G X := (abs_nonneg _).trans (le_max_left _ _)
  have hs2 : ((PairArea.curve 2 eta i j x - g) / GreenPoisson.flux 2 x)^2 ≤
      (slopeBound N eta i j G X)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr hs
  have hquot : x / (4 * cost) ≤ X.2 / (4 * cL) :=
    (div_le_div_of_nonneg_right hx.2 (by positivity)).trans
      (div_le_div_of_nonneg_left (hx0.trans_le hx.2).le (by positivity) (by linarith))
  have herr := mul_le_mul hquot hs2 (sq_nonneg _) (div_nonneg (hx0.trans_le hx.2).le (by positivity))
  rw [ActivePairHuber.difference_deriv_on_band hb hband]
  have he : ((g - PairArea.curve 2 eta i j x) / GreenPoisson.flux 2 x)^2 =
      ((PairArea.curve 2 eta i j x - g) / GreenPoisson.flux 2 x)^2 := by ring
  rw [he, show x / 2 / (2 * cost) = x / (4 * cost) by ring]
  exact herr.trans (hnum.trans (reward_gap_lower hx ht))

end ItoPort.ShapeTwoWideMarginBounds
