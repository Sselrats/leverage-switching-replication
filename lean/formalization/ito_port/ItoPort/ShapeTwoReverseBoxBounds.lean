import ItoPort.ShapeTwoNNStripBounds

/-!
# A finite upper enclosure for the reverse neighboring-band area

The identity cancels the lower outer root exactly. The upper bound uses
only gain boxes and the three state boxes for gamma, the upper outer root,
and beta, with the signs of both duration coefficients proved explicitly.
-/

noncomputable section
namespace ItoPort.ShapeTwoReverseBoxBounds
open Switching Set ShapeTwoIntervalKernel ShapeTwoResidualBounds

def reverseBoxUpper (N M : ℕ) (G12 G23 gammaBox bBox betaBox : ℝ × ℝ) : ℝ :=
  (G12.2 - 1) * durationUpper N M bBox.1 betaBox.2 -
    (G23.1 - 1) * durationLower N M gammaBox.2 bBox.1 -
    thetaIntegralLower N gammaBox.2 bBox.1 +
    4 * bBox.2 - 3 / 2 * betaBox.1 - 5 / 2 * gammaBox.1

theorem reverse_box_upper (N M : ℕ)
    {G12 G23 gammaBox bBox betaBox : ℝ × ℝ} {g12 g23 gamma a b beta : ℝ}
    (h12 : g12 ∈ Icc G12.1 G12.2) (h23 : g23 ∈ Icc G23.1 G23.2)
    (hg : gamma ∈ Icc gammaBox.1 gammaBox.2) (hb : b ∈ Icc bBox.1 bBox.2)
    (hbeta : beta ∈ Icc betaBox.1 betaBox.2)
    (h12L : 1 ≤ G12.1) (h23L : 1 ≤ G23.1) (hgL : 0 < gammaBox.1)
    (hgb : gammaBox.2 ≤ bBox.1) (hbbeta : bBox.2 ≤ betaBox.1)
    (hratio : 2 * betaBox.2 / ((N : ℝ) + 1) ≤ 1 / 2) (ha : 0 < a) :
    PairArea.bandArea 2 (3 / 2) 1 3 a b (g12 + g23 - 1) -
        CompatibleAreas.coupling 2 (3 / 2) (g12 + g23 - 1) (g23 - 1) gamma a beta ≤
      reverseBoxUpper N M G12 G23 gammaBox bBox betaBox := by
  have hg0 := hgL.trans_le hg.1
  have hbL : 0 < bBox.1 := hgL.trans_le ((hg.1.trans hg.2).trans hgb)
  have hb0 := hbL.trans_le hb.1
  have hbeta0 := hb0.trans_le (hb.2.trans (hbbeta.trans hbeta.1))
  have hgb' : gamma ≤ b := hg.2.trans (hgb.trans hb.1)
  have hbbeta' : b ≤ beta := hb.2.trans (hbbeta.trans hbeta.1)
  have hrb : 2 * bBox.2 / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (by linarith [hbeta.1, hbeta.2] : 2 * bBox.2 ≤ 2 * betaBox.2)
      (by positivity)).trans hratio
  have hJ1 := duration_box_bounds N M hbL hb hbeta hbbeta hratio
  have hJ2 := duration_box_bounds N M hgL hg hb hgb hrb
  have hA := thetaIntegral_box_bounds N hgL.le hg hb hgb hrb
  have hJ10 := duration_nonneg (by norm_num : (1 : ℝ) < 2) hb0 hbbeta'
  have hJ20 := duration_nonneg (by norm_num : (1 : ℝ) < 2) hg0 hgb'
  have hp1 : (g12 - 1) * CycleNumerator.duration 2 b beta ≤
      (G12.2 - 1) * durationUpper N M bBox.1 betaBox.2 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_right h12.2 1) hJ10).trans
      (mul_le_mul_of_nonneg_left hJ1.2 (sub_nonneg.mpr (h12L.trans (h12.1.trans h12.2))))
  have hp2 : (G23.1 - 1) * durationLower N M gammaBox.2 bBox.1 ≤
      (g23 - 1) * CycleNumerator.duration 2 gamma b :=
    (mul_le_mul_of_nonneg_left hJ2.1 (sub_nonneg.mpr h23L)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right h23.1 1) hJ20)
  rw [ShapeTwoNNStripBounds.reverse_area_identity hg0 ha hb0 hbeta0]
  unfold reverseBoxUpper
  linarith [hA.1, hb.2, hbeta.1, hg.1]

end ItoPort.ShapeTwoReverseBoxBounds
