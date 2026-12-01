import ItoPort.NormalizedPairCertificate
import ItoPort.RationalPairQuadrature

/-!
# Simultaneous premium and cost tubes for actual normalized pair values

The normalized curve and fixed-band signed area increase with premium.
Endpoint tests therefore certify a full premium-cost rectangle. All root,
activity, and value statements are conclusions; none is a numerical premise.
-/
noncomputable section
namespace ItoPort.NormalizedPremiumPairCertificate
open Switching Set NormalizedPairArea

theorem theta_pos {F x : ℝ} (hF : 1 < F) (hx : 0 < x) : 0 < ThetaKernel.theta F x := by
  have ht := ThetaKernel.theta_strict_tangent hF hx
  have hk := ThetaKernel.tangent_coefficient_pos hF
  nlinarith [mul_pos hk hx]

theorem curve_premium_mono {F x i j : ℝ} (hF : 1 < F) (hx : 0 < x) (hij : i ≤ j) :
    Monotone (fun eta => curve F eta i j x) := by
  intro eta eta' he
  unfold curve
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right he _) (theta_pos hF hx).le) le_rfl)
      (sub_nonneg.mpr hij)) (flux_pos hx).le

theorem bandArea_premium_mono {F a b i j : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hab : a ≤ b) (hij : i ≤ j) (z : ℝ) :
    Monotone (fun eta => PairArea.bandArea F eta i j a b (gain F eta i z)) := by
  intro eta eta' he
  dsimp only
  rw [RationalPairQuadrature.bandArea_eq hF ha hab,
    RationalPairQuadrature.bandArea_eq hF ha hab]
  have hi : 0 ≤ ∫x in a..b, ThetaKernel.theta F x :=
    intervalIntegral.integral_nonneg hab (fun x hx => (theta_pos hF (ha.trans_le hx.1)).le)
  have hd := mul_le_mul_of_nonneg_left (sub_le_sub_right he ((i+j)/2)) (sub_nonneg.mpr hij)
  have hh := mul_le_mul_of_nonneg_right hd hi
  linarith

/-- Endpoint-only checks imply activity, normalized value and root boxes at
all premiums and costs in the rectangle. -/
theorem certify {F eL eU i j cL cU zL zU z0 uL uU wL wU a0 b0 : ℝ}
    (hF : 1 < F)
    (hp : 0 ≤ i ∧ i < j ∧ 0 < cL ∧ 0 < eL ∧ eL ≤ eU ∧
      eU ≤ (i+j)/2 ∧ 0 < zL ∧ zL ≤ zU)
    (hs : 0 < uL ∧ uL ≤ PairArea.peak eL i j ∧
      0 < uU ∧ uU ≤ PairArea.peak eL i j ∧
      PairArea.peak eU i j ≤ wL ∧ PairArea.peak eU i j ≤ wU ∧
      0 < a0 ∧ a0 ≤ PairArea.peak eL i j ∧
      PairArea.peak eU i j ≤ b0 ∧ z0 ≤ zU)
    (hv : curve F eU i j uL ≤ zL ∧ zU < curve F eL i j uU ∧
      zU ≤ curve F eL i j wL ∧ curve F eU i j wU ≤ zL ∧
      z0 ≤ curve F eL i j a0 ∧ curve F eU i j a0 ≤ zU ∧
      z0 ≤ curve F eL i j b0 ∧ curve F eU i j b0 ≤ zU)
    (hA : 2*cU ≤ PairArea.bandArea F eL i j uL wU (gain F eL i zL) ∧
      PairArea.bandArea F eU i j a0 b0 (gain F eU i z0) ≤ 2*cL) :
    ∀ eta ∈ Icc eL eU, ∀ cost ∈ Icc cL cU,
      PairPremiumRegularity.Active F cost i j eta ∧
      NormalizedPairCertificate.value F cost eta i j ∈ Icc zL zU ∧
      PairPremiumRegularity.lower F cost i j eta ∈ Icc uL uU ∧
      PairPremiumRegularity.upper F cost i j eta ∈ Icc wL wU := by
  rcases hp with ⟨hi,hij,hc,heL,heLU,heU,hzL,hzLU⟩
  rcases hs with ⟨huL,huLp,huU,huUp,hwL,hwU,ha,haP,hbP,hz0⟩
  rcases hv with ⟨hlu,huu,hlw,huw,hal,hau,hbl,hbu⟩
  intro eta heta
  have hm : 0 < (i+j)/2 := by linarith
  have hpL : PairArea.peak eL i j ≤ PairArea.peak eta i j :=
    div_le_div_of_nonneg_right heta.1 hm.le
  have hpU : PairArea.peak eta i j ≤ PairArea.peak eU i j :=
    div_le_div_of_nonneg_right heta.2 hm.le
  have hwL0 := (PairArea.peak_pos (heL.trans_le heLU) hm).trans_le hwL
  have hwU0 := (PairArea.peak_pos (heL.trans_le heLU) hm).trans_le hwU
  have hb0 := (PairArea.peak_pos (heL.trans_le heLU) hm).trans_le hbP
  apply NormalizedPairCertificate.certify hF
    ⟨hi,hij,hc,heL.trans_le heta.1,heta.2.trans heU,hzL,hzLU⟩
    ⟨huL,huLp.trans hpL,huU,huUp.trans hpL,hpU.trans hwL,hpU.trans hwU,
      ha,haP.trans hpL,hpU.trans hbP,hz0⟩
  · exact ⟨(curve_premium_mono hF huL hij.le heta.2).trans hlu,
      huu.trans_le (curve_premium_mono hF huU hij.le heta.1),
      hlw.trans (curve_premium_mono hF hwL0 hij.le heta.1),
      (curve_premium_mono hF hwU0 hij.le heta.2).trans huw,
      hal.trans (curve_premium_mono hF ha hij.le heta.1),
      (curve_premium_mono hF ha hij.le heta.2).trans hau,
      hbl.trans (curve_premium_mono hF hb0 hij.le heta.1),
      (curve_premium_mono hF hb0 hij.le heta.2).trans hbu⟩
  · have habL := huLp.trans (hpL.trans (hpU.trans hwU))
    have habU := haP.trans (hpL.trans (hpU.trans hbP))
    exact ⟨hA.1.trans (bandArea_premium_mono hF huL habL hij.le zL heta.1),
      (bandArea_premium_mono hF ha habU hij.le z0 heta.2).trans hA.2⟩

end ItoPort.NormalizedPremiumPairCertificate
