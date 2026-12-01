import ItoPort.RationalPairQuadrature
import ItoPort.CertifiedPremiumContact

/-!
# Exact normalized quadrature formulas for actual premium slopes

The actual band and contact slopes retain the positive Gamma normalization
qScale. All other quantities below are literal integrals of the normalized
reciprocal flux and Theta kernel. Thus finite endpoint certificates can bound
the actual slopes without differentiating numerical root approximations.
No numerical slope interval or contact existence is assumed here.
-/

noncomputable section
namespace ItoPort.NormalizedContactSlopes
open Switching Set MeasureTheory

def J (F a b : ℝ) : ℝ := ∫ x in a..b, RationalScaleBounds.integrand F x
def A (F a b : ℝ) : ℝ := ∫ x in a..b, ThetaKernel.theta F x

theorem upwardDensity_eq_theta {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    GreenPoisson.upwardDensity F x = ThetaKernel.theta F x :=
  CIRRatio.gamma_cumulative_div_flux hF hx

theorem duration_eq {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 < b) :
    CycleNumerator.duration F a b = J F a b / NormalizedPairArea.qScale F := by
  unfold CycleNumerator.duration J
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx0 := (lt_min ha hb).trans_le hx.1
  change (GreenPoisson.flux F x)⁻¹ =
    RationalScaleBounds.integrand F x / NormalizedPairArea.qScale F
  rw [NormalizedPairArea.actual_flux_eq hF hx0,
    RationalScaleBounds.integrand_eq_reciprocal hx0]
  simp only [mul_inv_rev, div_eq_mul_inv]

theorem J_pos {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hab : a < b) :
    0 < J F a b := by
  have hd := CycleNumerator.duration_pos hF ha hab
  rw [duration_eq hF ha (ha.trans hab)] at hd
  exact (div_pos_iff.mp hd).resolve_right (by
    intro hh
    exact (not_lt_of_gt (NormalizedPairArea.qScale_pos hF)) hh.2) |>.1

theorem E_sub_eq {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 < b) :
    ContactArea.E F b - ContactArea.E F a = J F a b / NormalizedPairArea.qScale F := by
  rw [ContactArea.E_sub_eq_duration hF ha hb, duration_eq hF ha hb]

theorem A_sub_eq {F a b : ℝ} (hF : 1 < F) (ha : 0 < a) (hb : 0 < b) :
    ContactArea.A F b - ContactArea.A F a = A F a b := by
  rw [ContactArea.A_sub_eq_upward hF ha hb]
  unfold GreenPoisson.upward A
  apply intervalIntegral.integral_congr
  intro x hx
  exact upwardDensity_eq_theta hF ((lt_min ha hb).trans_le hx.1)

theorem slopeIntegral_eq {F a b : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hab : a ≤ b) (i j : ℝ) :
    PairPremiumDerivative.slopeIntegral F i j a b =
      i * CycleNumerator.duration F a b + (j - i) * A F a b := by
  have hi : IntervalIntegrable (fun x => (GreenPoisson.flux F x)⁻¹) volume a b :=
    ((PairPremiumDerivative.reciprocalFlux_continuousOn hF).mono
      (fun _ hx => ha.trans_le hx.1)).intervalIntegrable_of_Icc hab
  have ht := (ThetaKernel.theta_continuous hF).intervalIntegrable (μ := volume) a b
  have he : PairPremiumDerivative.slopeIntegral F i j a b =
      ∫ x in a..b, i * (GreenPoisson.flux F x)⁻¹ + (j - i) * ThetaKernel.theta F x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 < x := ha.trans_le ((uIcc_of_le hab ▸ hx).1)
    change PairPremiumDerivative.leverageCurve F i j x / GreenPoisson.flux F x =
      i * (GreenPoisson.flux F x)⁻¹ + (j - i) * ThetaKernel.theta F x
    rw [← upwardDensity_eq_theta hF hx0]
    unfold PairPremiumDerivative.leverageCurve GreenPoisson.upwardDensity
    ring
  rw [he, intervalIntegral.integral_add (hi.const_mul i) (ht.const_mul (j - i)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- The Gamma scale multiplies the normalized occupation ratio. -/
theorem bandSlope_eq {F a b : ℝ} (hF : 1 < F) (ha : 0 < a)
    (hab : a < b) (i j : ℝ) :
    PairPremiumDerivative.bandSlope F i j a b =
      i + (j - i) * NormalizedPairArea.qScale F * A F a b / J F a b := by
  unfold PairPremiumDerivative.bandSlope
  rw [slopeIntegral_eq hF ha hab.le, duration_eq hF ha (ha.trans hab)]
  field_simp [(NormalizedPairArea.qScale_pos hF).ne', (J_pos hF ha hab).ne']

/-- Quadrature expression before multiplying by the Gamma scale. -/
def gap (F gamma a zeta b beta : ℝ) : ℝ :=
  (A F a beta - A F gamma a +
    (A F gamma zeta / J F gamma zeta) * J F gamma beta) / J F a beta -
      2 * A F a b / J F a b

theorem contactSlope_sub_bandSlope_eq {F gamma a zeta b beta : ℝ}
    (hF : 1 < F) (hg : 0 < gamma) (hga : gamma < a) (hgz : gamma < zeta)
    (hab : a < b) (hbb : b < beta) :
    ContactTransition.contactSlope F gamma a beta
        (PairPremiumDerivative.bandSlope F 2 3 gamma zeta - 2) -
      PairPremiumDerivative.bandSlope F 1 3 a b =
        NormalizedPairArea.qScale F * gap F gamma a zeta b beta := by
  have ha := hg.trans hga
  have hbeta := ha.trans (hab.trans hbb)
  have hA : ContactArea.A F beta + ContactArea.A F gamma - 2 * ContactArea.A F a =
      A F a beta - A F gamma a := by
    rw [← A_sub_eq hF ha hbeta, ← A_sub_eq hF hg ha]
    ring
  rw [bandSlope_eq hF hg hgz, bandSlope_eq hF ha hab]
  unfold ContactTransition.contactSlope
  rw [hA, E_sub_eq hF hg hbeta, E_sub_eq hF ha hbeta]
  unfold gap
  field_simp [(NormalizedPairArea.qScale_pos hF).ne', (J_pos hF hg hgz).ne',
    (J_pos hF ha hab).ne', (J_pos hF ha (hab.trans hbb)).ne']
  ring

theorem outerSlope_eq {F cost eta : ℝ} (h : CertifiedPremiumContact.Ordered F cost eta) :
    ContactBranches.outerSlope F cost eta = 1 + 2 * NormalizedPairArea.qScale F *
      A F (CertifiedPremiumContact.a F cost eta) (CertifiedPremiumContact.b F cost eta) /
        J F (CertifiedPremiumContact.a F cost eta) (CertifiedPremiumContact.b F cost eta) := by
  simpa only [ContactBranches.outerSlope, CertifiedPremiumContact.a, CertifiedPremiumContact.b,
    show (3 : ℝ) - 1 = 2 by norm_num] using
    bandSlope_eq h.parameter h.a_pos h.a_lt_b 1 3

theorem middleSlope_eq {F cost eta : ℝ} (h : CertifiedPremiumContact.Ordered F cost eta) :
    ContactBranches.middleSlope F cost eta = 2 + NormalizedPairArea.qScale F *
      A F (CertifiedPremiumContact.gamma F cost eta) (CertifiedPremiumContact.zeta F cost eta) /
        J F (CertifiedPremiumContact.gamma F cost eta) (CertifiedPremiumContact.zeta F cost eta) := by
  simpa only [ContactBranches.middleSlope, CertifiedPremiumContact.gamma, CertifiedPremiumContact.zeta,
    show (3 : ℝ) - 2 = 1 by norm_num, one_mul] using
    bandSlope_eq h.parameter h.gamma_pos h.gamma_lt_zeta 2 3

/-- The literal slope gap used by the actual premium-contact inversion. -/
theorem slopeGap_eq {F cost eta : ℝ} (h : CertifiedPremiumContact.Ordered F cost eta) :
    CertifiedPremiumContact.slopeGap F cost eta =
      NormalizedPairArea.qScale F * gap F
        (CertifiedPremiumContact.gamma F cost eta) (CertifiedPremiumContact.a F cost eta)
        (CertifiedPremiumContact.zeta F cost eta) (CertifiedPremiumContact.b F cost eta)
        (CertifiedPremiumContact.beta F cost eta) :=
  contactSlope_sub_bandSlope_eq h.parameter h.gamma_pos h.gamma_lt_a h.gamma_lt_zeta
    h.a_lt_b h.b_lt_beta

def numeratorLower (Tabeta Tga Tgz Jgz Jgbeta : ℝ × ℝ) : ℝ :=
  Tabeta.1 - Tga.2 + (Tgz.1 / Jgz.2) * Jgbeta.1

def numeratorUpper (Tabeta Tga Tgz Jgz Jgbeta : ℝ × ℝ) : ℝ :=
  Tabeta.2 - Tga.1 + (Tgz.2 / Jgz.1) * Jgbeta.2

def gapLower (Tabeta Tga Tgz Jgz Jgbeta Jabeta Tab Jab : ℝ × ℝ) : ℝ :=
  numeratorLower Tabeta Tga Tgz Jgz Jgbeta / Jabeta.2 - 2 * Tab.2 / Jab.1

def gapUpper (Tabeta Tga Tgz Jgz Jgbeta Jabeta Tab Jab : ℝ × ℝ) : ℝ :=
  numeratorUpper Tabeta Tga Tgz Jgz Jgbeta / Jabeta.1 - 2 * Tab.1 / Jab.2

theorem ratio_bounds {x y : ℝ} {X Y : ℝ × ℝ}
    (hx : x ∈ Icc X.1 X.2) (hy : y ∈ Icc Y.1 Y.2)
    (hX : 0 ≤ X.1) (hY : 0 < Y.1) : x / y ∈ Icc (X.1 / Y.2) (X.2 / Y.1) :=
  ⟨div_le_div₀ (hX.trans hx.1) hx.1 (hY.trans_le hy.1) hy.2,
    div_le_div₀ ((hX.trans hx.1).trans hx.2) hx.2 hY hy.1⟩

/-- Finite scalar arithmetic bounds the exact normalized gap. The only sign
checks beyond integral enclosures concern denominators and a lower bound
for the contact numerator; no slope bound is an input. -/
theorem gap_bounds {F gamma a zeta b beta : ℝ}
    (Tabeta Tga Tgz Jgz Jgbeta Jabeta Tab Jab : ℝ × ℝ)
    (hTabeta : A F a beta ∈ Icc Tabeta.1 Tabeta.2)
    (hTga : A F gamma a ∈ Icc Tga.1 Tga.2)
    (hTgz : A F gamma zeta ∈ Icc Tgz.1 Tgz.2)
    (hJgz : J F gamma zeta ∈ Icc Jgz.1 Jgz.2)
    (hJgbeta : J F gamma beta ∈ Icc Jgbeta.1 Jgbeta.2)
    (hJabeta : J F a beta ∈ Icc Jabeta.1 Jabeta.2)
    (hTab : A F a b ∈ Icc Tab.1 Tab.2)
    (hJab : J F a b ∈ Icc Jab.1 Jab.2)
    (hTgz0 : 0 ≤ Tgz.1) (hTab0 : 0 ≤ Tab.1) (hJgbeta0 : 0 ≤ Jgbeta.1)
    (hJgz0 : 0 < Jgz.1) (hJabeta0 : 0 < Jabeta.1) (hJab0 : 0 < Jab.1)
    (hnum : 0 ≤ numeratorLower Tabeta Tga Tgz Jgz Jgbeta) :
    gap F gamma a zeta b beta ∈
      Icc (gapLower Tabeta Tga Tgz Jgz Jgbeta Jabeta Tab Jab)
        (gapUpper Tabeta Tga Tgz Jgz Jgbeta Jabeta Tab Jab) := by
  have hr := ratio_bounds hTgz hJgz hTgz0 hJgz0
  have hr0 : 0 ≤ A F gamma zeta / J F gamma zeta :=
    div_nonneg (hTgz0.trans hTgz.1) (hJgz0.trans_le hJgz.1).le
  have hrhi0 : 0 ≤ Tgz.2 / Jgz.1 := div_nonneg
    ((hTgz0.trans hTgz.1).trans hTgz.2) hJgz0.le
  have hprodlo := mul_le_mul hr.1 hJgbeta.1 hJgbeta0 hr0
  have hprodhi := mul_le_mul hr.2 hJgbeta.2 (hJgbeta0.trans hJgbeta.1) hrhi0
  have hn : A F a beta - A F gamma a +
      (A F gamma zeta / J F gamma zeta) * J F gamma beta ∈
        Icc (numeratorLower Tabeta Tga Tgz Jgz Jgbeta)
          (numeratorUpper Tabeta Tga Tgz Jgz Jgbeta) := by
    constructor <;> dsimp [numeratorLower, numeratorUpper] <;>
      linarith [hTabeta.1, hTabeta.2, hTga.1, hTga.2]
  have hc := ratio_bounds
    (X := (numeratorLower Tabeta Tga Tgz Jgz Jgbeta, numeratorUpper Tabeta Tga Tgz Jgz Jgbeta))
    hn hJabeta hnum hJabeta0
  have ho := ratio_bounds hTab hJab hTab0 hJab0
  constructor
  · simpa only [gap, gapLower, mul_div_assoc] using
      sub_le_sub hc.1 (mul_le_mul_of_nonneg_left ho.2 (by norm_num : (0 : ℝ) ≤ 2))
  · simpa only [gap, gapUpper, mul_div_assoc] using
      sub_le_sub hc.2 (mul_le_mul_of_nonneg_left ho.1 (by norm_num : (0 : ℝ) ≤ 2))

/-- Multiply an exact normalized interval by an independently certified
positive Gamma scale. This is ordinary interval arithmetic. -/
theorem scaled_bounds {q x : ℝ} {Q X : ℝ × ℝ}
    (hq : q ∈ Icc Q.1 Q.2) (hx : x ∈ Icc X.1 X.2)
    (hq0 : 0 ≤ q) (hX0 : 0 ≤ X.1) :
    q * x ∈ Icc (Q.1 * X.1) (Q.2 * X.2) :=
  ⟨mul_le_mul hq.1 hx.1 hX0 hq0,
    mul_le_mul hq.2 hx.2 (hX0.trans hx.1) (hq0.trans hq.2)⟩

end ItoPort.NormalizedContactSlopes
end
