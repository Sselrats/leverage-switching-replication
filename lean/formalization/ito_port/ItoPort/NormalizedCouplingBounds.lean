import ItoPort.RationalPairQuadrature
import Switching.CompatibleAreas

/-!
# General-shape finite bounds for the normalized four-threshold coupling

The common positive Gamma factor cancels from the literal coupling. Bounds
below use only endpoint real-power enclosures, finite exponential/Theta sums,
and scalar box orders. No coupling root or control value is assumed.
-/
noncomputable section
namespace ItoPort.NormalizedCouplingBounds
open Switching Set MeasureTheory
open RationalPairQuadrature

/-- An endpoint power enclosure; rational instances discharge `power` by
integer-power arithmetic. -/
structure Endpoint (F : ℝ) where
  x : ℝ
  powerLo : ℝ
  powerHi : ℝ
  positive : 0 < x
  powerLo_pos : 0 < powerLo
  power : x ^ F ∈ Icc powerLo powerHi

structure StateBox (F : ℝ) where
  lower : Endpoint F
  upper : Endpoint F
  ordered : lower.x ≤ upper.x

def durationLo {F : ℝ} (N : ℕ) (A B : StateBox F) : ℝ :=
  durationLower F N A.upper.x B.lower.x A.upper.powerLo A.upper.powerHi
    B.lower.powerLo B.lower.powerHi

def durationHi {F : ℝ} (N : ℕ) (A B : StateBox F) : ℝ :=
  durationUpper F N A.lower.x B.upper.x A.lower.powerLo A.lower.powerHi
    B.upper.powerLo B.upper.powerHi

def thetaLo {F : ℝ} (N : ℕ) (A B : StateBox F) : ℝ :=
  thetaIntegralLower F N A.upper.x B.lower.x

def thetaHi {F : ℝ} (N : ℕ) (A B : StateBox F) : ℝ :=
  thetaIntegralUpper F N A.lower.x B.upper.x

private theorem integral_mono_positive {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hn : ∀ x, 0 < x → 0 ≤ f x) {c a b d : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    (∫ x in a..b, f x) ≤ ∫ x in c..d, f x := by
  apply intervalIntegral.integral_mono_interval hca hab hbd
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hn x (hc.trans hx.1)
  · exact (hf.mono (fun _ hx => hc.trans_le hx.1)).intervalIntegrable_of_Icc
      (hca.trans (hab.trans hbd))

private theorem scale_nonneg (F : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ RationalScaleBounds.integrand F x := by
  rw [RationalScaleBounds.integrand_eq_reciprocal hx]
  exact inv_nonneg.mpr (NormalizedPairArea.flux_pos hx).le

private theorem theta_nonneg {F : ℝ} (hF : 1 < F) {x : ℝ} (hx : 0 < x) :
    0 ≤ ThetaKernel.theta F x := by
  simpa only [RationalThetaBounds.poly, Finset.range_zero, Finset.sum_empty] using
    RationalThetaBounds.poly_le_theta hF 0 hx.le

theorem duration_bounds {F : ℝ} (hF : 1 < F) (N : ℕ) (A B : StateBox F)
    {a b : ℝ} (ha : a ∈ Icc A.lower.x A.upper.x) (hb : b ∈ Icc B.lower.x B.upper.x)
    (hAB : A.upper.x ≤ B.lower.x) (hden : ∀ n : ℕ, (n : ℝ) + 1 - F ≠ 0)
    (hratio : F * B.upper.x / ((N : ℝ) + 1) ≤ 1 / 2) :
    (∫ x in a..b, RationalScaleBounds.integrand F x) ∈
      Icc (durationLo N A B) (durationHi N A B) := by
  have hF0 := (ThetaKernel.parameter_pos hF).le
  have hr : F * B.lower.x / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left B.ordered hF0) (by positivity)).trans hratio
  have hlo := (RationalPairQuadrature.duration_bounds hF0 N A.upper.positive hAB
    A.upper.powerLo_pos B.lower.powerLo_pos A.upper.power B.lower.power hden hr).1
  have hhi := (RationalPairQuadrature.duration_bounds hF0 N A.lower.positive
    (A.ordered.trans (hAB.trans B.ordered)) A.lower.powerLo_pos B.upper.powerLo_pos
    A.lower.power B.upper.power hden hratio).2
  exact ⟨hlo.trans (integral_mono_positive (RationalScaleBounds.integrand_continuousOn F)
      (fun _ hx => scale_nonneg F hx) (A.lower.positive.trans_le ha.1) ha.2 hAB hb.1),
    (integral_mono_positive (RationalScaleBounds.integrand_continuousOn F)
      (fun _ hx => scale_nonneg F hx) A.lower.positive ha.1
      (ha.2.trans (hAB.trans hb.1)) hb.2).trans hhi⟩

theorem theta_bounds {F : ℝ} (hF : 1 < F) (N : ℕ) (A B : StateBox F)
    {a b : ℝ} (ha : a ∈ Icc A.lower.x A.upper.x) (hb : b ∈ Icc B.lower.x B.upper.x)
    (hAB : A.upper.x ≤ B.lower.x)
    (hratio : F * B.upper.x / ((N : ℝ) + 1) ≤ 1 / 2) :
    (∫ x in a..b, ThetaKernel.theta F x) ∈ Icc (thetaLo N A B) (thetaHi N A B) := by
  have hr : F * B.lower.x / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left B.ordered
      (ThetaKernel.parameter_pos hF).le) (by positivity)).trans hratio
  have hlo := (thetaIntegral_bounds hF N A.upper.positive.le hAB hr).1
  have hhi := (thetaIntegral_bounds hF N A.lower.positive.le
    (A.ordered.trans (hAB.trans B.ordered)) hratio).2
  exact ⟨hlo.trans (integral_mono_positive (ThetaKernel.theta_continuous hF).continuousOn
      (fun _ hx => theta_nonneg hF hx) (A.lower.positive.trans_le ha.1) ha.2 hAB hb.1),
    (integral_mono_positive (ThetaKernel.theta_continuous hF).continuousOn
      (fun _ hx => theta_nonneg hF hx) A.lower.positive ha.1
      (ha.2.trans (hAB.trans hb.1)) hb.2).trans hhi⟩

/-- Literal coupling as two signed actual pair areas, with qScale removed. -/
theorem coupling_eq_areas {F gamma a beta : ℝ} (_hF : 1 < F)
    (_hg : 0 < gamma) (_hga : gamma ≤ a) (_hab : a ≤ beta) (eta z12 z23 : ℝ) :
    CompatibleAreas.coupling F eta (NormalizedPairArea.gain F eta 1 (z12 + z23))
        (NormalizedPairArea.qScale F * z23) gamma a beta =
      PairArea.bandArea F eta 1 2 a beta (NormalizedPairArea.gain F eta 1 z12) -
      PairArea.bandArea F eta 2 3 gamma a (NormalizedPairArea.gain F eta 2 z23) := by
  unfold CompatibleAreas.coupling PairArea.bandArea
  rw [intervalIntegral.integral_symm gamma a, sub_eq_add_neg]
  congr 1
  · apply intervalIntegral.integral_congr
    intro y _
    unfold NormalizedPairArea.gain
    ring
  · congr 1
    apply intervalIntegral.integral_congr
    intro y _
    unfold CompatibleAreas.middleIncrement NormalizedPairArea.gain
    ring

/-- General premium and shape; the cost is not rescaled. -/
theorem coupling_eq {F gamma a beta : ℝ} (hF : 1 < F)
    (hg : 0 < gamma) (hga : gamma ≤ a) (hab : a ≤ beta) (eta z12 z23 : ℝ) :
    CompatibleAreas.coupling F eta (NormalizedPairArea.gain F eta 1 (z12 + z23))
        (NormalizedPairArea.qScale F * z23) gamma a beta =
      -z12 * (∫ x in a..beta, RationalScaleBounds.integrand F x) +
      z23 * (∫ x in gamma..a, RationalScaleBounds.integrand F x) +
      (eta - 3 / 2) * (∫ x in a..beta, ThetaKernel.theta F x) +
      (5 / 2 - eta) * (∫ x in gamma..a, ThetaKernel.theta F x) +
      3 / 2 * beta - 4 * a + 5 / 2 * gamma := by
  rw [coupling_eq_areas hF hg hga hab,
    RationalPairQuadrature.bandArea_eq hF (hg.trans_le hga) hab,
    RationalPairQuadrature.bandArea_eq hF hg hga]
  ring

def couplingLo {F : ℝ} (eta : ℝ) (N : ℕ) (Z12 Z23 : ℝ × ℝ)
    (G A B : StateBox F) : ℝ :=
  -Z12.2 * durationHi N A B + Z23.1 * durationLo N G A +
  min ((eta - 3 / 2) * thetaLo N A B) ((eta - 3 / 2) * thetaHi N A B) +
  min ((5 / 2 - eta) * thetaLo N G A) ((5 / 2 - eta) * thetaHi N G A) +
  3 / 2 * B.lower.x - 4 * A.upper.x + 5 / 2 * G.lower.x

def couplingHi {F : ℝ} (eta : ℝ) (N : ℕ) (Z12 Z23 : ℝ × ℝ)
    (G A B : StateBox F) : ℝ :=
  -Z12.1 * durationLo N A B + Z23.2 * durationHi N G A +
  max ((eta - 3 / 2) * thetaLo N A B) ((eta - 3 / 2) * thetaHi N A B) +
  max ((5 / 2 - eta) * thetaLo N G A) ((5 / 2 - eta) * thetaHi N G A) +
  3 / 2 * B.upper.x - 4 * A.lower.x + 5 / 2 * G.upper.x

private theorem nonneg_mul_bounds {cL c cU xL x xU : ℝ}
    (hcL : 0 ≤ cL) (hc : c ∈ Icc cL cU) (hx0 : 0 ≤ x) (hx : x ∈ Icc xL xU) :
    cL * xL ≤ c * x ∧ c * x ≤ cU * xU := by
  exact ⟨(mul_le_mul_of_nonneg_left hx.1 hcL).trans
      (mul_le_mul_of_nonneg_right hc.1 hx0),
    (mul_le_mul_of_nonneg_right hc.2 hx0).trans
      (mul_le_mul_of_nonneg_left hx.2 (hcL.trans (hc.1.trans hc.2)))⟩

/-- Entire moving endpoint/gain boxes are enclosed by finite expressions. -/
theorem coupling_bounds {F : ℝ} (hF : 1 < F) (eta : ℝ) (N : ℕ)
    (Z12 Z23 : ℝ × ℝ) (G A B : StateBox F)
    {z12 z23 gamma a beta : ℝ}
    (h12 : z12 ∈ Icc Z12.1 Z12.2) (h23 : z23 ∈ Icc Z23.1 Z23.2)
    (hg : gamma ∈ Icc G.lower.x G.upper.x) (ha : a ∈ Icc A.lower.x A.upper.x)
    (hb : beta ∈ Icc B.lower.x B.upper.x)
    (h12L : 0 ≤ Z12.1) (h23L : 0 ≤ Z23.1)
    (hGA : G.upper.x ≤ A.lower.x) (hAB : A.upper.x ≤ B.lower.x)
    (hden : ∀ n : ℕ, (n : ℝ) + 1 - F ≠ 0)
    (hratio : F * B.upper.x / ((N : ℝ) + 1) ≤ 1 / 2) :
    CompatibleAreas.coupling F eta (NormalizedPairArea.gain F eta 1 (z12 + z23))
      (NormalizedPairArea.qScale F * z23) gamma a beta ∈
      Icc (couplingLo eta N Z12 Z23 G A B) (couplingHi eta N Z12 Z23 G A B) := by
  have hg0 := G.lower.positive.trans_le hg.1
  have hga := hg.2.trans (hGA.trans ha.1)
  have hab := ha.2.trans (hAB.trans hb.1)
  have hra : F * A.upper.x / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hAB.trans B.ordered)
      (ThetaKernel.parameter_pos hF).le) (by positivity)).trans hratio
  have hD12 := duration_bounds hF N A B ha hb hAB hden hratio
  have hD23 := duration_bounds hF N G A hg ha hGA hden hra
  have hT12 := theta_bounds hF N A B ha hb hAB hratio
  have hT23 := theta_bounds hF N G A hg ha hGA hra
  have hnon (c d : ℝ) (hc : 0 < c) (hcd : c ≤ d) :
      0 ≤ ∫ x in c..d, RationalScaleBounds.integrand F x := by
    apply intervalIntegral.integral_nonneg hcd
    intro y hy
    exact scale_nonneg F (hc.trans_le hy.1)
  have hm12 := nonneg_mul_bounds h12L h12 (hnon a beta (hg0.trans_le hga) hab) hD12
  have hm23 := nonneg_mul_bounds h23L h23 (hnon gamma a hg0 hga) hD23
  have ht12 := constant_mul_bounds (eta - 3 / 2) hT12.1 hT12.2
  have ht23 := constant_mul_bounds (5 / 2 - eta) hT23.1 hT23.2
  rw [coupling_eq hF hg0 hga hab]
  constructor <;> dsimp only [couplingLo, couplingHi] <;>
    linarith [hm12.1, hm12.2, hm23.1, hm23.2, ht12.1, ht12.2, ht23.1, ht23.2,
      hg.1, hg.2, ha.1, ha.2, hb.1, hb.2]

end ItoPort.NormalizedCouplingBounds
