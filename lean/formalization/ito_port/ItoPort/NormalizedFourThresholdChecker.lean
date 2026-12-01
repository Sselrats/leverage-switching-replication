import ItoPort.NormalizedCouplingBounds
import ItoPort.NormalizedPairCertificate
import ItoPort.FourThresholdRootBoxes
import ItoPort.FourThresholdAreaBounds

/-!
# General-shape normalized boxes produce actual four-threshold control

Finite normalized curve signs locate all six actual roots. Finite coupling
bounds solve the literal shooting equation. Endpoint signed-area tests and
actual pair tubes supply all verification inequalities, then the existing
actual stochastic policy attains the full value. Gamma normalization is never
estimated or inserted into the cost.
-/
noncomputable section
namespace ItoPort.NormalizedFourThresholdChecker
open Switching CompatibleAreas Set
open NormalizedCouplingBounds

lemma gain_strictMono {F : ℝ} (hF : 1 < F) (eta i : ℝ) :
    StrictMono (NormalizedPairArea.gain F eta i) := by
  intro a b hab
  unfold NormalizedPairArea.gain
  linarith [mul_lt_mul_of_pos_left hab (NormalizedPairArea.qScale_pos hF)]

lemma gain_sub_scale (F eta i z w : ℝ) :
    NormalizedPairArea.gain F eta i z - NormalizedPairArea.qScale F * w =
      NormalizedPairArea.gain F eta i (z - w) := by
  unfold NormalizedPairArea.gain
  ring

lemma auxiliary_eq {F : ℝ} (hF : 1 < F) (eta cost : ℝ) :
    CertifiedNNTransition.auxiliary F eta cost =
      NormalizedPairArea.qScale F * NormalizedPairCertificate.value F cost eta 2 3 := by
  unfold CertifiedNNTransition.auxiliary CertifiedNNTransition.pairValue
  rw [NormalizedPairCertificate.actual_value_eq hF]
  unfold NormalizedPairArea.gain
  ring

/-- Four normalized curve signs, with endpoint power witnesses for later
coupling quadrature. These are scalar tests, not root hypotheses. -/
structure PairBox (F eta i j zLo zHi : ℝ) where
  lower : StateBox F
  upper : StateBox F
  lower_strict : lower.lower.x < lower.upper.x
  lower_peak : lower.upper.x < PairArea.peak eta i j
  upper_peak : PairArea.peak eta i j < upper.lower.x
  upper_strict : upper.lower.x < upper.upper.x
  lower_left : NormalizedPairArea.curve F eta i j lower.lower.x < zLo
  lower_right : zHi < NormalizedPairArea.curve F eta i j lower.upper.x
  upper_left : zHi < NormalizedPairArea.curve F eta i j upper.lower.x
  upper_right : NormalizedPairArea.curve F eta i j upper.upper.x < zLo

namespace PairBox
variable {F eta i j zLo zHi : ℝ} (P : PairBox F eta i j zLo zHi)
def toActualAt (hF : 1 < F) (gLo gHi : ℝ)
    (hLo : gLo = NormalizedPairArea.gain F eta i zLo)
    (hHi : gHi = NormalizedPairArea.gain F eta i zHi) :
    FourThresholdRootBoxes.PairBox F eta i j gLo gHi where
  lowerLo := P.lower.lower.x
  lowerHi := P.lower.upper.x
  upperLo := P.upper.lower.x
  upperHi := P.upper.upper.x
  lower_pos := P.lower.lower.positive
  lower_order := P.lower_strict
  lower_peak := P.lower_peak
  upper_peak := P.upper_peak
  upper_order := P.upper_strict
  lower_left := by
    rw [hLo, NormalizedPairArea.actual_curve_eq hF P.lower.lower.positive]
    exact gain_strictMono hF eta i P.lower_left
  lower_right := by
    rw [hHi, NormalizedPairArea.actual_curve_eq hF P.lower.upper.positive]
    exact gain_strictMono hF eta i P.lower_right
  upper_left := by
    rw [hHi, NormalizedPairArea.actual_curve_eq hF P.upper.lower.positive]
    exact gain_strictMono hF eta i P.upper_left
  upper_right := by
    rw [hLo, NormalizedPairArea.actual_curve_eq hF P.upper.upper.positive]
    exact gain_strictMono hF eta i P.upper_right

def toActual (hF : 1 < F) : FourThresholdRootBoxes.PairBox F eta i j
    (NormalizedPairArea.gain F eta i zLo) (NormalizedPairArea.gain F eta i zHi) :=
  P.toActualAt hF _ _ rfl rfl
end PairBox

structure Rectangle (F eta zLo zHi wLo wHi : ℝ) where
  pair23 : PairBox F eta 2 3 wLo wHi
  pair13 : PairBox F eta 1 3 zLo zHi
  pair12 : PairBox F eta 1 2 (zLo - wHi) (zHi - wLo)
  gamma_a : pair23.lower.upper.x ≤ pair13.lower.lower.x
  a_u : pair13.lower.upper.x ≤ pair12.lower.lower.x
  u_zeta : pair12.lower.upper.x ≤ pair23.upper.lower.x
  zeta_b : pair23.upper.upper.x ≤ pair13.upper.lower.x
  b_beta : pair13.upper.upper.x ≤ pair12.upper.lower.x

namespace Rectangle
variable {F eta zLo zHi wLo wHi : ℝ} (R : Rectangle F eta zLo zHi wLo wHi)
include R
def toActual (hF : 1 < F) : FourThresholdRootBoxes.Rectangle F eta
    (NormalizedPairArea.gain F eta 1 zLo) (NormalizedPairArea.gain F eta 1 zHi)
    (NormalizedPairArea.qScale F * wLo) (NormalizedPairArea.qScale F * wHi) where
  pair23 := R.pair23.toActual hF
  pair13 := R.pair13.toActual hF
  pair12 := R.pair12.toActualAt hF _ _ (gain_sub_scale _ _ _ _ _) (gain_sub_scale _ _ _ _ _)
  gamma_a := R.gamma_a
  a_u := R.a_u
  u_zeta := R.u_zeta
  zeta_b := R.zeta_b
  b_beta := R.b_beta

theorem ordered_at_cost (hF : 1 < F) (heta : 0 < eta) {cost z : ℝ}
    (hz : z ∈ Icc zLo zHi)
    (hw : NormalizedPairCertificate.value F cost eta 2 3 ∈ Icc wLo wHi) :
    FourThresholdShooting.Ordered F eta cost (NormalizedPairArea.gain F eta 1 z) := by
  apply (R.toActual hF).ordered_at_cost hF heta
  · exact ⟨(gain_strictMono hF eta 1).monotone hz.1,
      (gain_strictMono hF eta 1).monotone hz.2⟩
  · rw [auxiliary_eq hF]
    exact ⟨mul_le_mul_of_nonneg_left hw.1 (NormalizedPairArea.qScale_pos hF).le,
      mul_le_mul_of_nonneg_left hw.2 (NormalizedPairArea.qScale_pos hF).le⟩
end Rectangle

/-- All numerical obligations are finite scalar signs, actual pair tubes,
and finite-interval signed-area estimates. No shooting solution or policy
calibration is an input. -/
structure Certificate (F eta : ℝ) (N : ℕ) (cLo cHi : ℝ) where
  parameter : 1 < F
  premium : 0 < eta
  premium_le_two : eta ≤ 2
  cost_pos : 0 < cLo
  zLo : ℝ
  zHi : ℝ
  wLo : ℝ
  wHi : ℝ
  adjacentHi : ℝ
  zLo_pos : 0 < zLo
  gain_order : zLo < zHi
  pair12 : ∀ cost ∈ Icc cLo cHi,
    PairPremiumRegularity.Active F cost 1 2 eta ∧
      NormalizedPairCertificate.value F cost eta 1 2 ≤ adjacentHi
  pair23 : ∀ cost ∈ Icc cLo cHi,
    PairPremiumRegularity.Active F cost 2 3 eta ∧
      NormalizedPairCertificate.value F cost eta 2 3 ∈ Icc wLo wHi
  nn_le : adjacentHi + wHi ≤ zLo
  nonnegative : 0 ≤ wLo ∧ 0 ≤ zLo - wHi
  rectangle : Rectangle F eta zLo zHi wLo wHi
  low13 : PairBox F eta 1 3 zLo zLo
  low12 : PairBox F eta 1 2 (zLo - wHi) (zLo - wLo)
  high13 : PairBox F eta 1 3 zHi zHi
  high12 : PairBox F eta 1 2 (zHi - wHi) (zHi - wLo)
  low_geometry : rectangle.pair23.lower.upper.x ≤ low13.lower.lower.x ∧
    low13.lower.upper.x ≤ low12.upper.lower.x ∧
    F * low12.upper.upper.x / ((N : ℝ) + 1) ≤ 1 / 2
  high_geometry : rectangle.pair23.lower.upper.x ≤ high13.lower.lower.x ∧
    high13.lower.upper.x ≤ high12.upper.lower.x ∧
    F * high12.upper.upper.x / ((N : ℝ) + 1) ≤ 1 / 2
  nonresonant : ∀ n : ℕ, (n : ℝ) + 1 - F ≠ 0
  lowerQ : cHi < couplingLo eta N (zLo - wHi, zLo - wLo) (wLo, wHi)
    rectangle.pair23.lower low13.lower low12.upper
  upperQ : couplingHi eta N (zHi - wHi, zHi - wLo) (wLo, wHi)
    rectangle.pair23.lower high13.lower high12.upper < cLo
  outerLower : cHi ≤ PairArea.bandArea F eta 1 3 high13.lower.upper.x high13.upper.lower.x
    (NormalizedPairArea.gain F eta 1 zHi)
  outerTest : ℝ
  outerTest_le : outerTest ≤ zLo
  outerTest_left : outerTest ≤ NormalizedPairArea.curve F eta 1 3 low13.lower.lower.x
  outerTest_right : outerTest ≤ NormalizedPairArea.curve F eta 1 3 low13.upper.upper.x
  outerUpper : PairArea.bandArea F eta 1 3 low13.lower.lower.x low13.upper.upper.x
    (NormalizedPairArea.gain F eta 1 outerTest) ≤ 2 * cLo

/-- The actual calibrated scalar and all deterministic verification facts. -/
structure Calibration (F eta cost z : ℝ) : Prop where
  ordered : FourThresholdShooting.Ordered F eta cost (NormalizedPairArea.gain F eta 1 z)
  adjacent_lt : CertifiedNNTransition.gain F eta cost < NormalizedPairArea.gain F eta 1 z
  coupling : FourThresholdShooting.Q F eta cost (NormalizedPairArea.gain F eta 1 z) = cost
  area23 : CompatibleAreas.area23 F eta (CertifiedNNTransition.auxiliary F eta cost)
    (CertifiedNNTransition.gamma F eta cost) (CertifiedNNTransition.zeta F eta cost) = 2 * cost
  fourBounds : CompatibleAreas.FourBounds F eta cost (NormalizedPairArea.gain F eta 1 z)
    (CertifiedNNTransition.auxiliary F eta cost) (CertifiedNNTransition.gamma F eta cost)
    (FourThresholdShooting.a F eta cost (NormalizedPairArea.gain F eta 1 z))
    (FourThresholdShooting.u F eta cost (NormalizedPairArea.gain F eta 1 z))
    (CertifiedNNTransition.zeta F eta cost)
    (FourThresholdShooting.b F eta cost (NormalizedPairArea.gain F eta 1 z))
    (FourThresholdShooting.beta F eta cost (NormalizedPairArea.gain F eta 1 z))

namespace Certificate
variable {F eta cLo cHi cost : ℝ} {N : ℕ} (C : Certificate F eta N cLo cHi)
include C

private theorem aux_bounds (hc : cost ∈ Icc cLo cHi) :
    CertifiedNNTransition.auxiliary F eta cost ∈
      Icc (NormalizedPairArea.qScale F * C.wLo) (NormalizedPairArea.qScale F * C.wHi) := by
  rw [auxiliary_eq C.parameter]
  have hw := (C.pair23 cost hc).2
  exact ⟨mul_le_mul_of_nonneg_left hw.1 (NormalizedPairArea.qScale_pos C.parameter).le,
    mul_le_mul_of_nonneg_left hw.2 (NormalizedPairArea.qScale_pos C.parameter).le⟩

theorem ordered_actual (hc : cost ∈ Icc cLo cHi) {g : ℝ}
    (hg : g ∈ Icc (NormalizedPairArea.gain F eta 1 C.zLo)
      (NormalizedPairArea.gain F eta 1 C.zHi)) : FourThresholdShooting.Ordered F eta cost g :=
  (C.rectangle.toActual C.parameter).ordered_at_cost C.parameter C.premium hg (C.aux_bounds hc)

private theorem adjacent_le (hc : cost ∈ Icc cLo cHi) :
    CertifiedNNTransition.gain F eta cost ≤ NormalizedPairArea.gain F eta 1 C.zLo := by
  have hn := (C.pair12 cost hc).2
  have hw := (C.pair23 cost hc).2.2
  have hz : NormalizedPairCertificate.value F cost eta 1 2 +
      NormalizedPairCertificate.value F cost eta 2 3 ≤ C.zLo :=
    (add_le_add hn hw).trans C.nn_le
  have hh := (gain_strictMono C.parameter eta 1).monotone hz
  convert hh using 1
  unfold CertifiedNNTransition.gain CertifiedNNTransition.pairValue
  rw [NormalizedPairCertificate.actual_value_eq C.parameter,
    auxiliary_eq C.parameter]
  unfold NormalizedPairArea.gain
  ring

private theorem endpoint_bounds (hc : cost ∈ Icc cLo cHi) {z : ℝ}
    (hz : z ∈ Icc C.zLo C.zHi)
    (P13 : PairBox F eta 1 3 z z)
    (P12 : PairBox F eta 1 2 (z - C.wHi) (z - C.wLo))
    (hgeo : C.rectangle.pair23.lower.upper.x ≤ P13.lower.lower.x ∧
      P13.lower.upper.x ≤ P12.upper.lower.x ∧
      F * P12.upper.upper.x / ((N : ℝ) + 1) ≤ 1 / 2) :
    FourThresholdShooting.Q F eta cost (NormalizedPairArea.gain F eta 1 z) ∈
      Icc (couplingLo eta N (z - C.wHi, z - C.wLo) (C.wLo, C.wHi)
        C.rectangle.pair23.lower P13.lower P12.upper)
      (couplingHi eta N (z - C.wHi, z - C.wLo) (C.wLo, C.wHi)
        C.rectangle.pair23.lower P13.lower P12.upper) := by
  let w := NormalizedPairCertificate.value F cost eta 2 3
  have hw : w ∈ Icc C.wLo C.wHi := (C.pair23 cost hc).2
  have hg : NormalizedPairArea.gain F eta 1 z ∈
      Icc (NormalizedPairArea.gain F eta 1 C.zLo) (NormalizedPairArea.gain F eta 1 C.zHi) :=
    ⟨(gain_strictMono C.parameter eta 1).monotone hz.1,
      (gain_strictMono C.parameter eta 1).monotone hz.2⟩
  have hboxes := (C.rectangle.toActual C.parameter).actual_boxes C.parameter C.premium hg
    (C.aux_bounds hc)
  have hγ : CertifiedNNTransition.gamma F eta cost ∈
      Icc C.rectangle.pair23.lower.lower.x C.rectangle.pair23.lower.upper.x := hboxes.1
  have hA := ((P13.toActual C.parameter).lower_spec C.parameter C.premium
    (by norm_num) (by norm_num) (show NormalizedPairArea.gain F eta 1 z ∈
      Icc (NormalizedPairArea.gain F eta 1 z) (NormalizedPairArea.gain F eta 1 z) from
        ⟨le_rfl, le_rfl⟩)).1
  have h12 : z - w ∈ Icc (z - C.wHi) (z - C.wLo) :=
    ⟨sub_le_sub le_rfl hw.2, sub_le_sub le_rfl hw.1⟩
  have hB := ((P12.toActual C.parameter).upper_spec C.parameter C.premium
    (by norm_num) (by norm_num)
      (show NormalizedPairArea.gain F eta 1 (z-w) ∈
        Icc (NormalizedPairArea.gain F eta 1 (z-C.wHi))
          (NormalizedPairArea.gain F eta 1 (z-C.wLo)) from
        ⟨(gain_strictMono C.parameter eta 1).monotone h12.1,
          (gain_strictMono C.parameter eta 1).monotone h12.2⟩)).1
  have hβ : FourThresholdShooting.beta F eta cost (NormalizedPairArea.gain F eta 1 z) ∈
      Icc P12.upper.lower.x P12.upper.upper.x := by
    unfold FourThresholdShooting.beta
    rw [auxiliary_eq C.parameter, gain_sub_scale]
    exact ⟨hB.1.le, hB.2.le⟩
  have hh := coupling_bounds C.parameter eta N (z-C.wHi,z-C.wLo) (C.wLo,C.wHi)
    C.rectangle.pair23.lower P13.lower P12.upper h12 hw hγ
    (show FourThresholdShooting.a F eta cost (NormalizedPairArea.gain F eta 1 z) ∈
      Icc P13.lower.lower.x P13.lower.upper.x from ⟨hA.1.le,hA.2.le⟩) hβ
    (by linarith [C.nonnegative.2, hz.1]) C.nonnegative.1
    hgeo.1 hgeo.2.1 C.nonresonant hgeo.2.2
  unfold FourThresholdShooting.Q
  rw [auxiliary_eq C.parameter]
  simpa only [sub_add_cancel] using hh

private theorem base_lt : max (PairCost.meanReward eta 1) (PairCost.meanReward eta 3) <
    NormalizedPairArea.gain F eta 1 C.zLo := by
  have hhold : PairCost.meanReward eta 3 ≤ PairCost.meanReward eta 1 := by
    unfold PairCost.meanReward
    nlinarith [C.premium_le_two]
  rw [max_eq_left hhold]
  unfold NormalizedPairArea.gain
  exact lt_add_of_pos_right _ (mul_pos (NormalizedPairArea.qScale_pos C.parameter) C.zLo_pos)

private theorem outer_areas :
    cHi ≤ PairArea.area F eta 1 3 (NormalizedPairArea.gain F eta 1 C.zHi) ∧
    PairArea.area F eta 1 3 (NormalizedPairArea.gain F eta 1 C.zLo) ≤ 2 * cLo := by
  have hgain := gain_strictMono C.parameter eta 1
  constructor
  · exact C.outerLower.trans (CertifiedPairBrackets.bandArea_le_area C.parameter C.premium
      (by norm_num) (by norm_num) (C.base_lt.trans (hgain C.gain_order))
      C.high13.lower.upper.positive (C.high13.lower_peak.trans C.high13.upper_peak).le)
  · apply le_trans (CertifiedPairBrackets.area_le_bandArea C.parameter C.premium
      (by norm_num) (by norm_num) C.low13.lower.lower.positive
      (C.low13.lower_strict.trans C.low13.lower_peak).le
      (C.low13.upper_peak.trans C.low13.upper_strict).le (hgain.monotone C.outerTest_le)
      (by rw [NormalizedPairArea.actual_curve_eq C.parameter C.low13.lower.lower.positive]
          exact hgain.monotone C.outerTest_left)
      (by rw [NormalizedPairArea.actual_curve_eq C.parameter C.low13.lower.lower.positive]
          exact (hgain C.low13.lower_left).le)
      (by rw [NormalizedPairArea.actual_curve_eq C.parameter C.low13.upper.upper.positive]
          exact hgain.monotone C.outerTest_right)
      (by rw [NormalizedPairArea.actual_curve_eq C.parameter C.low13.upper.upper.positive]
          exact (hgain C.low13.upper_right).le)) C.outerUpper

/-- The finite certificate constructs a calibrated actual gain strictly above
the actual adjacent strategy gain, in the requested normalized scalar interval. -/
theorem calibrated (hc : cost ∈ Icc cLo cHi) :
    ∃ z ∈ Ioo C.zLo C.zHi, Calibration F eta cost z := by
  have hlo := C.endpoint_bounds hc ⟨le_rfl,C.gain_order.le⟩ C.low13 C.low12 C.low_geometry
  have hhi := C.endpoint_bounds hc ⟨C.gain_order.le,le_rfl⟩ C.high13 C.high12 C.high_geometry
  have hleft : cost < FourThresholdShooting.Q F eta cost (NormalizedPairArea.gain F eta 1 C.zLo) :=
    hc.2.trans_lt (C.lowerQ.trans_le hlo.1)
  have hright : FourThresholdShooting.Q F eta cost (NormalizedPairArea.gain F eta 1 C.zHi) < cost :=
    (hhi.2.trans_lt C.upperQ).trans_le hc.1
  obtain ⟨g,hg,_⟩ := FourThresholdShooting.exists_unique_gain
    (gain_strictMono C.parameter eta 1 C.gain_order) (fun _ hg => C.ordered_actual hc hg) hleft hright
  let z := (g - PairCost.meanReward eta 1) / NormalizedPairArea.qScale F
  have he : NormalizedPairArea.gain F eta 1 z = g := by
    unfold NormalizedPairArea.gain z
    field_simp [(NormalizedPairArea.qScale_pos C.parameter).ne']
    ring
  have hz : z ∈ Ioo C.zLo C.zHi := by
    constructor
    · apply (gain_strictMono C.parameter eta 1).lt_iff_lt.mp
      rw [he]
      exact hg.1.1
    · apply (gain_strictMono C.parameter eta 1).lt_iff_lt.mp
      rw [he]
      exact hg.1.2
  have hgcc := show g ∈ Icc (NormalizedPairArea.gain F eta 1 C.zLo)
      (NormalizedPairArea.gain F eta 1 C.zHi) from ⟨hg.1.1.le,hg.1.2.le⟩
  have ho := C.ordered_actual hc hgcc
  have hcost := C.cost_pos.trans_le hc.1
  have hpeak : NormalizedPairArea.gain F eta 1 C.zHi ≤
      PairArea.curve F eta 1 3 (PairArea.peak eta 1 3) :=
    (C.high13.toActual C.parameter).lower_right.le.trans
      (PairArea.curve_le_peak C.parameter C.premium (by norm_num) (by norm_num)
        C.high13.lower.upper.positive.le)
  have h13 := FourThresholdAreaBounds.area13_bounds ho hgcc hc C.base_lt hpeak
    C.outer_areas.1 C.outer_areas.2
  have hng := (C.adjacent_le hc).trans_lt hg.1.1
  have h23 := FourThresholdShooting.area23_eq hcost (C.pair23 cost hc).1 ho
  have hf := FourThresholdShooting.fourBounds_of_area_bounds hcost (C.pair23 cost hc).1 ho hg.2 h13
    (FourThresholdShooting.area12_le_of_adjacent_gain_le hcost (C.pair12 cost hc).1 ho hng.le)
  refine ⟨z,hz,?_⟩
  rw [← he] at ho hng hg hf
  exact ⟨ho,hng,hg.2,h23,hf⟩

end Certificate

end ItoPort.NormalizedFourThresholdChecker
