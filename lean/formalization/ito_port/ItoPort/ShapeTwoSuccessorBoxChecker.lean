import ItoPort.ShapeTwoPairBoxChecker
import ItoPort.FourThresholdRootBoxes
import ItoPort.FourThresholdAreaBounds
import ItoPort.ShapeTwoResidualBounds

/-!
# Soundness of certified successor shooting boxes

A certificate contains checked pair tubes, finite curve-sign root boxes,
finite coupling endpoint bounds, and certified outer-area endpoint bounds.
The area bounds are deliberately exposed as intermediate analytic facts;
generated instances discharge them by finite Taylor/logarithm arithmetic.
No actual shooting gain, full-value equality, or policy calibration is an
input. Those are constructed by the soundness theorem for every cost in a box.
-/

noncomputable section
namespace ItoPort.ShapeTwoSuccessorBoxChecker
open Switching CompatibleAreas Set
open FourThresholdRootBoxes FourThresholdShooting ShapeTwoResidualBounds

structure Certificate (N M : ℕ) (cL cU : ℝ) where
  p12 : ShapeTwoPairBoxChecker.Data
  p23 : ShapeTwoPairBoxChecker.Data
  p12_valid : p12.Valid N M 1 2 cL cU
  p23_valid : p23.Valid N M 2 3 cL cU
  gL : ℝ
  gU : ℝ
  gain_order : gL < gU
  nn_le : p12.gainHi + p23.gainHi - 1 ≤ gL
  rectangle : Rectangle 2 (3 / 2) gL gU (p23.gainLo - 1) (p23.gainHi - 1)
  low13 : PairBox 2 (3 / 2) 1 3 gL gL
  low12 : PairBox 2 (3 / 2) 1 2 (gL - (p23.gainHi - 1)) (gL - (p23.gainLo - 1))
  high13 : PairBox 2 (3 / 2) 1 3 gU gU
  high12 : PairBox 2 (3 / 2) 1 2 (gU - (p23.gainHi - 1)) (gU - (p23.gainLo - 1))
  low_geometry : p23.lowerHi ≤ low13.lowerLo ∧ low13.lowerHi ≤ low12.upperLo ∧
    2 * low12.upperHi / ((N : ℝ) + 1) ≤ 1 / 2
  high_geometry : p23.lowerHi ≤ high13.lowerLo ∧ high13.lowerHi ≤ high12.upperLo ∧
    2 * high12.upperHi / ((N : ℝ) + 1) ≤ 1 / 2
  lowerQ : cU < couplingBoxLower N M
    (gL - (p23.gainHi - 1), gL - (p23.gainLo - 1)) p23.gainBox
    p23.lowerBox (low13.lowerLo, low13.lowerHi) (low12.upperLo, low12.upperHi)
  upperQ : couplingBoxUpper N M
    (gU - (p23.gainHi - 1), gU - (p23.gainLo - 1)) p23.gainBox
    p23.lowerBox (high13.lowerLo, high13.lowerHi) (high12.upperLo, high12.upperHi) < cL
  outerAreas : cU ≤ PairArea.area 2 (3 / 2) 1 3 gU ∧
    PairArea.area 2 (3 / 2) 1 3 gL ≤ 2 * cL

namespace Certificate
variable {N M : ℕ} {cL cU c : ℝ} (C : Certificate N M cL cU)
include C

private theorem pair_bounds (hc : c ∈ Icc cL cU) :
    PairPremiumRegularity.Active 2 c 1 2 (3 / 2) ∧
    PairPremiumRegularity.Active 2 c 2 3 (3 / 2) ∧
    CertifiedNNTransition.gain 2 (3 / 2) c ≤ C.gL ∧
    CertifiedNNTransition.auxiliary 2 (3 / 2) c ∈ Icc (C.p23.gainLo - 1) (C.p23.gainHi - 1) ∧
    CertifiedNNTransition.gamma 2 (3 / 2) c ∈ Icc C.p23.lowerLo C.p23.lowerHi := by
  have h12 := C.p12_valid.certifies c hc
  have h23 := C.p23_valid.certifies c hc
  refine ⟨h12.1, h23.1, ?_, ?_, h23.2.2.1⟩
  · unfold CertifiedNNTransition.gain CertifiedNNTransition.auxiliary CertifiedNNTransition.pairValue
    norm_num [PairCost.meanReward]
    linarith [h12.2.1.2, h23.2.1.2, C.nn_le]
  · unfold CertifiedNNTransition.auxiliary CertifiedNNTransition.pairValue
    norm_num [PairCost.meanReward]
    exact h23.2.1

/-- The actual six moving roots are ordered throughout the shooting interval. -/
theorem ordered (hc : c ∈ Icc cL cU) {g : ℝ} (hg : g ∈ Icc C.gL C.gU) :
    Ordered 2 (3 / 2) c g :=
  C.rectangle.ordered_at_cost (by norm_num) (by norm_num) hg (C.pair_bounds hc).2.2.2.1

private theorem endpoint_bounds (hc : c ∈ Icc cL cU) {g : ℝ} (hg : C.gL ≤ g)
    (P13 : PairBox 2 (3 / 2) 1 3 g g)
    (P12 : PairBox 2 (3 / 2) 1 2 (g - (C.p23.gainHi - 1)) (g - (C.p23.gainLo - 1)))
    (hgeo : C.p23.lowerHi ≤ P13.lowerLo ∧ P13.lowerHi ≤ P12.upperLo ∧
      2 * P12.upperHi / ((N : ℝ) + 1) ≤ 1 / 2) :
    couplingBoxLower N M (g - (C.p23.gainHi - 1), g - (C.p23.gainLo - 1)) C.p23.gainBox
      C.p23.lowerBox (P13.lowerLo, P13.lowerHi) (P12.upperLo, P12.upperHi) ≤ Q 2 (3 / 2) c g ∧
    Q 2 (3 / 2) c g ≤
      couplingBoxUpper N M (g - (C.p23.gainHi - 1), g - (C.p23.gainLo - 1)) C.p23.gainBox
        C.p23.lowerBox (P13.lowerLo, P13.lowerHi) (P12.upperLo, P12.upperHi) := by
  let k := CertifiedNNTransition.auxiliary 2 (3 / 2) c
  have hb := C.pair_bounds hc
  have hk : k ∈ Icc (C.p23.gainLo - 1) (C.p23.gainHi - 1) := hb.2.2.2.1
  have h12 : g - k ∈ Icc (g - (C.p23.gainHi - 1)) (g - (C.p23.gainLo - 1)) :=
    ⟨sub_le_sub le_rfl hk.2, sub_le_sub le_rfl hk.1⟩
  have h23 : k + 1 ∈ Icc C.p23.gainLo C.p23.gainHi := by
    constructor <;> linarith [hk.1, hk.2]
  have ha := (P13.lower_spec (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (show g ∈ Icc g g from ⟨le_rfl, le_rfl⟩)).1
  have ha' : a 2 (3 / 2) c g ∈ Icc P13.lowerLo P13.lowerHi := ⟨ha.1.le, ha.2.le⟩
  have hβ := (P12.upper_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) h12).1
  have hβ' : beta 2 (3 / 2) c g ∈ Icc P12.upperLo P12.upperHi := ⟨hβ.1.le, hβ.2.le⟩
  have hp12 : 1 < C.p12.gainLo := by
    have hh := C.p12_valid.parameters.2.2.2.1
    norm_num [PairCost.meanReward] at hh
    exact hh
  have hp23 : 1 < C.p23.gainLo := by
    have hh := C.p23_valid.parameters.2.2.2.1
    norm_num [PairCost.meanReward] at hh
    exact hh
  have h12L : 1 ≤ g - (C.p23.gainHi - 1) := by
    linarith [C.nn_le, C.p12_valid.parameters.2.2.2.2.1]
  have hh := coupling_box_bounds N M
    (G12 := (g - (C.p23.gainHi - 1), g - (C.p23.gainLo - 1)))
    (G23 := C.p23.gainBox) (gammaBox := C.p23.lowerBox)
    (aBox := (P13.lowerLo, P13.lowerHi)) (betaBox := (P12.upperLo, P12.upperHi))
    h12 h23 hb.2.2.2.2 ha' hβ'
    h12L hp23.le C.p23_valid.geometry.1 hgeo.1 hgeo.2.1 hgeo.2.2
  have he : g - k + (k + 1) - 1 = g := by ring
  rw [he, add_sub_cancel_right] at hh
  exact hh

/-- A certified box constructs a unique coupling root; the gain lies above
the actual adjacent gain and satisfies every full verification inequality. -/
theorem calibrated (hc : c ∈ Icc cL cU) :
    ∃ g, CertifiedNNTransition.gain 2 (3 / 2) c < g ∧ Ordered 2 (3 / 2) c g ∧
      Q 2 (3 / 2) c g = c ∧
      area23 2 (3 / 2) (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (CertifiedNNTransition.zeta 2 (3 / 2) c) = 2 * c ∧
      FourBounds 2 (3 / 2) c g (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (a 2 (3 / 2) c g) (u 2 (3 / 2) c g)
        (CertifiedNNTransition.zeta 2 (3 / 2) c) (b 2 (3 / 2) c g) (beta 2 (3 / 2) c g) := by
  have hlo := C.endpoint_bounds hc le_rfl C.low13 C.low12 C.low_geometry
  have hhi := C.endpoint_bounds hc C.gain_order.le C.high13 C.high12 C.high_geometry
  have hleft : c < Q 2 (3 / 2) c C.gL := hc.2.trans_lt (C.lowerQ.trans_le hlo.1)
  have hright : Q 2 (3 / 2) c C.gU < c := (hhi.2.trans_lt C.upperQ).trans_le hc.1
  obtain ⟨g, hg, _⟩ := exists_unique_gain C.gain_order (fun _ h => C.ordered hc h) hleft hright
  have hgbox : g ∈ Icc C.gL C.gU := ⟨hg.1.1.le, hg.1.2.le⟩
  have ho := C.ordered hc hgbox
  have hpb := C.pair_bounds hc
  have hcp : 0 < c := C.p23_valid.parameters.2.2.1.trans_le hc.1
  have hbase : max (PairCost.meanReward (3 / 2) 1) (PairCost.meanReward (3 / 2) 3) < C.gL := by
    have hp12 : 1 < C.p12.gainLo := by
      have hh := C.p12_valid.parameters.2.2.2.1
      norm_num [PairCost.meanReward] at hh
      exact hh
    have hp23 : 1 < C.p23.gainLo := by
      have hh := C.p23_valid.parameters.2.2.2.1
      norm_num [PairCost.meanReward] at hh
      exact hh
    norm_num [PairCost.meanReward]
    linarith [C.nn_le, C.p12_valid.parameters.2.2.2.2.1,
      C.p23_valid.parameters.2.2.2.2.1]
  have hpeak : C.gU ≤ PairArea.curve 2 (3 / 2) 1 3 (PairArea.peak (3 / 2) 1 3) :=
    C.high13.lower_right.le.trans (PairArea.curve_le_peak (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (C.high13.lower_pos.trans C.high13.lower_order).le)
  have h13 := FourThresholdAreaBounds.area13_bounds ho hgbox hc hbase hpeak
    C.outerAreas.1 C.outerAreas.2
  have hng : CertifiedNNTransition.gain 2 (3 / 2) c < g := hpb.2.2.1.trans_lt hg.1.1
  exact ⟨g, hng, ho, hg.2, area23_eq hcp hpb.2.1 ho,
    fourBounds_of_area_bounds hcp hpb.2.1 ho hg.2 h13
      (area12_le_of_adjacent_gain_le hcp hpb.1 ho hng.le)⟩

end Certificate


/-- A successor rectangle using the analytically proved positive adjacent
residual as its lower endpoint. Only the upper coupling is tested numerically. -/
structure PositiveCertificate (N M : ℕ) (cL cU : ℝ) where
  p12 : ShapeTwoPairBoxChecker.Data
  p23 : ShapeTwoPairBoxChecker.Data
  p12_valid : p12.Valid N M 1 2 cL cU
  p23_valid : p23.Valid N M 2 3 cL cU
  gU : ℝ
  nn_le : p12.gainHi + p23.gainHi - 1 ≤ gU
  rectangle : Rectangle 2 (3 / 2) (p12.gainLo + p23.gainLo - 1) gU
    (p23.gainLo - 1) (p23.gainHi - 1)
  high13 : PairBox 2 (3 / 2) 1 3 gU gU
  high12 : PairBox 2 (3 / 2) 1 2 (gU - (p23.gainHi - 1)) (gU - (p23.gainLo - 1))
  high_geometry : p23.lowerHi ≤ high13.lowerLo ∧ high13.lowerHi ≤ high12.upperLo ∧
    2 * high12.upperHi / ((N : ℝ) + 1) ≤ 1 / 2
  upperQ : couplingBoxUpper N M
    (gU - (p23.gainHi - 1), gU - (p23.gainLo - 1)) p23.gainBox
    p23.lowerBox (high13.lowerLo, high13.lowerHi) (high12.upperLo, high12.upperHi) < cL
  outerAreas : cU ≤ PairArea.area 2 (3 / 2) 1 3 gU ∧
    PairArea.area 2 (3 / 2) 1 3 (p12.gainLo + p23.gainLo - 1) ≤ 2 * cL

namespace PositiveCertificate
variable {N M : ℕ} {cL cU c : ℝ} (C : PositiveCertificate N M cL cU)
include C

private theorem gain_bounds (hc : c ∈ Icc cL cU) :
    CertifiedNNTransition.gain 2 (3 / 2) c ∈
      Icc (C.p12.gainLo + C.p23.gainLo - 1) C.gU := by
  have h12 := (C.p12_valid.certifies c hc).2.1
  have h23 := (C.p23_valid.certifies c hc).2.1
  unfold CertifiedNNTransition.gain CertifiedNNTransition.auxiliary CertifiedNNTransition.pairValue
  norm_num [PairCost.meanReward]
  constructor <;> linarith [h12.1, h12.2, h23.1, h23.2, C.nn_le]

private theorem aux_bounds (hc : c ∈ Icc cL cU) :
    CertifiedNNTransition.auxiliary 2 (3 / 2) c ∈ Icc (C.p23.gainLo - 1) (C.p23.gainHi - 1) := by
  have h := (C.p23_valid.certifies c hc).2.1
  unfold CertifiedNNTransition.auxiliary CertifiedNNTransition.pairValue
  norm_num [PairCost.meanReward]
  exact h

theorem ordered (hc : c ∈ Icc cL cU) {g : ℝ}
    (hg : g ∈ Icc (C.p12.gainLo + C.p23.gainLo - 1) C.gU) : Ordered 2 (3 / 2) c g :=
  C.rectangle.ordered_at_cost (by norm_num) (by norm_num) hg (C.aux_bounds hc)

private theorem upperQ_lt (hc : c ∈ Icc cL cU) : Q 2 (3 / 2) c C.gU < c := by
  let k := CertifiedNNTransition.auxiliary 2 (3 / 2) c
  have hk : k ∈ Icc (C.p23.gainLo - 1) (C.p23.gainHi - 1) := C.aux_bounds hc
  have h12 : C.gU - k ∈ Icc (C.gU - (C.p23.gainHi - 1)) (C.gU - (C.p23.gainLo - 1)) :=
    ⟨sub_le_sub le_rfl hk.2, sub_le_sub le_rfl hk.1⟩
  have h23 : k + 1 ∈ Icc C.p23.gainLo C.p23.gainHi := by
    constructor <;> linarith [hk.1, hk.2]
  have hγ : CertifiedNNTransition.gamma 2 (3 / 2) c ∈ Icc C.p23.lowerLo C.p23.lowerHi :=
    (C.p23_valid.certifies c hc).2.2.1
  have ha := (C.high13.lower_spec (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (show C.gU ∈ Icc C.gU C.gU from ⟨le_rfl, le_rfl⟩)).1
  have ha' : a 2 (3 / 2) c C.gU ∈ Icc C.high13.lowerLo C.high13.lowerHi := ⟨ha.1.le, ha.2.le⟩
  have hβ := (C.high12.upper_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) h12).1
  have hβ' : beta 2 (3 / 2) c C.gU ∈ Icc C.high12.upperLo C.high12.upperHi := ⟨hβ.1.le, hβ.2.le⟩
  have hp12 : 1 < C.p12.gainLo := by
    have hh := C.p12_valid.parameters.2.2.2.1
    norm_num [PairCost.meanReward] at hh
    exact hh
  have hp23 : 1 < C.p23.gainLo := by
    have hh := C.p23_valid.parameters.2.2.2.1
    norm_num [PairCost.meanReward] at hh
    exact hh
  have h12L : 1 ≤ C.gU - (C.p23.gainHi - 1) := by
    linarith [C.nn_le, C.p12_valid.parameters.2.2.2.2.1]
  have hh := coupling_box_bounds N M
    (G12 := (C.gU - (C.p23.gainHi - 1), C.gU - (C.p23.gainLo - 1)))
    (G23 := C.p23.gainBox) (gammaBox := C.p23.lowerBox)
    (aBox := (C.high13.lowerLo, C.high13.lowerHi))
    (betaBox := (C.high12.upperLo, C.high12.upperHi)) h12 h23 hγ ha' hβ'
    h12L hp23.le C.p23_valid.geometry.1 C.high_geometry.1 C.high_geometry.2.1 C.high_geometry.2.2
  have he : C.gU - k + (k + 1) - 1 = C.gU := by ring
  rw [he, add_sub_cancel_right] at hh
  exact (hh.2.trans_lt C.upperQ).trans_le hc.1

/-- Positive actual adjacent residual and the finite upper certificate
construct the actual fully calibrated successor at each cost in the box. -/
theorem calibrated (hc : c ∈ Icc cL cU)
    (hr : 0 < CertifiedNNTransition.residual 2 (3 / 2) c) :
    ∃ g, CertifiedNNTransition.gain 2 (3 / 2) c < g ∧ Ordered 2 (3 / 2) c g ∧
      Q 2 (3 / 2) c g = c ∧
      area23 2 (3 / 2) (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (CertifiedNNTransition.zeta 2 (3 / 2) c) = 2 * c ∧
      FourBounds 2 (3 / 2) c g (CertifiedNNTransition.auxiliary 2 (3 / 2) c)
        (CertifiedNNTransition.gamma 2 (3 / 2) c) (a 2 (3 / 2) c g) (u 2 (3 / 2) c g)
        (CertifiedNNTransition.zeta 2 (3 / 2) c) (b 2 (3 / 2) c g) (beta 2 (3 / 2) c g) := by
  have hN := C.gain_bounds hc
  have hleft : c < Q 2 (3 / 2) c (CertifiedNNTransition.gain 2 (3 / 2) c) := by
    rw [Q_at_adjacent_gain]
    linarith
  have hright := C.upperQ_lt hc
  have hNHi : CertifiedNNTransition.gain 2 (3 / 2) c < C.gU :=
    lt_of_le_of_ne hN.2 (by intro he; rw [he] at hleft; exact (not_lt_of_ge hright.le) hleft)
  have ho : ∀ g ∈ Icc (CertifiedNNTransition.gain 2 (3 / 2) c) C.gU,
      Ordered 2 (3 / 2) c g := fun g hg => C.ordered hc ⟨hN.1.trans hg.1, hg.2⟩
  obtain ⟨g, hg, _⟩ := exists_unique_gain hNHi ho hleft hright
  have hgbox : g ∈ Icc (C.p12.gainLo + C.p23.gainLo - 1) C.gU :=
    ⟨hN.1.trans hg.1.1.le, hg.1.2.le⟩
  have horder := C.ordered hc hgbox
  have hcp := C.p23_valid.parameters.2.2.1.trans_le hc.1
  have h12 := (C.p12_valid.certifies c hc).1
  have h23 := (C.p23_valid.certifies c hc).1
  have hbase : max (PairCost.meanReward (3 / 2) 1) (PairCost.meanReward (3 / 2) 3) <
      C.p12.gainLo + C.p23.gainLo - 1 := by
    have hh12 := C.p12_valid.parameters.2.2.2.1
    have hh23 := C.p23_valid.parameters.2.2.2.1
    norm_num [PairCost.meanReward] at hh12 hh23 ⊢
    linarith
  have hp : C.gU ≤ PairArea.curve 2 (3 / 2) 1 3 (PairArea.peak (3 / 2) 1 3) :=
    C.high13.lower_right.le.trans (PairArea.curve_le_peak (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (C.high13.lower_pos.trans C.high13.lower_order).le)
  have h13 := FourThresholdAreaBounds.area13_bounds horder hgbox hc hbase hp
    C.outerAreas.1 C.outerAreas.2
  exact ⟨g, hg.1.1, horder, hg.2, area23_eq hcp h23 horder,
    fourBounds_of_area_bounds hcp h23 horder hg.2 h13
      (area12_le_of_adjacent_gain_le hcp h12 horder hg.1.1.le)⟩

end PositiveCertificate
end ItoPort.ShapeTwoSuccessorBoxChecker
