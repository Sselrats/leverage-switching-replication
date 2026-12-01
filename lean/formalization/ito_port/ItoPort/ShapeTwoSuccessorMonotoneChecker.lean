import ItoPort.ShapeTwoPairBoxChecker
import ItoPort.FourThresholdRootBoxes
import ItoPort.ShapeTwoResidualBounds

/-!
# Finite certification of the adjacent residual slope beyond the NN contact

Actual optimal pair tubes and a finite outer-root box provide all six roots.
Five rational duration comparisons prove the actual positive cost derivative;
no residual sign, derivative, or stochastic conclusion is assumed.
-/
noncomputable section
namespace ItoPort.ShapeTwoSuccessorMonotoneChecker
open Switching CompatibleAreas Set
open ShapeTwoIntervalKernel ShapeTwoResidualBounds FourThresholdRootBoxes
open CertifiedNNTransition

structure Certificate (N M : ℕ) (cL cU : ℝ) where
  p12 : ShapeTwoPairBoxChecker.Data
  p23 : ShapeTwoPairBoxChecker.Data
  p12_valid : p12.Valid N M 1 2 cL cU
  p23_valid : p23.Valid N M 2 3 cL cU
  outer : PairBox 2 (3 / 2) 1 3
    (p12.gainLo + p23.gainLo - 1) (p12.gainHi + p23.gainHi - 1)
  root_order : p23.lowerHi < outer.lowerLo ∧ outer.lowerHi < p12.lowerLo ∧
    p12.lowerHi < p23.upperLo ∧ p23.upperHi < outer.upperLo ∧ outer.upperHi < p12.upperLo
  ratios : 2 * p12.upperHi / ((N : ℝ) + 1) ≤ 1 / 2 ∧
    2 * p23.upperHi / ((N : ℝ) + 1) ≤ 1 / 2 ∧
    2 * outer.lowerHi / ((N : ℝ) + 1) ≤ 1 / 2
  lower23_nonneg : 0 ≤ durationLower N M p23.lowerHi p23.upperLo
  slope : 0 <
    2 * durationLower N M outer.lowerHi p12.upperLo *
        durationLower N M p23.lowerHi p23.upperLo -
    2 * durationUpper N M p23.lowerLo outer.lowerHi *
        durationUpper N M p12.lowerLo p12.upperHi -
    durationUpper N M p12.lowerLo p12.upperHi *
        durationUpper N M p23.lowerLo p23.upperHi

namespace Certificate
variable {N M : ℕ} {cL cU c : ℝ} (C : Certificate N M cL cU)
include C

private theorem root_bounds (hc : c ∈ Icc cL cU) :
    gamma 2 (3 / 2) c ∈ Icc C.p23.lowerLo C.p23.lowerHi ∧
    a 2 (3 / 2) c ∈ Icc C.outer.lowerLo C.outer.lowerHi ∧
    u 2 (3 / 2) c ∈ Icc C.p12.lowerLo C.p12.lowerHi ∧
    zeta 2 (3 / 2) c ∈ Icc C.p23.upperLo C.p23.upperHi ∧
    b 2 (3 / 2) c ∈ Icc C.outer.upperLo C.outer.upperHi ∧
    beta 2 (3 / 2) c ∈ Icc C.p12.upperLo C.p12.upperHi ∧
    PairArea.curve 2 (3 / 2) 1 3 (a 2 (3 / 2) c) = gain 2 (3 / 2) c ∧
    PairArea.curve 2 (3 / 2) 1 3 (b 2 (3 / 2) c) = gain 2 (3 / 2) c := by
  have h12 := C.p12_valid.certifies c hc
  have h23 := C.p23_valid.certifies c hc
  have hg : gain 2 (3 / 2) c ∈
      Icc (C.p12.gainLo + C.p23.gainLo - 1) (C.p12.gainHi + C.p23.gainHi - 1) := by
    unfold gain auxiliary pairValue
    norm_num [PairCost.meanReward]
    constructor <;> linarith [h12.2.1.1, h12.2.1.2, h23.2.1.1, h23.2.1.2]
  have ha := C.outer.lower_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg
  have hb := C.outer.upper_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg
  exact ⟨h23.2.2.1, ⟨ha.1.1.le, ha.1.2.le⟩, h12.2.2.1,
    h23.2.2.2, ⟨hb.1.1.le, hb.1.2.le⟩, h12.2.2.2, ha.2, hb.2⟩

/-- The root ordering is a conclusion about the actual canonical pair roots. -/
theorem ordered (hc : c ∈ Icc cL cU) : Ordered 2 (3 / 2) c := by
  have hb := C.root_bounds hc
  have hcp := C.p12_valid.parameters.2.2.1.trans_le hc.1
  have h12 := PairPremiumRegularity.roots_spec (by norm_num : (1 : ℝ) < 2) hcp
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2) (C.p12_valid.certifies c hc).1
  have h23 := PairPremiumRegularity.roots_spec (by norm_num : (1 : ℝ) < 2) hcp
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3) (C.p23_valid.certifies c hc).1
  rcases hb with ⟨hγ, ha, hu, hζ, hb, hβ, har, hbr⟩
  refine ⟨by norm_num, by norm_num, C.p23_valid.geometry.1.trans_le hγ.1,
    hγ.2.trans_lt (C.root_order.1.trans_le ha.1),
    ha.2.trans_lt (C.root_order.2.1.trans_le hu.1),
    hu.2.trans_lt (C.root_order.2.2.1.trans_le hζ.1),
    hζ.2.trans_lt (C.root_order.2.2.2.1.trans_le hb.1),
    hb.2.trans_lt (C.root_order.2.2.2.2.trans_le hβ.1),
    h23.2.1, h12.2.2.1, har, hbr, ?_, ?_, ?_, ?_⟩
  · simpa only [gain, add_sub_cancel_right, u, lowerAtLevel, pairValue, PairPremiumRegularity.lower]
      using h12.2.2.2.1
  · simpa only [gain, add_sub_cancel_right, beta, upperAtLevel, pairValue, PairPremiumRegularity.upper]
      using h12.2.2.2.2.1
  · exact congrArg (fun y => y - PairCost.meanReward (3 / 2) 2) h23.2.2.2.1
  · exact congrArg (fun y => y - PairCost.meanReward (3 / 2) 2) h23.2.2.2.2.1

/-- Finite duration bounds imply the genuine positive cost-slope numerator. -/
theorem slope_positive (hc : c ∈ Icc cL cU) : 0 < slopeNumerator 2 (3 / 2) c := by
  have ho := C.ordered hc
  rcases C.root_bounds hc with ⟨hγ, ha, hu, hζ, _, hβ, _, _⟩
  have h12gap : C.p12.lowerHi ≤ C.p12.upperLo :=
    C.p12_valid.geometry.2.2.2.1.trans C.p12_valid.geometry.2.2.2.2.1
  have h23gap : C.p23.lowerHi ≤ C.p23.upperLo :=
    C.p23_valid.geometry.2.2.2.1.trans C.p23_valid.geometry.2.2.2.2.1
  have hAgap : C.outer.lowerHi ≤ C.p12.upperLo :=
    C.root_order.2.1.le.trans ((hu.1.trans hu.2).trans h12gap)
  have h12 := duration_box_bounds N M C.p12_valid.geometry.1 hu hβ h12gap C.ratios.1
  have h23 := duration_box_bounds N M C.p23_valid.geometry.1 hγ hζ h23gap C.ratios.2.1
  have hA := duration_box_bounds N M C.outer.lower_pos ha hβ hAgap C.ratios.1
  have hGap := duration_box_bounds N M C.p23_valid.geometry.1 hγ ha C.root_order.1.le C.ratios.2.2
  have e12 := ContactArea.E_sub_eq_duration ho.parameter ho.u_pos ho.beta_pos
  have e23 := ContactArea.E_sub_eq_duration ho.parameter ho.gamma_pos ho.zeta_pos
  have eA := ContactArea.E_sub_eq_duration ho.parameter ho.a_pos ho.beta_pos
  have eGap := ContactArea.E_sub_eq_duration ho.parameter ho.gamma_pos ho.a_pos
  change J12 2 (3 / 2) c = _ at e12
  change J23 2 (3 / 2) c = _ at e23
  change A 2 (3 / 2) c = _ at eA
  change leftGap 2 (3 / 2) c = _ at eGap
  rw [← e12] at h12
  rw [← e23] at h23
  rw [← eA] at hA
  rw [← eGap] at hGap
  have hpos := durations_pos ho
  have hgap0 : 0 ≤ leftGap 2 (3 / 2) c := by
    rw [eGap]
    exact duration_nonneg ho.parameter ho.gamma_pos ho.gamma_lt_a.le
  have hprod := mul_le_mul hA.1 h23.1 C.lower23_nonneg hpos.2.2.le
  have hneg1 := mul_le_mul hGap.2 h12.2 hpos.1.le (hgap0.trans hGap.2)
  have hneg2 := mul_le_mul h12.2 h23.2 hpos.2.1.le (hpos.1.le.trans h12.2)
  unfold slopeNumerator
  nlinarith [C.slope]

/-- A whole cost box has increasing actual adjacent residual. -/
theorem residual_strictMono : StrictMonoOn (residual 2 (3 / 2)) (Icc cL cU) :=
  residual_strictMonoOn C.p12_valid.parameters.2.2.1
    (fun c hc => (C.p12_valid.certifies c hc).1)
    (fun c hc => (C.p23_valid.certifies c hc).1)
    (fun _ hc => C.ordered hc) (fun _ hc => C.slope_positive hc)

end Certificate
end ItoPort.ShapeTwoSuccessorMonotoneChecker
