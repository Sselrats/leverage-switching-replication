import ItoPort.NormalizedPairArea
import ItoPort.CertifiedPairBrackets

/-!
# Pair-value certificates without Gamma normalization numerics

The pair curve and test gains use the common positive scale qScale. Literal
curve signs and signed-area comparisons imply actual activity, the actual
optimal normalized gain, and canonical state-root enclosures. The numerical
consumer must discharge each sign and area comparison from finite sums.
-/
noncomputable section
namespace ItoPort.NormalizedPairCertificate
open Switching Set NormalizedPairArea

def value (F cost eta i j : ℝ) :=
  (PairPremiumRegularity.value F cost i j eta-PairCost.meanReward eta i)/qScale F

theorem actual_value_eq {F : ℝ} (hF : 1 < F) (cost eta i j : ℝ) :
    PairPremiumRegularity.value F cost i j eta = gain F eta i (value F cost eta i j) := by
  unfold gain value
  field_simp [(qScale_pos hF).ne']
  ring

/-- A closed cost tube is certified by finite scalar curve and area tests.
The hypothesis eta≤midpoint ensures that the first holding reward is best;
activity and the actual optimal gain are conclusions. -/
theorem certify {F eta i j cL cU zL zU z0 uL uU wL wU a0 b0 : ℝ}
    (hF : 1 < F)
    (hp : 0 ≤ i ∧ i < j ∧ 0 < cL ∧ 0 < eta ∧ eta ≤ (i+j)/2 ∧ 0 < zL ∧ zL ≤ zU)
    (hs : 0 < uL ∧ uL ≤ PairArea.peak eta i j ∧
      0 < uU ∧ uU ≤ PairArea.peak eta i j ∧
      PairArea.peak eta i j ≤ wL ∧ PairArea.peak eta i j ≤ wU ∧
      0 < a0 ∧ a0 ≤ PairArea.peak eta i j ∧
      PairArea.peak eta i j ≤ b0 ∧ z0 ≤ zU)
    (hv : curve F eta i j uL ≤ zL ∧ zU < curve F eta i j uU ∧
      zU ≤ curve F eta i j wL ∧ curve F eta i j wU ≤ zL ∧
      z0 ≤ curve F eta i j a0 ∧ curve F eta i j a0 ≤ zU ∧
      z0 ≤ curve F eta i j b0 ∧ curve F eta i j b0 ≤ zU)
    (hA : 2*cU ≤ PairArea.bandArea F eta i j uL wU (gain F eta i zL) ∧
      PairArea.bandArea F eta i j a0 b0 (gain F eta i z0) ≤ 2*cL) :
    ∀ cost ∈ Icc cL cU, PairPremiumRegularity.Active F cost i j eta ∧
      value F cost eta i j ∈ Icc zL zU ∧
      PairPremiumRegularity.lower F cost i j eta ∈ Icc uL uU ∧
      PairPremiumRegularity.upper F cost i j eta ∈ Icc wL wU := by
  rcases hp with ⟨hi,hij,hc,heta,hm,hzL,hzLU⟩
  rcases hs with ⟨huL,huLp,huU,huUp,hwL,hwU,ha,haP,hbP,hz0⟩
  rcases hv with ⟨hlu,huu,hlw,huw,hal,hau,hbl,hbu⟩
  have hmid : 0 < (i+j)/2 := by linarith
  have hpeak := PairArea.peak_pos heta hmid
  have hwL0 := hpeak.trans_le hwL
  have hwU0 := hpeak.trans_le hwU
  have hb0 := hpeak.trans_le hbP
  have hq := qScale_pos hF
  have hgain : StrictMono (gain F eta i) := by
    intro x y hxy
    unfold gain
    linarith [mul_lt_mul_of_pos_left hxy hq]
  have hhold : max (PairCost.meanReward eta i) (PairCost.meanReward eta j) < gain F eta i zL := by
    have hB : PairCost.meanReward eta j ≤ PairCost.meanReward eta i := by
      unfold PairCost.meanReward
      nlinarith [mul_nonneg (sub_nonneg.mpr hij.le) (sub_nonneg.mpr hm)]
    rw [max_eq_left hB]
    unfold gain
    linarith [mul_pos hq hzL]
  have hcvu : gain F eta i zU < PairArea.curve F eta i j uU := by
    rw [actual_curve_eq hF huU]
    exact hgain huu
  have hgp : gain F eta i zU < PairArea.curve F eta i j (PairArea.peak eta i j) :=
    hcvu.trans_le (PairArea.curve_le_peak hF heta hij hmid huU.le)
  have hAL : 2*cU ≤ PairArea.area F eta i j (gain F eta i zL) :=
    hA.1.trans (CertifiedPairBrackets.bandArea_le_area hF heta hi hij hhold huL (huLp.trans hwU))
  have hAU : PairArea.area F eta i j (gain F eta i zU) ≤ 2*cL :=
    (CertifiedPairBrackets.area_le_bandArea hF heta hi hij ha haP hbP
      (hgain.monotone hz0)
      (by rw [actual_curve_eq hF ha]; exact hgain.monotone hal)
      (by rw [actual_curve_eq hF ha]; exact hgain.monotone hau)
      (by rw [actual_curve_eq hF hb0]; exact hgain.monotone hbl)
      (by rw [actual_curve_eq hF hb0]; exact hgain.monotone hbu)).trans hA.2
  have hr := CertifiedPairBrackets.value_and_roots_on_cost_interval hF heta hc hi hij
    hhold (hgain.monotone hzLU) hgp hAL hAU ⟨huL.le,huLp⟩ ⟨huU.le,huUp⟩ hwL hwU
    (by rw [actual_curve_eq hF huL]; exact hgain.monotone hlu) hcvu.le
    (by rw [actual_curve_eq hF hwL0]; exact hgain.monotone hlw)
    (by rw [actual_curve_eq hF hwU0]; exact hgain.monotone huw)
  intro cost hcost
  rcases hr cost hcost with ⟨hactive,hval,hroot⟩
  refine ⟨hactive, ?_, hroot⟩
  rw [actual_value_eq hF cost eta i j] at hval
  exact ⟨hgain.le_iff_le.mp hval.1, hgain.le_iff_le.mp hval.2⟩

end ItoPort.NormalizedPairCertificate
