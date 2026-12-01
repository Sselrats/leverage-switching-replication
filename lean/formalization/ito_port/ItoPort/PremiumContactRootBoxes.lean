import ItoPort.NormalizedFourThresholdChecker
import ItoPort.CertifiedPremiumContact

/-!
# Actual premium-contact root order from finite boxes

The canonical 1--3 and 2--3 roots are reused from already certified active
pair tubes. Only the intermediate 1--2 inverse level needs fresh curve
signs. Scalar separation of these boxes constructs the actual six-root
order; neither the root equations nor the desired order are premises.
-/
noncomputable section
namespace ItoPort.PremiumContactRootBoxes
open Switching CompatibleAreas ContactBranches CertifiedPremiumContact Set

/-- Reuse four certified canonical endpoints and solve only the two
intermediate inverse-curve roots. -/
theorem ordered_of_boxes {F cost eta gLo gHi : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (P : FourThresholdRootBoxes.PairBox F eta 1 2 gLo gHi)
    (hl : outerGain F cost eta - auxLevel F cost eta ∈ Icc gLo gHi)
    {G A Z B : ℝ × ℝ}
    (hG : gamma F cost eta ∈ Icc G.1 G.2) (hA : a F cost eta ∈ Icc A.1 A.2)
    (hZ : zeta F cost eta ∈ Icc Z.1 Z.2) (hB : b F cost eta ∈ Icc B.1 B.2)
    (hGA : G.2 < A.1) (hAU : A.2 ≤ P.lowerLo) (hUZ : P.lowerHi ≤ Z.1)
    (hZB : Z.2 < B.1) (hBB : B.2 ≤ P.upperLo) :
    Ordered F cost eta ∧
      u F cost eta ∈ Ioo P.lowerLo P.lowerHi ∧
      beta F cost eta ∈ Ioo P.upperLo P.upperHi := by
  have hs13 := PairPremiumRegularity.roots_spec hF hc (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 3) h13
  have hs23 := PairPremiumRegularity.roots_spec hF hc (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 3) h23
  have hu := P.lower_spec hF h13.1 (by norm_num) (by norm_num) hl
  have hbeta := P.upper_spec hF h13.1 (by norm_num) (by norm_num) hl
  refine ⟨?_, hu.1, hbeta.1⟩
  refine ⟨hF, h13.1, hs23.1, hG.2.trans_lt (hGA.trans_le hA.1),
    hA.2.trans_lt (hAU.trans_lt hu.1.1), hu.1.2.trans_le (hUZ.trans hZ.1),
    hZ.2.trans_lt (hZB.trans_le hB.1), hB.2.trans_lt (hBB.trans_lt hbeta.1.1),
    hs23.2.1, P.upper_peak.trans hbeta.1.1, hs13.2.2.2.1, hs13.2.2.2.2.1,
    hu.2, hbeta.2, ?_, ?_⟩
  · change PairArea.curve F eta 2 3 (PairPremiumRegularity.lower F cost 2 3 eta) -
      PairCost.meanReward eta 2 = PairPremiumRegularity.value F cost 2 3 eta - PairCost.meanReward eta 2
    rw [hs23.2.2.2.1]
  · change PairArea.curve F eta 2 3 (PairPremiumRegularity.upper F cost 2 3 eta) -
      PairCost.meanReward eta 2 = PairPremiumRegularity.value F cost 2 3 eta - PairCost.meanReward eta 2
    rw [hs23.2.2.2.2.1]

theorem intermediateLevel_eq {F : ℝ} (hF : 1 < F) (cost eta : ℝ) :
    outerGain F cost eta - auxLevel F cost eta = NormalizedPairArea.gain F eta 1
      (NormalizedPairCertificate.value F cost eta 1 3 - NormalizedPairCertificate.value F cost eta 2 3) := by
  unfold outerGain auxLevel
  rw [NormalizedPairCertificate.actual_value_eq hF cost eta 1 3,
    NormalizedPairCertificate.actual_value_eq hF cost eta 2 3]
  unfold NormalizedPairArea.gain
  ring

/-- Normalized finite curve signs suffice; the Gamma normalization is
transported through its positive affine gain map, rather than numerically
rechecking the four outer/middle pair roots. -/
theorem ordered_of_normalized_boxes {F cost eta zLo zHi : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (P : NormalizedFourThresholdChecker.PairBox F eta 1 2 zLo zHi)
    (hz : NormalizedPairCertificate.value F cost eta 1 3 -
      NormalizedPairCertificate.value F cost eta 2 3 ∈ Icc zLo zHi)
    {G A Z B : ℝ × ℝ}
    (hG : gamma F cost eta ∈ Icc G.1 G.2) (hA : a F cost eta ∈ Icc A.1 A.2)
    (hZ : zeta F cost eta ∈ Icc Z.1 Z.2) (hB : b F cost eta ∈ Icc B.1 B.2)
    (hGA : G.2 < A.1) (hAU : A.2 ≤ P.lower.lower.x) (hUZ : P.lower.upper.x ≤ Z.1)
    (hZB : Z.2 < B.1) (hBB : B.2 ≤ P.upper.lower.x) :
    Ordered F cost eta ∧
      u F cost eta ∈ Ioo P.lower.lower.x P.lower.upper.x ∧
      beta F cost eta ∈ Ioo P.upper.lower.x P.upper.upper.x := by
  apply ordered_of_boxes hF hc h13 h23 (P.toActual hF) _ hG hA hZ hB hGA hAU hUZ hZB hBB
  rw [intermediateLevel_eq hF]
  exact ⟨(NormalizedFourThresholdChecker.gain_strictMono hF eta 1).monotone hz.1,
    (NormalizedFourThresholdChecker.gain_strictMono hF eta 1).monotone hz.2⟩

end ItoPort.PremiumContactRootBoxes
end
