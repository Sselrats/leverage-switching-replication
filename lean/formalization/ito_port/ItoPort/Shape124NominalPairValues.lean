import ItoPort.Shape124NominalPairs
import ItoPort.RationalGammaNormalization

/-! Actual unscaled nominal pair values, with the exact log cost. The Gamma
normalization is certified independently and then restored here. -/

noncomputable section
namespace ItoPort.Shape124NominalPairValues
open Switching Set

theorem pair12_value_bounds :
    PairPremiumRegularity.value (124/45) NominalLogCost.cost 1 2 (3/2) ∈ Icc (3131895261679 / 2500000000000) (12527581046719 / 10000000000000) := by
  have hv := (Shape124NominalPairs.pair12_tube NominalLogCost.cost (by convert NominalLogCost.cost_bounds using 1; norm_num)).2.1
  have hq := RationalGammaNormalization.normalization_124_45_bounds
  change _ ≤ NormalizedPairArea.qScale (124/45) ∧ NormalizedPairArea.qScale (124/45) ≤ _ at hq
  have hz0 : 0 ≤ NormalizedPairCertificate.value (124/45) NominalLogCost.cost (3/2) 1 2 :=
    (by norm_num : (0:ℝ) ≤ (6890571961531 / 100000000000000)).trans hv.1
  have hL := mul_le_mul hq.1 hv.1 (by norm_num : (0:ℝ) ≤ (6890571961531 / 100000000000000))
    (NormalizedPairArea.qScale_pos (by norm_num : (1:ℝ)<124/45)).le
  have hU := mul_le_mul hq.2 hv.2 hz0 (by norm_num : (0:ℝ) ≤ 366817306433789/10^14)
  rw [NormalizedPairCertificate.actual_value_eq (by norm_num : (1:ℝ)<124/45)]
  norm_num [NormalizedPairArea.gain, PairCost.meanReward]
  constructor <;> nlinarith

theorem pair23_value_bounds :
    PairPremiumRegularity.value (124/45) NominalLogCost.cost 2 3 (3/2) ∈ Icc (10516457013063 / 10000000000000) (2103291402613 / 2000000000000) := by
  have hv := (Shape124NominalPairs.pair23_tube NominalLogCost.cost (by convert NominalLogCost.cost_bounds using 1; norm_num)).2.1
  have hq := RationalGammaNormalization.normalization_124_45_bounds
  change _ ≤ NormalizedPairArea.qScale (124/45) ∧ NormalizedPairArea.qScale (124/45) ≤ _ at hq
  have hz0 : 0 ≤ NormalizedPairCertificate.value (124/45) NominalLogCost.cost (3/2) 2 3 :=
    (by norm_num : (0:ℝ) ≤ (351985173549 / 25000000000000)).trans hv.1
  have hL := mul_le_mul hq.1 hv.1 (by norm_num : (0:ℝ) ≤ (351985173549 / 25000000000000))
    (NormalizedPairArea.qScale_pos (by norm_num : (1:ℝ)<124/45)).le
  have hU := mul_le_mul hq.2 hv.2 hz0 (by norm_num : (0:ℝ) ≤ 366817306433789/10^14)
  rw [NormalizedPairCertificate.actual_value_eq (by norm_num : (1:ℝ)<124/45)]
  norm_num [NormalizedPairArea.gain, PairCost.meanReward]
  constructor <;> nlinarith

theorem pair13_value_bounds :
    PairPremiumRegularity.value (124/45) NominalLogCost.cost 1 3 (3/2) ∈ Icc (6510433036931 / 5000000000000) (2604173214773 / 2000000000000) := by
  have hv := (Shape124NominalPairs.pair13_tube NominalLogCost.cost (by convert NominalLogCost.cost_bounds using 1; norm_num)).2.1
  have hq := RationalGammaNormalization.normalization_124_45_bounds
  change _ ≤ NormalizedPairArea.qScale (124/45) ∧ NormalizedPairArea.qScale (124/45) ≤ _ at hq
  have hz0 : 0 ≤ NormalizedPairCertificate.value (124/45) NominalLogCost.cost (3/2) 1 3 :=
    (by norm_num : (0:ℝ) ≤ (8235342283143 / 100000000000000)).trans hv.1
  have hL := mul_le_mul hq.1 hv.1 (by norm_num : (0:ℝ) ≤ (8235342283143 / 100000000000000))
    (NormalizedPairArea.qScale_pos (by norm_num : (1:ℝ)<124/45)).le
  have hU := mul_le_mul hq.2 hv.2 hz0 (by norm_num : (0:ℝ) ≤ 366817306433789/10^14)
  rw [NormalizedPairCertificate.actual_value_eq (by norm_num : (1:ℝ)<124/45)]
  norm_num [NormalizedPairArea.gain, PairCost.meanReward]
  constructor <;> nlinarith

theorem adjacentSum_le :
    PairPremiumRegularity.value (124/45) NominalLogCost.cost 1 2 (3/2) +
      PairPremiumRegularity.value (124/45) NominalLogCost.cost 2 3 (3/2) - 1 ≤
      1304403805984/1000000000000 := by
  linarith [pair12_value_bounds.2, pair23_value_bounds.2]

end ItoPort.Shape124NominalPairValues
