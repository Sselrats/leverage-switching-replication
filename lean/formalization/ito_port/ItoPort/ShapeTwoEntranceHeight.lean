import ItoPort.CanonicalEntranceCriterion
import ItoPort.ShapeTwoIntervalKernel

/-! Exact primitive identities for the entrance height test at shape two.
The zero endpoint is evaluated through the continuous Theta primitive, not
through the divergent scale primitive. -/
noncomputable section
namespace ItoPort.ShapeTwoEntranceHeight
open Switching Set MeasureTheory
open CanonicalObstacleShape

theorem downward_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    GreenPoisson.downward 2 a b = (2*a)⁻¹ - (2*b)⁻¹ + Real.log (b/a) := by
  have hb := ha.trans_le hab
  have ht : IntervalIntegrable (ThetaKernel.theta 2) volume a b :=
    (ThetaKernel.theta_continuous (by norm_num : (1:ℝ)<2)).intervalIntegrable a b
  have hd := GreenPoisson.downwardDensity_intervalIntegrable (by norm_num : (1:ℝ)<2) ha hb
  have he : CycleNumerator.duration 2 a b = GreenPoisson.downward 2 a b +
      ∫ y in a..b, ThetaKernel.theta 2 y := by
    unfold CycleNumerator.duration GreenPoisson.downward
    rw [← intervalIntegral.integral_add hd ht]
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 := ha.trans_le ((uIcc_of_le hab ▸ hy).1)
    have hq := CIRRatio.gamma_cumulative_div_flux (by norm_num : (1:ℝ)<2) hy0
    change GreenPoisson.cumulative 2 y / GreenPoisson.flux 2 y = _ at hq
    change (GreenPoisson.flux 2 y)⁻¹ =
      GreenPoisson.downwardDensity 2 y + ThetaKernel.theta 2 y
    rw [← hq]
    unfold GreenPoisson.downwardDensity
    ring
  rw [ThreeLevelDuration.duration_two_eq ha hab] at he
  linarith

theorem primitive_eq {eta i j g a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hroot : PairArea.curve 2 eta i j a = g) :
    ActivePairBias.primitive 2 eta i j g a b =
      (g - PairCost.meanReward eta j) * ThreeLevelDuration.thetaIntegral a - j^2*a/2 -
      (g - PairCost.meanReward eta i) * GreenPoisson.downward 2 a b - i^2*(b-a)/2 := by
  have hc := ActivePairBias.slope_continuous (by norm_num : (1:ℝ)<2) ha hroot
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
  have he : (∫ y in (0:ℝ)..a, ActivePairBias.slope 2 eta i j g a y) =
      (g - PairCost.meanReward eta j) * ThreeLevelDuration.thetaIntegral a - j^2*a/2 := by
    have heq : (∫ y in (0:ℝ)..a, ActivePairBias.slope 2 eta i j g a y) =
        ∫ y in (0:ℝ)..a, ActivePairBias.entranceSlope 2 eta j g y := by
      apply intervalIntegral.integral_congr
      intro y hy
      simp only [ActivePairBias.slope, ite_eq_left ((uIcc_of_le ha.le ▸ hy).2)]
    rw [heq]
    simp only [ActivePairBias.entranceSlope]
    rw [
      intervalIntegral.integral_sub
        (((ThetaKernel.theta_continuous (by norm_num : (1:ℝ)<2)).const_mul _).intervalIntegrable 0 a)
        (intervalIntegrable_const), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, ThreeLevelDuration.thetaIntegral]
    ring
  have ht : (∫ y in a..b, ActivePairBias.slope 2 eta i j g a y) =
      -(g - PairCost.meanReward eta i) * GreenPoisson.downward 2 a b - i^2*(b-a)/2 := by
    have heq : (∫ y in a..b, ActivePairBias.slope 2 eta i j g a y) =
        ∫ y in a..b, ActivePairBias.tailSlope 2 eta i g y := by
      apply intervalIntegral.integral_congr
      intro y hy
      exact ActivePairBias.slope_eq_tail_of_ge (by norm_num) ha hroot
        ((uIcc_of_le hab ▸ hy).1)
    rw [heq]
    simp only [ActivePairBias.tailSlope]
    rw [
      intervalIntegral.integral_sub
        ((GreenPoisson.downwardDensity_intervalIntegrable (by norm_num : (1:ℝ)<2)
          ha (ha.trans_le hab)).const_mul _)
        (intervalIntegrable_const), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, GreenPoisson.downward]
    ring
  rw [he, ht] at hsplit
  change _ = ActivePairBias.primitive 2 eta i j g a b at hsplit
  linarith

theorem height_eq {eta cost r i j z b : ℝ} (hc : 0 < cost)
    (hG : Geometry 2 eta cost r i j z) (hzb : z ≤ b) (hb : 0 < b)
    (ha : 0 < PairPremiumRegularity.lower 2 cost r j eta)
    (hab : PairPremiumRegularity.lower 2 cost r j eta ≤ b)
    (hroot : PairArea.curve 2 eta r j (PairPremiumRegularity.lower 2 cost r j eta) =
      PairPremiumRegularity.value 2 cost r j eta) :
    transformed 2 eta cost r i j b -
      CanonicalEntranceCriterion.obstacleEntrance 2 eta cost r i j =
    -cost +
      (PairPremiumRegularity.value 2 cost r j eta - PairCost.meanReward eta j) *
        ThreeLevelDuration.thetaIntegral (PairPremiumRegularity.lower 2 cost r j eta) -
      j^2 * PairPremiumRegularity.lower 2 cost r j eta / 2 -
      (PairPremiumRegularity.value 2 cost r j eta - PairCost.meanReward eta r) *
        GreenPoisson.downward 2 (PairPremiumRegularity.lower 2 cost r j eta) b -
      r^2 * (b - PairPremiumRegularity.lower 2 cost r j eta) / 2 -
      (PairPremiumRegularity.value 2 cost r j eta - PairCost.meanReward eta i) *
        ThreeLevelDuration.thetaIntegral b + i^2*b/2 := by
  have ho : obstacle 2 eta cost r j 0 = -cost := by
    simp [obstacle, lower, upper, ActivePairBias.lowerBias, ActivePairBias.upperBias,
      ActivePairBias.primitive, max_eq_right (neg_nonpos.mpr hc.le)]
  have hA := CanonicalObstacleLimits.A_eq_theta_integral (by norm_num : (1:ℝ)<2) hb
  have ht := ThreeLevelDuration.theta_integral_sub 1 b
  have ht0 := ThreeLevelDuration.theta_integral_sub 1 0
  have hp := primitive_eq ha hab hroot
  rw [hG.right_eq b hzb]
  unfold CanonicalEntranceCriterion.obstacleEntrance lower particular
  rw [ho, hA, ht, ht0]
  unfold ActivePairBias.lowerBias
  rw [hp]
  simp only [ThreeLevelDuration.thetaIntegral, intervalIntegral.integral_same] at *
  ring
end ItoPort.ShapeTwoEntranceHeight
