import ItoPort.CanonicalLeastMiddle
import ItoPort.CanonicalObstacleLimits
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LeftRight

/-!+# The actual canonical middle function at the entrance boundary

The original canonical middle is defined only through its positive-state lift
and has an arbitrary zero extension. This file supplies its genuine continuous
extension to the closed nonnegative state space. The additive constant in the
primitive `A = integral 1..x theta` is retained in the entrance value.
-/

noncomputable section
namespace ItoPort.CanonicalEntranceExtension
open Switching Set Filter MeasureTheory
open scoped Topology

/-- The entrance value of the actual particular solution, with its fixed
primitive normalization. -/
def particularEntrance (F eta g i : ℝ) : ℝ :=
  (g - PairCost.meanReward eta i) * ∫ y in (1 : ℝ)..0, ThetaKernel.theta F y

theorem particular_tendsto_zero {F : ℝ} (hF : 1 < F) (eta g i : ℝ) :
    Tendsto (CanonicalObstacleShape.particular F eta g i) (𝓝[>] (0 : ℝ))
      (𝓝 (particularEntrance F eta g i)) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  convert! ((CanonicalObstacleLimits.A_tendsto_zero hF).const_mul
    (g - PairCost.meanReward eta i)).sub ((hx.const_mul (i ^ 2)).div_const 2) using 1
  simp only [mul_zero, zero_div, sub_zero, particularEntrance]

/-- This boundary limit needs only a positive cutoff: the root condition at
that cutoff is irrelevant near the entrance. -/
theorem upperBias_tendsto_zero {F b : ℝ} (hF : 1 < F) (hb : 0 < b)
    (eta r j g : ℝ) :
    Tendsto (ActivePairBias.upperBias F eta r j g b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc := (ActivePairBias.entranceSlope_contDiff_one hF eta j g).continuous
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 0) (hc.stronglyMeasurableAtFilter volume (𝓝 0)) hc.continuousAt
  have ht : Tendsto (fun x => ∫ y in (0 : ℝ)..x, ActivePairBias.entranceSlope F eta j g y)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same] using
      hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with x hx hxb
  change 0 < x at hx
  unfold ActivePairBias.upperBias ActivePairBias.primitive
  symm
  apply intervalIntegral.integral_congr
  intro y hy
  have hy' : y ∈ Icc 0 x := (uIcc_of_le hx.le) ▸ hy
  simp only [ActivePairBias.slope, ite_eq_left (hy'.2.trans hxb.le)]

variable {F eta cost r i j : ℝ} {hF : 1 < F}
  (W : CanonicalLeastMiddle.Specification hF eta cost r i j)

/-- Actual boundary value of the least middle lift. In the entrance regime,
the primitive constant is part of the value. -/
def entranceValue : ℝ :=
  if W.D.gamma = 0 then
    particularEntrance F eta (PairPremiumRegularity.value F cost r j eta) i + W.D.intercept
  else CanonicalObstacleShape.upper F eta cost r j 0 - cost

theorem entranceValue_of_gamma_zero (hγ : W.D.gamma = 0) :
    entranceValue W =
      particularEntrance F eta (PairPremiumRegularity.value F cost r j eta) i +
        W.D.intercept := by
  simp only [entranceValue, ite_eq_left hγ]

theorem entranceValue_of_gamma_pos (hγ : 0 < W.D.gamma) :
    entranceValue W = CanonicalObstacleShape.upper F eta cost r j 0 - cost := by
  simp only [entranceValue, ite_eq_right (ne_of_gt hγ)]

theorem entranceValue_of_gamma_pos_eq_neg_cost (hγ : 0 < W.D.gamma) :
    entranceValue W = -cost := by
  rw [entranceValue_of_gamma_pos W hγ]
  simp only [CanonicalObstacleShape.upper, ActivePairBias.upperBias,
    ActivePairBias.primitive, intervalIntegral.integral_same, zero_sub]

/-- The limit is derived from actual contact or actual affine continuation;
no entrance regularity is an input. -/
theorem middle_tendsto_entrance :
    Tendsto (CanonicalMiddleRegularity.middle hF eta cost r i j) (𝓝[>] (0 : ℝ))
      (𝓝 (entranceValue W)) := by
  by_cases hγ : W.D.gamma = 0
  · rw [entranceValue_of_gamma_zero W hγ]
    have hs : W.D.slope = 0 := by
      have hk := W.entrance_equation hγ
      have he := W.k_eq_neg_slope
      linarith
    apply ((particular_tendsto_zero hF eta
      (PairPremiumRegularity.value F cost r j eta) i).add_const W.D.intercept).congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds W.beta_pos).filter_mono nhdsWithin_le_nhds] with x hx hxb
    change 0 < x at hx
    rw [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hx,
      CanonicalMiddleRegularity.lift, W.D.affine x hx (by simpa only [hγ] using hx) hxb]
    simp only [hs, zero_mul, zero_add]
  · have hγp : 0 < W.D.gamma := lt_of_le_of_ne W.D.gamma_nonneg (Ne.symm hγ)
    rw [entranceValue_of_gamma_pos W hγp]
    have hb : 0 < PairPremiumRegularity.upper F cost r j eta :=
      W.tie_pos.trans W.geometry.tie_mem.2
    have ht := (upperBias_tendsto_zero hF hb eta r j
      (PairPremiumRegularity.value F cost r j eta)).sub_const cost
    have hlim : Tendsto (fun x => CanonicalObstacleShape.upper F eta cost r j x - cost)
        (𝓝[>] (0 : ℝ)) (𝓝 (CanonicalObstacleShape.upper F eta cost r j 0 - cost)) := by
      simpa only [CanonicalObstacleShape.upper, ActivePairBias.upperBias,
        ActivePairBias.primitive, intervalIntegral.integral_same] using ht
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hγp).filter_mono nhdsWithin_le_nhds] with x hx hxγ
    exact (W.left_contact x hx hxγ.le).symm

/-- Keep the original function at every positive state and give it its actual
entrance value at zero (and on the unused negative half-line). -/
def extendedMiddle (x : ℝ) : ℝ :=
  if 0 < x then CanonicalMiddleRegularity.middle hF eta cost r i j x else entranceValue W

theorem extendedMiddle_of_pos {x : ℝ} (hx : 0 < x) :
    extendedMiddle W x = CanonicalMiddleRegularity.middle hF eta cost r i j x := by
  simp only [extendedMiddle, ite_eq_left hx]

theorem extendedMiddle_zero : extendedMiddle W 0 = entranceValue W := by
  simp only [extendedMiddle, lt_self_iff_false, ite_false]

theorem continuousOn_extendedMiddle : ContinuousOn (extendedMiddle W) (Ici 0) := by
  intro x hx
  change 0 ≤ x at hx
  rcases hx.eq_or_lt with rfl | hxpos
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (extendedMiddle W) (𝓝[>] (0 : ℝ)) (𝓝 (extendedMiddle W 0))
    rw [extendedMiddle_zero]
    apply (middle_tendsto_entrance W).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (extendedMiddle_of_pos W hy).symm
  · have hc := W.certificate.first.continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hxpos)
    apply (hc.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [eventually_gt_nhds hxpos] with y hy
    exact extendedMiddle_of_pos W hy

/-- Closing the positive state space preserves exactly the already proved
slope constant. -/
theorem lipschitzOn_extendedMiddle :
    LipschitzOnWith ⟨W.certificate.slopeConstant, W.certificate.slope_nonneg⟩
      (extendedMiddle W) (Ici 0) := by
  have hl : LipschitzOnWith ⟨W.certificate.slopeConstant, W.certificate.slope_nonneg⟩
      (extendedMiddle W) (Ioi 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [extendedMiddle_of_pos W hx, extendedMiddle_of_pos W hy]
    exact W.lipschitz.dist_le_mul x hx y hy
  have hc : ContinuousOn (extendedMiddle W) (closure (Ioi (0 : ℝ))) := by
    simpa only [closure_Ioi] using continuousOn_extendedMiddle W
  simpa only [closure_Ioi] using LipschitzOnWith.closure hc hl

end ItoPort.CanonicalEntranceExtension
