import ItoPort.ShapeTwoEntranceData
import ItoPort.ShapeTwoEntranceHeight
import ItoPort.CertifiedPairBrackets

/-! The literal zero-entrance example in Supplement S4. The cost is the
actual outer-pair area at 2.21 divided by two. Rational enclosures establish
the entrance height test and hence the actual canonical gamma=0. Rounded
cycle duration and gain numbers printed nearby are not asserted here. -/
noncomputable section
namespace ItoPort.CanonicalEntranceExample
open Switching Set MeasureTheory CanonicalObstacleShape
open ShapeTwoEntranceData

def cost : ℝ := PairArea.area 2 (21/10) 1 3 (221/100) / 2

private theorem outer_area_bounds :
    3 < PairArea.area 2 (21/10) 1 3 (221/100) ∧
    PairArea.area 2 (21/10) 1 3 (221/100) < 76/25 := by
  refine ⟨outer_area_lower.trans_le ?_, lt_of_le_of_lt ?_ outer_area_upper⟩
  · exact CertifiedPairBrackets.bandArea_le_area (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [PairCost.meanReward])
      (by norm_num) (by norm_num)
  · exact CertifiedPairBrackets.area_le_bandArea (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [PairArea.peak])
      (by norm_num [PairArea.peak]) (by norm_num)
      outer_shift_left.le outer_left_lo.le outer_shift_right.le outer_right_hi.le

theorem cost_bounds : 3/2 < cost ∧ cost < 38/25 := by
  unfold cost
  constructor <;> linarith [outer_area_bounds.1, outer_area_bounds.2]

theorem cost_pos : 0 < cost := by linarith [cost_bounds.1]

private theorem gain_lt_peak : (221/100:ℝ) < PairArea.curve 2 (21/10) 1 3
    (PairArea.peak (21/10) 1 3) :=
  outer_left_hi.trans_le (PairArea.curve_le_peak (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))

theorem outer_value : PairPremiumRegularity.value 2 cost 1 3 (21/10) = 221/100 := by
  obtain ⟨a,b,ha,hap,hpb,hea,heb⟩ := HighPremiumArea.exists_band_roots
    (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<21/10)
    (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3) (by norm_num)
    (by norm_num [PairCost.meanReward]) gain_lt_peak
  exact ActivePairMeasureValue.value_eq_of_roots (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ha hap hpb hea heb (by unfold cost; ring)

theorem outer_active : PairPremiumRegularity.Active 2 cost 1 3 (21/10) := by
  constructor
  · norm_num
  · rw [outer_value]
    norm_num [PairCost.meanReward]

theorem outer_roots :
    PairPremiumRegularity.lower 2 cost 1 3 (21/10) ∈ Icc (199/500) (399/1000) ∧
    PairPremiumRegularity.upper 2 cost 1 3 (21/10) ∈ Icc (577/250) (231/100) := by
  obtain ⟨ha,hap,hpb,hea,heb,_⟩ := PairPremiumRegularity.roots_spec
    (by norm_num : (1:ℝ)<2) cost_pos (by norm_num) (by norm_num) outer_active
  rw [outer_value] at hea heb
  constructor
  · exact CertifiedPairBrackets.lower_root_bounds (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨ha.le,hap.le⟩ hea
      (by norm_num [PairArea.peak]) (by norm_num [PairArea.peak])
      outer_left_lo.le outer_left_hi.le
  · exact CertifiedPairBrackets.upper_root_bounds (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hpb.le heb
      (by norm_num [PairArea.peak]) (by norm_num [PairArea.peak])
      outer_right_lo.le outer_right_hi.le

theorem left_pair_gap : PairPremiumRegularity.value 2 cost 1 2 (21/10) -
    PairPremiumRegularity.value 2 cost 1 3 (21/10) ≤ 0 := by
  have harea : PairArea.area 2 (21/10) 1 2 (221/100) < 3 := by
    apply lt_of_le_of_lt _ middle_area_upper
    exact CertifiedPairBrackets.area_le_bandArea (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [PairArea.peak])
      (by norm_num [PairArea.peak]) (by norm_num)
      middle_shift_left.le middle_left_lo.le middle_shift_right.le middle_right_hi.le
  have hact : PairPremiumRegularity.Active 2 cost 1 2 (21/10) :=
    ⟨by norm_num, HighPremiumMeasureValue.bestHolding_lt_value (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) cost_pos⟩
  obtain ⟨ha,hap,hpb,hea,_,hearea⟩ := PairPremiumRegularity.roots_spec
    (by norm_num : (1:ℝ)<2) cost_pos (by norm_num) (by norm_num) hact
  have hvp : PairPremiumRegularity.value 2 cost 1 2 (21/10) <
      PairArea.curve 2 (21/10) 1 2 (PairArea.peak (21/10) 1 2) := by
    rw [← hea]
    exact PairArea.curve_strictMonoOn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨ha.le,hap.le⟩ (by norm_num [PairArea.peak]) hap
  have hgp : (221/100:ℝ) < PairArea.curve 2 (21/10) 1 2 (PairArea.peak (21/10) 1 2) :=
    middle_right_lo.trans_le (PairArea.curve_le_peak (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  rw [outer_value]
  apply sub_nonpos.mpr
  by_contra hn
  have hh := CertifiedPairBrackets.area_strictAntiOn (by norm_num : (1:ℝ)<2)
    (by norm_num : (0:ℝ)<21/10) (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<2)
    ⟨by norm_num [PairCost.meanReward], hgp.le⟩ ⟨hact.2,hvp.le⟩ (lt_of_not_ge hn)
  rw [hearea] at hh
  linarith [cost_bounds.1]

private theorem theta_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ThetaKernel.theta 2 y := by
  have h := ThetaTaylor.theta_poly_le 0 hy
  norm_num [ThetaPolynomial.poly] at h
  linarith

private theorem thetaIntegral_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ ThreeLevelDuration.thetaIntegral a := by
  apply intervalIntegral.integral_nonneg ha
  intro y hy
  exact theta_nonneg hy.1

private theorem thetaIntegral_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ThreeLevelDuration.thetaIntegral a ≤ ThreeLevelDuration.thetaIntegral b := by
  have h : 0 ≤ ∫ y in a..b, ThetaKernel.theta 2 y := by
    apply intervalIntegral.integral_nonneg hab
    intro y hy
    exact theta_nonneg (ha.trans hy.1)
  rw [ThreeLevelDuration.theta_integral_sub] at h
  linarith

private theorem downward_bound {a b : ℝ} (ha : a ∈ Icc (199/500) (399/1000))
    (hb : b ∈ Icc (106/25) (2121/500)) : GreenPoisson.downward 2 a b < 37/10 := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  rw [ShapeTwoEntranceHeight.downward_eq ha0 (by linarith [ha.2,hb.1])]
  have hinv : (2*a)⁻¹ ≤ (2*(199/500:ℝ))⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [ha.1])
  have hbInv : 0 ≤ (2*b)⁻¹ := by positivity
  have hr : b/a ≤ (2121/500:ℝ)/(199/500) := by
    exact div_le_div₀ (by linarith [hb.1]) hb.2 (by norm_num) ha.1
  have hlog : Real.log (b/a) < 12/5 :=
    (Real.strictMonoOn_log.monotoneOn (div_pos hb0 ha0) (by norm_num) hr).trans_lt log_upper
  norm_num at hinv hbInv ⊢
  have hbInv' : 0 ≤ b⁻¹ := inv_nonneg.mpr hb0.le
  linarith

theorem right_root_exists : ∃ b ∈ Ioo (106/25:ℝ) (2121/500),
    PairArea.curve 2 (21/10) 1 2 b = 221/100 :=
  ShapeTwoCurveBounds.exists_root_of_downcrossing (by norm_num)
    middle_right_lo middle_right_hi

/-- Every witness of the actual least-majorant specification has entrance
boundary zero. The specification itself is produced below from literal data. -/
theorem gamma_zero (W : CanonicalLeastMiddle.Specification
    (by norm_num : (1:ℝ)<2) (21/10) cost 1 2 3) : W.D.gamma = 0 := by
  obtain ⟨b,hb,he⟩ := right_root_exists
  have ht : W.tie < 231/100 := W.geometry.tie_mem.2.trans_le outer_roots.2.2
  have htb : W.tie ≤ b := by linarith [hb.1]
  have ha := outer_roots.1
  have ha0 : 0 < PairPremiumRegularity.lower 2 cost 1 3 (21/10) := by linarith [ha.1]
  have hab : PairPremiumRegularity.lower 2 cost 1 3 (21/10) ≤ b := by
    linarith [ha.2,hb.1]
  have hs := PairPremiumRegularity.roots_spec (by norm_num : (1:ℝ)<2)
    cost_pos (by norm_num) (by norm_num) outer_active
  have hh := ShapeTwoEntranceHeight.height_eq cost_pos W.geometry htb
    (by linarith [hb.1]) ha0 hab hs.2.2.2.1
  rw [outer_value] at hh
  norm_num [PairCost.meanReward] at hh
  have hthetaA := thetaIntegral_nonneg ha0.le
  have hthetaB : ThreeLevelDuration.thetaIntegral b < 94 :=
    (thetaIntegral_le (by linarith [hb.1]) hb.2.le).trans_lt theta_upper
  have hdown := downward_bound ha ⟨hb.1.le,hb.2.le⟩
  apply CanonicalEntranceCriterion.gamma_zero_of_height_test W cost_pos
    (by norm_num) (by norm_num) (by norm_num) outer_active left_pair_gap
    (beta0 := b)
  · norm_num [PairArea.peak, max_lt_iff]
    exact ⟨by linarith [hb.1], by linarith [hb.1]⟩
  · rwa [outer_value]
  · linarith [cost_bounds.2, ha.2, hb.1]

/-- Literal parameter-only entrance selection for the manuscript example. -/
theorem exists_zero_entrance : ∃ W : CanonicalLeastMiddle.Specification
    (by norm_num : (1:ℝ)<2) (21/10) cost 1 2 3, W.D.gamma = 0 := by
  obtain ⟨W⟩ := CanonicalLeastMiddle.exists_specification (by norm_num : (1:ℝ)<2)
    cost_pos (by norm_num) (by norm_num) (by norm_num) outer_active left_pair_gap
  exact ⟨W,gamma_zero W⟩
end ItoPort.CanonicalEntranceExample
