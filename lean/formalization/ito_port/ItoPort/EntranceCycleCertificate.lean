import ItoPort.CanonicalEntranceExample
import ItoPort.EntranceCycleData

/-! Certified point enclosures for the actual canonical entrance excursion.
The entry state is the exact rational 2.00694. The boundaries, cost, bias,
and scale duration remain their actual analytic definitions. -/
noncomputable section
namespace ItoPort.EntranceCycleCertificate
open Switching Set MeasureTheory CanonicalObstacleShape
open CanonicalEntranceExample EntranceCycleData

def lower : ℝ := PairPremiumRegularity.lower 2 cost 1 3 (21/10)
def upper : ℝ := PairPremiumRegularity.upper 2 cost 1 3 (21/10)
def middle : ℝ → ℝ := CanonicalMiddleRegularity.middle
  (by norm_num : (1:ℝ)<2) (21/10) cost 1 2 3
abbrev Specification := CanonicalLeastMiddle.Specification
  (by norm_num : (1:ℝ)<2) (21/10) cost 1 2 3

def duration (W : Specification) : ℝ := ContactArea.E 2 W.D.beta - ContactArea.E 2 lower
def delta : ℝ := middle entry - ActivePairBias.upperBias 2 (21/10) 1 3 (221/100) upper entry - cost

theorem cost_fine : 15084884773/10000000000 < cost ∧ cost < 1885610597/1250000000 := by
  have hl := CertifiedPairBrackets.bandArea_le_area (F:=2) (eta:=21/10) (i:=1) (j:=3)
    (g:=221/100) (a:=aHi) (b:=bLo) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [PairCost.meanReward])
    (by norm_num [aHi]) (by norm_num [aHi,bLo])
  have hu := CertifiedPairBrackets.area_le_bandArea (F:=2) (eta:=21/10) (i:=1) (j:=3)
    (g:=221/100) (g0:=220999999999/100000000000) (a:=aLo) (b:=bHi)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [aLo]) (by norm_num [aLo,PairArea.peak])
    (by norm_num [bHi,PairArea.peak]) (by norm_num)
    shift_a.le a_lo.le shift_b.le b_hi.le
  unfold cost
  constructor <;> linarith [area_lo,area_hi]

theorem roots_fine : lower ∈ Icc aLo aHi ∧ upper ∈ Icc bLo bHi := by
  obtain ⟨ha,hap,hpb,hea,heb,_⟩ := PairPremiumRegularity.roots_spec
    (by norm_num : (1:ℝ)<2) cost_pos (by norm_num) (by norm_num) outer_active
  rw [outer_value] at hea heb
  constructor
  · exact CertifiedPairBrackets.lower_root_bounds (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨ha.le,hap.le⟩ hea
      (by norm_num [aLo,PairArea.peak]) (by norm_num [aHi,PairArea.peak]) a_lo.le a_hi.le
  · exact CertifiedPairBrackets.upper_root_bounds (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hpb.le heb
      (by norm_num [bLo,PairArea.peak]) (by norm_num [bHi,PairArea.peak]) b_lo.le b_hi.le

theorem beta_bounds (W : Specification) : W.D.beta ∈ Icc betaLo betaHi := by
  have he := W.right_equation
  rw [W.entrance_equation (gamma_zero W),sub_zero,outer_value] at he
  exact CertifiedPairBrackets.upper_root_bounds (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ((le_max_right _ _).trans W.beta_gt.le) he
    (by norm_num [betaLo,PairArea.peak]) (by norm_num [betaHi,PairArea.peak]) beta_lo.le beta_hi.le

theorem geometry (W : Specification) :
    0 < lower ∧ lower < entry ∧ entry < upper ∧ entry < W.D.beta := by
  have ha := roots_fine.1
  have hb := roots_fine.2
  have hd := beta_bounds W
  norm_num [aLo,aHi,bLo,bHi,betaLo,betaHi,entry] at ha hb hd ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem theta_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ThetaKernel.theta 2 y := by
  have h := ThetaTaylor.theta_poly_le 0 hy
  norm_num [ThetaPolynomial.poly] at h
  linarith

private theorem theta_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ThreeLevelDuration.thetaIntegral a ≤ ThreeLevelDuration.thetaIntegral b := by
  have h : 0 ≤ ∫ y in a..b, ThetaKernel.theta 2 y :=
    intervalIntegral.integral_nonneg hab (fun y hy => theta_nonneg (ha.trans hy.1))
  rw [ThreeLevelDuration.theta_integral_sub] at h
  linarith

private theorem down_mono {a b c d : ℝ} (hc : 0 < c) (hca : c ≤ a)
    (hab : a ≤ b) (hbd : b ≤ d) :
    GreenPoisson.downward 2 a b ≤ GreenPoisson.downward 2 c d := by
  apply intervalIntegral.integral_mono_interval hca hab hbd
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (GreenPoisson.downwardDensity_pos (by norm_num : (1:ℝ)<2) (hc.trans hy.1)).le
  · exact GreenPoisson.downwardDensity_intervalIntegrable (by norm_num) hc
      (hc.trans_le (hca.trans (hab.trans hbd)))

theorem primitive_bounds (W : Specification) :
    ThreeLevelDuration.thetaIntegral lower ∈ Ioo (4589956471/10000000000) (4589956473/10000000000) ∧
    ThreeLevelDuration.thetaIntegral W.D.beta ∈ Ioo (4661943057/50000000) (9323886117/100000000) ∧
    GreenPoisson.downward 2 lower W.D.beta ∈ Ioo (35033919441/10000000000) (7006783889/2000000000) := by
  have ha := roots_fine.1
  have hb := beta_bounds W
  have hl0 := (geometry W).1
  have hab : lower ≤ W.D.beta := ((geometry W).2.1.trans (geometry W).2.2.2).le
  refine ⟨⟨theta_a_lo.trans_le (theta_mono (by norm_num [aLo]) ha.1),
    (theta_mono hl0.le ha.2).trans_lt theta_a_hi⟩,
    ⟨theta_beta_lo.trans_le (theta_mono (by norm_num [betaLo]) hb.1),
    (theta_mono ((geometry W).1.trans ((geometry W).2.1.trans (geometry W).2.2.2)).le hb.2).trans_lt theta_beta_hi⟩,
    ?_⟩
  constructor
  · have h := down_mono hl0 ha.2 (by norm_num [aHi,betaLo]) hb.1
    rw [ShapeTwoEntranceHeight.downward_eq (by norm_num [aHi]) (by norm_num [aHi,betaLo])] at h
    exact down_lo.trans_le h
  · have h := down_mono (by norm_num [aLo]) ha.1 hab hb.2
    rw [ShapeTwoEntranceHeight.downward_eq (a:=aLo) (b:=betaHi)
      (by norm_num [aLo]) (by norm_num [aLo,betaHi])] at h
    exact h.trans_lt down_hi

private theorem duration_eq (W : Specification) : duration W =
    GreenPoisson.downward 2 lower W.D.beta + ThreeLevelDuration.thetaIntegral W.D.beta -
      ThreeLevelDuration.thetaIntegral lower := by
  have hg := geometry W
  have hab := hg.2.1.trans hg.2.2.2
  rw [duration,ContactArea.E_sub_eq_duration (by norm_num) hg.1 (hg.1.trans hab),
    ThreeLevelDuration.duration_two_eq hg.1 hab.le,
    ShapeTwoEntranceHeight.downward_eq hg.1 hab.le, ThreeLevelDuration.theta_integral_sub]
  ring

theorem duration_bounds (W : Specification) :
    481416287/5000000 < duration W ∧ duration W < 38513303/400000 := by
  have hp := primitive_bounds W
  rw [duration_eq]
  constructor <;> linarith [hp.1.1,hp.1.2,hp.2.1.1,hp.2.1.2,hp.2.2.1,hp.2.2.2]

private theorem primitive_before {eta r j g b z : ℝ} (hz : 0 ≤ z) (hzb : z ≤ b) :
    ActivePairBias.primitive 2 eta r j g b z =
      (g-PairCost.meanReward eta j)*ThreeLevelDuration.thetaIntegral z-j^2*z/2 := by
  have heq : ActivePairBias.primitive 2 eta r j g b z =
      ∫ y in (0:ℝ)..z, ActivePairBias.entranceSlope 2 eta j g y := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact ite_eq_left (((uIcc_of_le hz ▸ hy).2).trans hzb)
  rw [heq]
  simp only [ActivePairBias.entranceSlope]
  rw [intervalIntegral.integral_sub
    (((ThetaKernel.theta_continuous (by norm_num : (1:ℝ)<2)).const_mul _).intervalIntegrable 0 z)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul,ThreeLevelDuration.thetaIntegral]
  ring

private theorem middle_difference (W : Specification) : middle entry - middle W.D.beta =
    particular 2 (21/10) (221/100) 2 entry - particular 2 (21/10) (221/100) 2 W.D.beta := by
  have hg := geometry W
  have hbp : 0 < W.D.beta := hg.1.trans (hg.2.1.trans hg.2.2.2)
  have hC := CanonicalMajorantExistence.majorant_continuous (by norm_num : (1:ℝ)<2)
    cost_pos (by norm_num) (by norm_num) (by norm_num) outer_active left_pair_gap
  have hm : W.D.slope = 0 := by
    have hk := W.entrance_equation (gamma_zero W)
    rw [W.k_eq_neg_slope] at hk
    linarith
  have hz := CanonicalEntranceCriterion.affine_closed W.D (by norm_num) hC
    ⟨by norm_num [entry],by rw [gamma_zero W]; norm_num [entry],hg.2.2.2.le⟩
  have hb := CanonicalEntranceCriterion.affine_closed W.D (by norm_num) hC
    ⟨hbp,W.D.gamma_lt_beta.le,le_rfl⟩
  unfold middle
  rw [CanonicalMiddleRegularity.middle_positive (by norm_num) _ _ _ _ _ (by norm_num [entry]),
    CanonicalMiddleRegularity.middle_positive (by norm_num) _ _ _ _ _ hbp]
  unfold CanonicalMiddleRegularity.lift
  dsimp only at hz hb
  rw [hz,hb,hm,outer_value]
  ring

/-- Exact excess, retaining the actual cost and the implicit actual roots. -/
theorem delta_formula (W : Specification) : delta =
    -3*cost + (41/100)*ThreeLevelDuration.thetaIntegral lower - 4*lower -
      (61/100)*GreenPoisson.downward 2 lower W.D.beta + (3/2)*W.D.beta -
      (1/100)*ThreeLevelDuration.thetaIntegral W.D.beta -
      (2/5)*ThreeLevelDuration.thetaIntegral entry + (5/2)*entry := by
  have hg := geometry W
  have hd := middle_difference W
  have hb := W.right_contact W.D.beta (hg.1.trans (hg.2.1.trans hg.2.2.2)) le_rfl
  change middle W.D.beta = _ at hb
  unfold CanonicalObstacleShape.lower at hb
  rw [outer_value] at hb
  change middle W.D.beta = ActivePairBias.lowerBias 2 (21/10) cost 1 3 (221/100) lower W.D.beta - cost at hb
  have hs := PairPremiumRegularity.roots_spec (by norm_num : (1:ℝ)<2)
    cost_pos (by norm_num) (by norm_num) outer_active
  have hr := hs.2.2.2.1
  rw [outer_value] at hr
  have hp := ShapeTwoEntranceHeight.primitive_eq hg.1 (hg.2.1.trans hg.2.2.2).le hr
  have hz := primitive_before (eta:=21/10) (r:=1) (j:=3) (g:=221/100)
    (by norm_num [entry] : (0:ℝ)≤entry) hg.2.2.1.le
  have hAz := CanonicalObstacleLimits.A_eq_theta_integral (by norm_num : (1:ℝ)<2)
    (by norm_num [entry] : (0:ℝ)<entry)
  have hAb := CanonicalObstacleLimits.A_eq_theta_integral (by norm_num : (1:ℝ)<2)
    (hg.1.trans (hg.2.1.trans hg.2.2.2))
  rw [hb] at hd
  unfold ActivePairBias.lowerBias particular at hd
  rw [hp,hAz,hAb,ThreeLevelDuration.theta_integral_sub,ThreeLevelDuration.theta_integral_sub] at hd
  unfold delta ActivePairBias.upperBias
  rw [hz]
  norm_num [PairCost.meanReward] at hd ⊢
  linarith

theorem delta_bounds (W : Specification) :
    1274483/5000000 < delta ∧ delta < 2548967/10000000 := by
  have hp := primitive_bounds W
  have ha := roots_fine.1
  have hb := beta_bounds W
  have hzeL := theta_entry_lo
  have hzeU := theta_entry_hi
  norm_num [entry] at hzeL hzeU
  rw [delta_formula W]
  norm_num [aLo,aHi,betaLo,betaHi,entry] at ha hb ⊢
  constructor <;> linarith [cost_fine.1,cost_fine.2,hp.1.1,hp.1.2,hp.2.1.1,hp.2.1.2,
    hp.2.2.1,hp.2.2.2,hzeL,hzeU]

theorem gain_increment_bounds (W : Specification) :
    26473/10000000 < delta/duration W ∧ delta/duration W < 13237/5000000 := by
  have hd := delta_bounds W
  have hJ := duration_bounds W
  have hp : 0 < duration W := by linarith
  constructor
  · apply (lt_div_iff₀ hp).mpr
    nlinarith
  · apply (div_lt_iff₀ hp).mpr
    nlinarith
end ItoPort.EntranceCycleCertificate
