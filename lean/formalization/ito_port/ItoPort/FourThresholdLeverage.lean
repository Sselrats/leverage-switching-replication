import ItoPort.FourThresholdReward
import ItoPort.ContactBranches

/-!
# The actual four-threshold occupation slope

This module calculates the mean leverage of the original four-threshold
balanced occupation measures. Only positive ordered thresholds are required.
The resulting premium coefficient is the contact expression in the paper;
no stochastic realization or exposure identity is assumed here.
-/

noncomputable section
namespace ItoPort.FourThresholdLeverage
open Switching FourThresholdOccupation GreenOccupationKernel MeasureTheory Set
open scoped ENNReal BigOperators

variable {F gamma a zeta beta : ℝ}

/-- The paper's four-threshold slope, with the actual 2--3 band slope. -/
def ellQ (F gamma a zeta beta : ℝ) : ℝ :=
  1 + (ContactArea.A F beta + ContactArea.A F gamma - 2 * ContactArea.A F a +
    (PairPremiumDerivative.bandSlope F 2 3 gamma zeta - 2) *
      (ContactArea.E F beta - ContactArea.E F gamma)) / CycleNumerator.duration F a beta

/-- The mixing multiplier is the ratio of the two actual durations. -/
theorem one_add_mixingRatio (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    1 + mixingRatio F gamma zeta beta =
      (ContactArea.E F beta - ContactArea.E F gamma) /
        (ContactArea.E F zeta - ContactArea.E F gamma) := by
  have hd : ContactArea.E F zeta - ContactArea.E F gamma ≠ 0 := by
    rw [ContactArea.E_sub_eq_duration hF ho.gamma_pos ho.middle_pos]
    exact (CycleNumerator.duration_pos hF ho.gamma_pos ho.gamma_lt_middle).ne'
  unfold mixingRatio
  rw [← ContactArea.E_sub_eq_duration hF ho.middle_pos ho.exit_pos,
    ← ContactArea.E_sub_eq_duration hF ho.gamma_pos ho.middle_pos]
  field_simp
  ring

/-- The middle pair's actual occupation slope is two plus its normalized
upward mass. -/
theorem middle_bandSlope (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    PairPremiumDerivative.bandSlope F 2 3 gamma zeta =
      2 + (ContactArea.A F zeta - ContactArea.A F gamma) /
        (ContactArea.E F zeta - ContactArea.E F gamma) := by
  have hd := CycleNumerator.duration_pos hF ho.gamma_pos ho.gamma_lt_middle
  have heq : (fun y => PairPremiumDerivative.leverageCurve F 2 3 y / GreenPoisson.flux F y) =
      fun y => 2 * (GreenPoisson.flux F y)⁻¹ + GreenPoisson.upwardDensity F y := by
    funext y
    simp only [PairPremiumDerivative.leverageCurve, GreenPoisson.upwardDensity]
    ring
  have hi : IntervalIntegrable (fun y => (GreenPoisson.flux F y)⁻¹) volume gamma zeta :=
    CycleNumerator.reciprocal_flux_intervalIntegrable hF ho.gamma_pos ho.gamma_lt_middle.le
  unfold PairPremiumDerivative.bandSlope PairPremiumDerivative.slopeIntegral
  rw [heq, intervalIntegral.integral_add
    (hi.const_mul 2)
    (GreenPoisson.upwardDensity_intervalIntegrable hF ho.gamma_pos ho.middle_pos),
    intervalIntegral.integral_const_mul]
  change (2 * CycleNumerator.duration F gamma zeta + GreenPoisson.upward F zeta gamma) / _ = _
  rw [ContactArea.A_sub_eq_upward hF ho.gamma_pos ho.middle_pos,
    ContactArea.E_sub_eq_duration hF ho.gamma_pos ho.middle_pos]
  field_simp

/-- Direct mass calculation for the three actual occupation measures. -/
theorem meanLeverage_primitive (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    BalancedPremium.meanLeverage (policy hF ho) CompatibleMeasureCertificate.levels =
      1 + (ContactArea.A F beta + ContactArea.A F zeta - 2 * ContactArea.A F a +
        mixingRatio F gamma zeta beta * (ContactArea.A F zeta - ContactArea.A F gamma)) /
          CycleNumerator.duration F a beta := by
  have := GammaMeasure.law_isProbabilityMeasure hF
  have := upwardMeasure_finite hF ho.entry_pos ho.entry_lt_exit.le
  have := downwardMeasure_finite hF ho.entry_pos ho.entry_lt_exit.le
  have := upwardMeasure_finite hF ho.entry_pos ho.entry_lt_middle.le
  have := upwardMeasure_finite hF ho.gamma_pos ho.gamma_lt_middle.le
  have := upwardMeasure_finite hF ho.middle_pos ho.middle_lt_exit.le
  have : IsFiniteMeasure (ENNReal.ofReal (mixingRatio F gamma zeta beta) •
      upwardMeasure F gamma zeta) :=
    (upwardMeasure F gamma zeta).smul_finite ENNReal.ofReal_ne_top
  have hm : (rawMiddle F gamma zeta beta).real univ =
      (upwardMeasure F zeta beta).real univ -
        mixingRatio F gamma zeta beta * (upwardMeasure F gamma zeta).real univ := by
    simpa using integral_rawMiddle hF ho (integrable_const (μ := GammaMeasure.law F) (1 : ℝ))
  have hd := congrArg (fun μ : Measure ℝ => μ.real univ)
    (upward_add_downward hF ho.entry_pos ho.entry_lt_exit.le)
  rw [measureReal_add_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (CycleNumerator.duration_pos hF ho.entry_pos ho.entry_lt_exit).le] at hd
  have hprob : (GammaMeasure.law F).real univ = 1 := by simp
  rw [hprob, mul_one] at hd
  have huab := GreenOccupationIdentities.upward_mass hF ho.entry_pos ho.entry_lt_exit.le
  have huaζ := GreenOccupationIdentities.upward_mass hF ho.entry_pos ho.entry_lt_middle.le
  have huγζ := GreenOccupationIdentities.upward_mass hF ho.gamma_pos ho.gamma_lt_middle.le
  have huζβ := GreenOccupationIdentities.upward_mass hF ho.middle_pos ho.middle_lt_exit.le
  rw [← ContactArea.A_sub_eq_upward hF ho.entry_pos ho.exit_pos] at huab
  rw [← ContactArea.A_sub_eq_upward hF ho.entry_pos ho.middle_pos] at huaζ
  rw [← ContactArea.A_sub_eq_upward hF ho.gamma_pos ho.middle_pos] at huγζ
  rw [← ContactArea.A_sub_eq_upward hF ho.middle_pos ho.exit_pos] at huζβ
  simp only [BalancedPremium.meanLeverage, OccupationPremium.meanLeverage,
    BalancedPremium.occupation, policy, occupation, measureReal_ennreal_smul_apply,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (duration_pos hF ho).le]
  simp only [rawOccupation, CompatibleMeasureCertificate.levels, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  rw [measureReal_add_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (mixingRatio_pos hF ho).le, hm, huaζ, huγζ, huζβ]
  rw [huab] at hd
  change _ = 1 + _ / duration F a beta
  have hJ : duration F a beta ≠ 0 := (duration_pos hF ho).ne'
  field_simp
  dsimp [duration] at *
  nlinarith

/-- The actual occupation mean equals the paper's contact slope formula. -/
theorem meanLeverage_eq (hF : 1 < F) (ho : Ordered gamma a zeta beta) :
    BalancedPremium.meanLeverage (policy hF ho) CompatibleMeasureCertificate.levels =
      ellQ F gamma a zeta beta := by
  rw [meanLeverage_primitive hF ho]
  unfold ellQ
  rw [middle_bandSlope hF ho]
  have hm := one_add_mixingRatio hF ho
  have hd : ContactArea.E F zeta - ContactArea.E F gamma ≠ 0 := by
    rw [ContactArea.E_sub_eq_duration hF ho.gamma_pos ho.middle_pos]
    exact (CycleNumerator.duration_pos hF ho.gamma_pos ho.gamma_lt_middle).ne'
  congr 1
  apply congrArg (fun v : ℝ => v / CycleNumerator.duration F a beta)
  have hmul : (1 + mixingRatio F gamma zeta beta) *
      (ContactArea.E F zeta - ContactArea.E F gamma) =
      ContactArea.E F beta - ContactArea.E F gamma := (eq_div_iff hd).mp hm
  field_simp
  linear_combination (ContactArea.A F zeta - ContactArea.A F gamma) * hmul

/-- The original measure objective is affine in premium with this exact slope. -/
theorem gain_affine (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (cost nominal premium : ℝ) :
    BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost (policy hF ho) premium =
      BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost (policy hF ho) nominal +
        ellQ F gamma a zeta beta * (premium - nominal) := by
  rw [BalancedPremium.gain_affine hF, meanLeverage_eq hF ho]

/-- Literal occupation-integral objective version of premium affinity. -/
theorem objective_affine (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (cost nominal premium : ℝ) :
    OccupationGap.objective (occupation F gamma a zeta beta) (switching F gamma a zeta beta)
        (fun i => GeneratorIdentity.reward premium (CompatibleMeasureCertificate.levels i)) cost =
      OccupationGap.objective (occupation F gamma a zeta beta) (switching F gamma a zeta beta)
        (fun i => GeneratorIdentity.reward nominal (CompatibleMeasureCertificate.levels i)) cost +
          ellQ F gamma a zeta beta * (premium - nominal) := by
  have hr (e : ℝ) : OccupationPremium.reward CompatibleMeasureCertificate.levels (fun _ => 0) id e =
      fun i => GeneratorIdentity.reward e (CompatibleMeasureCertificate.levels i) := by
    funext i y
    unfold OccupationPremium.reward GeneratorIdentity.reward
    dsimp only [id_eq]
    ring
  have hh := gain_affine hF ho cost nominal premium
  change OccupationGap.objective (occupation F gamma a zeta beta) (switching F gamma a zeta beta)
      (OccupationPremium.reward CompatibleMeasureCertificate.levels (fun _ => 0) id premium) cost =
    OccupationGap.objective (occupation F gamma a zeta beta) (switching F gamma a zeta beta)
      (OccupationPremium.reward CompatibleMeasureCertificate.levels (fun _ => 0) id nominal) cost + _ at hh
  rwa [hr premium, hr nominal] at hh

/-- At an actual active 2--3 level, the ordered contact roots coincide with
the canonical optimal pair roots by strict monotonicity on each side. -/
theorem canonical_middle_roots {eta cost g u b : ℝ}
    (h : CompatibleAreas.RootOrder F eta g (ContactBranches.auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (ha : PairPremiumRegularity.Active F cost 2 3 eta) :
    gamma = PairPremiumRegularity.lower F cost 2 3 eta ∧
      zeta = PairPremiumRegularity.upper F cost 2 3 eta := by
  have hs := PairPremiumRegularity.roots_spec h.parameter hc
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3) ha
  have hγ : PairArea.curve F eta 2 3 gamma = PairPremiumRegularity.value F cost 2 3 eta := by
    have hr := h.gamma_root
    unfold CompatibleAreas.middleIncrement ContactBranches.auxLevel at hr
    linarith
  have hζ : PairArea.curve F eta 2 3 zeta = PairPremiumRegularity.value F cost 2 3 eta := by
    have hr := h.zeta_root
    unfold CompatibleAreas.middleIncrement ContactBranches.auxLevel at hr
    linarith
  constructor
  · exact (PairArea.curve_strictMonoOn h.parameter h.premium
      (by norm_num : (2 : ℝ) < 3) (by norm_num : 0 < ((2 : ℝ) + 3) / 2)).injOn
      ⟨h.gamma_pos.le, (CompatibleBiasStrip.upper_peaks h).1.le⟩
      ⟨hs.1.le, hs.2.1.le⟩ (hγ.trans hs.2.2.2.1.symm)
  · exact (PairArea.curve_strictAntiOn h.parameter h.premium
      (by norm_num : (2 : ℝ) < 3) (by norm_num : 0 < ((2 : ℝ) + 3) / 2)).injOn
      (CompatibleBiasStrip.upper_peaks h).2.le hs.2.2.1.le (hζ.trans hs.2.2.2.2.1.symm)

/-- The middle band slope in the direct occupation computation is the
actual derivative of the optimal 2--3 value at contact. -/
theorem middle_bandSlope_eq_actual {eta cost g u b : ℝ}
    (h : CompatibleAreas.RootOrder F eta g (ContactBranches.auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (ha : PairPremiumRegularity.Active F cost 2 3 eta) :
    PairPremiumDerivative.bandSlope F 2 3 gamma zeta = ContactBranches.middleSlope F cost eta := by
  obtain ⟨hγ, hζ⟩ := canonical_middle_roots h hc ha
  rw [hγ, hζ]
  rfl

/-- The direct mean-leverage formula with the actual optimal-pair slope,
matching the transverse-contact expression. -/
theorem ellQ_eq_actual_middleSlope {eta cost g u b : ℝ}
    (h : CompatibleAreas.RootOrder F eta g (ContactBranches.auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (ha : PairPremiumRegularity.Active F cost 2 3 eta) :
    ellQ F gamma a zeta beta =
      1 + (ContactArea.A F beta + ContactArea.A F gamma - 2 * ContactArea.A F a +
        (ContactBranches.middleSlope F cost eta - 2) *
          (ContactArea.E F beta - ContactArea.E F gamma)) / CycleNumerator.duration F a beta := by
  unfold ellQ
  rw [middle_bandSlope_eq_actual h hc ha]

end ItoPort.FourThresholdLeverage
