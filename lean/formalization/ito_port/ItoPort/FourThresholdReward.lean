import Switching.FourThresholdOccupation
import Switching.CompatibleMeasureCertificate
import Switching.PathCycleReward

/-!
# Four-threshold reward and attainment in the actual balanced measure class

The running reward is integrated against the positive Green measures already
constructed in `FourThresholdOccupation`. Their atomic switching mass gives
all four intervention charges, including repeated middle/high excursions.
The resulting objective gap is derived from the actual oriented areas `Q`
and `A23`; no objective-gap or attainment identity is assumed.

With the manuscript's root order, four area bounds, and the two calibration
area equalities, the explicit vector attains the original compact-balanced
measure supremum. This is the measure counterpart of v6.4.3's compatible
certificate (main Lemma M6.1, Supplement S5 and its S6 applications). It does
not construct a stochastic switching policy or prove regenerative realization.
All proof ingredients are existing internal Switching APIs; no external proof
source is copied or adapted.
-/

noncomputable section
namespace ItoPort.FourThresholdReward

open MeasureTheory Set Filter
open Switching Switching.GreenOccupationKernel Switching.FourThresholdOccupation
  Switching.CompatibleAreas
open scoped BigOperators ENNReal

variable {F gamma a zeta beta : ℝ}

/-- Integrating the actual three occupation measures separates the anchor
mean and the three signed Green reward increments. -/
theorem raw_running_reward (hF : 1 < F) (ho : Ordered gamma a zeta beta) (eta : ℝ) :
    (∑ i, ∫ x, GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i) x
      ∂rawOccupation F gamma a zeta beta i) =
      duration F a beta * PairCost.meanReward eta 1 +
        (∫ x in a..beta, CycleNumerator.pairResidual F eta 1 2 x) +
        (∫ x in a..zeta, CycleNumerator.pairResidual F eta 2 3 x) +
        mixingRatio F gamma zeta beta *
          ∫ x in gamma..zeta, CycleNumerator.pairResidual F eta 2 3 x := by
  let R := fun l : ℝ => GeneratorIdentity.reward eta l
  have hu (l lo hi : ℝ) (hl : 0 < lo) (hlh : lo ≤ hi) :
      Integrable (R l) (upwardMeasure F lo hi) :=
    integrable_upward hF hl hlh (GreenTruncatedMoments.reward_integrable hF eta l)
  have hd : Integrable (R 1) (downwardMeasure F a beta) :=
    integrable_downward hF ho.entry_pos ho.entry_lt_exit.le
      (GreenTruncatedMoments.reward_integrable hF eta 1)
  have hanchor : (∫ x, R 1 x ∂downwardMeasure F a beta) +
      (∫ x, R 1 x ∂upwardMeasure F a beta) =
      duration F a beta * PairCost.meanReward eta 1 := by
    have hh := congrArg (fun μ : Measure ℝ => ∫ x, R 1 x ∂μ)
      (upward_add_downward hF ho.entry_pos ho.entry_lt_exit.le)
    rw [integral_add_measure (hu 1 a beta ho.entry_pos ho.entry_lt_exit.le) hd,
      integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ CycleNumerator.duration F a beta from
        (duration_pos hF ho).le), smul_eq_mul] at hh
    change _ = CycleNumerator.duration F a beta * (∫ x, GeneratorIdentity.reward eta 1 x
      ∂GammaMeasure.law F) at hh
    rw [StationaryAnchor.integral_reward_law hF eta 1] at hh
    simpa only [duration, R, add_comm] using hh
  have hsplit : (∫ x, R 2 x ∂upwardMeasure F a zeta) +
      (∫ x, R 2 x ∂upwardMeasure F zeta beta) =
      ∫ x, R 2 x ∂upwardMeasure F a beta := by
    have hh := congrArg (fun μ : Measure ℝ => ∫ x, R 2 x ∂μ)
      (upward_add_adjacent hF ho.entry_pos ho.entry_lt_middle.le ho.middle_lt_exit.le)
    rwa [integral_add_measure (hu 2 a zeta ho.entry_pos ho.entry_lt_middle.le)
      (hu 2 zeta beta ho.middle_pos ho.middle_lt_exit.le)] at hh
  have h12 := GreenOccupationIdentities.integral_reward_difference_upward
    hF ho.entry_pos ho.entry_lt_exit.le eta 1 2
  have h23a := GreenOccupationIdentities.integral_reward_difference_upward
    hF ho.entry_pos ho.entry_lt_middle.le eta 2 3
  have h23g := GreenOccupationIdentities.integral_reward_difference_upward
    hF ho.gamma_pos ho.gamma_lt_middle.le eta 2 3
  rw [integral_sub (hu 2 a beta ho.entry_pos ho.entry_lt_exit.le)
    (hu 1 a beta ho.entry_pos ho.entry_lt_exit.le)] at h12
  rw [integral_sub (hu 3 a zeta ho.entry_pos ho.entry_lt_middle.le)
    (hu 2 a zeta ho.entry_pos ho.entry_lt_middle.le)] at h23a
  rw [integral_sub (hu 3 gamma zeta ho.gamma_pos ho.gamma_lt_middle.le)
    (hu 2 gamma zeta ho.gamma_pos ho.gamma_lt_middle.le)] at h23g
  simp only [rawOccupation, CompatibleMeasureCertificate.levels,
    Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero]
  rw [integral_rawMiddle hF ho (GreenTruncatedMoments.reward_integrable hF eta 2),
    integral_add_measure (hu 3 a zeta ho.entry_pos ho.entry_lt_middle.le)
      ((hu 3 gamma zeta ho.gamma_pos ho.gamma_lt_middle.le).smul_measure
        ENNReal.ofReal_ne_top), integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (mixingRatio_pos hF ho).le]
  rw [← h12, ← h23a, ← h23g, ← hanchor]
  dsimp only [R] at hsplit ⊢
  linear_combination hsplit

/-- Reciprocal flux is integrable for either orientation between positive endpoints. -/
theorem reciprocal_flux_integrable {lo hi : ℝ} (hF : 1 < F)
    (hl : 0 < lo) (hh : 0 < hi) :
    IntervalIntegrable (fun x => (GreenPoisson.flux F x)⁻¹) volume lo hi := by
  rcases le_total lo hi with h | h
  · exact CycleNumerator.reciprocal_flux_intervalIntegrable hF hl h
  · exact (CycleNumerator.reciprocal_flux_intervalIntegrable hF hh h).symm

/-- The shifted pair-curve integral is its actual Green reward increment
plus the corresponding stationary-mean correction, also for reversed bounds. -/
theorem shifted_curve_integral {lo hi : ℝ} (hF : 1 < F)
    (hl : 0 < lo) (hh : 0 < hi) (eta i j c : ℝ) :
    (∫ x in lo..hi, (PairArea.curve F eta i j x - c) / GreenPoisson.flux F x) =
      (∫ x in lo..hi, CycleNumerator.pairResidual F eta i j x) +
        (PairCost.meanReward eta i - c) * CycleNumerator.duration F lo hi := by
  calc
    _ = ∫ x in lo..hi, CycleNumerator.pairResidual F eta i j x +
        (PairCost.meanReward eta i - c) * (GreenPoisson.flux F x)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [← PairArea.curve_sub_anchor_div_flux hF ((lt_min hl hh).trans_le hx.1) eta i j]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add
        ((CycleNumerator.pairResidual_continuous hF eta i j).intervalIntegrable lo hi)
        ((reciprocal_flux_integrable hF hl hh).const_mul _),
        intervalIntegral.integral_const_mul]
      rfl

/-- `K23` uses the label-2 stationary mean, so only the `k` correction remains. -/
theorem middle_integral {lo hi : ℝ} (hF : 1 < F)
    (hl : 0 < lo) (hh : 0 < hi) (eta k : ℝ) :
    (∫ x in lo..hi, (middleIncrement F eta x - k) / GreenPoisson.flux F x) =
      (∫ x in lo..hi, CycleNumerator.pairResidual F eta 2 3 x) -
        k * CycleNumerator.duration F lo hi := by
  have he : (fun x => (middleIncrement F eta x - k) / GreenPoisson.flux F x) =
      fun x => (PairArea.curve F eta 2 3 x - (PairCost.meanReward eta 2 + k)) /
        GreenPoisson.flux F x := by
    funext x
    unfold middleIncrement
    ring
  rw [he, shifted_curve_integral hF hl hh]
  ring

/-- The actual unnormalized running reward, expressed in the manuscript's
oriented areas. No root or calibration equation is needed for this identity. -/
theorem raw_running_reward_eq_areas (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta g k : ℝ) :
    (∑ i, ∫ x, GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i) x
      ∂rawOccupation F gamma a zeta beta i) =
      g * duration F a beta + coupling F eta g k gamma a beta +
        (1 + mixingRatio F gamma zeta beta) * area23 F eta k gamma zeta := by
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((CycleNumerator.pairResidual_continuous hF eta 2 3).intervalIntegrable a gamma)
    ((CycleNumerator.pairResidual_continuous hF eta 2 3).intervalIntegrable gamma zeta)
  have hd1 := intervalIntegral.integral_add_adjacent_intervals
    (reciprocal_flux_integrable hF ho.entry_pos ho.gamma_pos)
    (reciprocal_flux_integrable hF ho.gamma_pos ho.middle_pos)
  have hd2 := intervalIntegral.integral_add_adjacent_intervals
    (reciprocal_flux_integrable hF ho.entry_pos ho.middle_pos)
    (reciprocal_flux_integrable hF ho.middle_pos ho.exit_pos)
  have hm := mixingRatio_mul_duration hF ho
  change CycleNumerator.duration F a gamma + CycleNumerator.duration F gamma zeta =
    CycleNumerator.duration F a zeta at hd1
  change CycleNumerator.duration F a zeta + CycleNumerator.duration F zeta beta =
    duration F a beta at hd2
  have hd : CycleNumerator.duration F a gamma +
      (1 + mixingRatio F gamma zeta beta) * CycleNumerator.duration F gamma zeta =
      duration F a beta := by linarith
  unfold coupling area23
  have he : (fun x => (PairArea.curve F eta 1 2 x - g + k) / GreenPoisson.flux F x) =
      fun x => (PairArea.curve F eta 1 2 x - (g - k)) / GreenPoisson.flux F x := by
    funext x
    ring
  rw [raw_running_reward hF ho eta, he,
    shifted_curve_integral hF ho.entry_pos ho.exit_pos,
    middle_integral hF ho.entry_pos ho.gamma_pos,
    middle_integral hF ho.gamma_pos ho.middle_pos]
  change _ = g * duration F a beta +
    ((∫ x in a..beta, CycleNumerator.pairResidual F eta 1 2 x) +
      (PairCost.meanReward eta 1 - (g - k)) * duration F a beta +
      ((∫ x in a..gamma, CycleNumerator.pairResidual F eta 2 3 x) -
        k * CycleNumerator.duration F a gamma)) +
    (1 + mixingRatio F gamma zeta beta) *
      ((∫ x in gamma..zeta, CycleNumerator.pairResidual F eta 2 3 x) -
        k * CycleNumerator.duration F gamma zeta)
  linear_combination -hi + k * hd

/-- The gap of the actual normalized occupation-flow objective. The factor
`3 + 2ρ` is the mass of the actual four directed switching measures. -/
theorem objective_sub_eq (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    (eta cost g k : ℝ) :
    OccupationGap.objective (occupation F gamma a zeta beta) (switching F gamma a zeta beta)
      (fun i => GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i)) cost - g =
      (coupling F eta g k gamma a beta - cost +
        (1 + mixingRatio F gamma zeta beta) * (area23 F eta k gamma zeta - 2 * cost)) /
        duration F a beta := by
  unfold OccupationGap.objective occupation
  simp only [integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (duration_pos hF ho).le, smul_eq_mul]
  rw [← Finset.mul_sum, raw_running_reward_eq_areas hF ho eta g k, switching_mass hF ho]
  field_simp [(duration_pos hF ho).ne']
  ring

/-- Calibration of the two actual areas gives the objective `g`. -/
theorem objective_eq_of_calibration (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    {eta cost g k : ℝ} (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    OccupationGap.objective (occupation F gamma a zeta beta) (switching F gamma a zeta beta)
      (fun i => GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i)) cost = g := by
  have he := objective_sub_eq hF ho eta cost g k
  rw [hQ, h23] at he
  simp only [sub_self, mul_zero, add_zero, zero_div] at he
  exact sub_eq_zero.mp he

/-- The six-root compatible chart supplies the four ordered intervention states. -/
theorem ordered_of_rootOrder {eta g k u b : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta) : Ordered gamma a zeta beta :=
  ⟨h.gamma_pos, h.gamma_lt_a, h.a_lt_u.trans h.u_lt_zeta, h.zeta_lt_b.trans h.b_lt_beta⟩

/-- The actual balanced-measure vector earns `g` at the calibrated areas. -/
theorem gain_eq_of_calibration (hF : 1 < F) (ho : Ordered gamma a zeta beta)
    {eta cost g k : ℝ} (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
      (policy hF ho) eta = g := by
  have hR : OccupationPremium.reward CompatibleMeasureCertificate.levels (fun _ => 0) id eta =
      fun i => GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i) := by
    funext i x
    unfold OccupationPremium.reward GeneratorIdentity.reward
    dsimp only [id_eq]
    ring
  change OccupationGap.objective (occupation F gamma a zeta beta) (switching F gamma a zeta beta)
    (OccupationPremium.reward CompatibleMeasureCertificate.levels (fun _ => 0) id eta) cost = g
  rw [hR]
  exact objective_eq_of_calibration hF ho hQ h23

/-- The original compact-balanced measure supremum equals the certified level.
The lower bound is supplied by the explicit four-threshold vector, not by
an assumed policy reward or an assumed attainment theorem. -/
theorem value_eq {eta cost g k u b : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    BalancedPremium.value F 2 CompatibleMeasureCertificate.levels (fun _ => 0) cost eta = g := by
  apply le_antisymm (CompatibleMeasureCertificate.value_le h hf)
  rw [← gain_eq_of_calibration h.parameter (ordered_of_rootOrder h) hQ h23]
  exact BalancedPremium.gain_le_value h.parameter CompatibleMeasureCertificate.levels
    (fun _ => 0) hf.cost_nonneg (policy h.parameter (ordered_of_rootOrder h)) eta

/-- An explicit attaining vector for the original measure problem. Every
competing vector is bounded by its actual integrated reward. -/
theorem attainment {eta cost g k u b : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
        (policy h.parameter (ordered_of_rootOrder h)) eta = g ∧
      BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
        (policy h.parameter (ordered_of_rootOrder h)) eta =
        BalancedPremium.value F 2 CompatibleMeasureCertificate.levels (fun _ => 0) cost eta ∧
      ∀ p : BalancedPremium.Policy F 2,
        BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost p eta ≤
          BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
            (policy h.parameter (ordered_of_rootOrder h)) eta := by
  have hg := gain_eq_of_calibration h.parameter (ordered_of_rootOrder h) hQ h23
  exact ⟨hg, hg.trans (value_eq h hf hQ h23).symm,
    fun p => (CompatibleMeasureCertificate.gain_le h hf p).trans_eq hg.symm⟩

/-- Every actual switching atom is calibrated by the compatible bias. This
is an almost-everywhere assertion for the constructed switching measures. -/
theorem switching_calibrated {eta cost g k u b : ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost)
    (e : OccupationGap.Edge (Fin 3)) :
    ∀ᵐ x ∂switching F gamma a zeta beta e,
      OccupationGap.biasDifference (CompatibleBias.bias F eta cost g k gamma a b beta) e x = cost := by
  have hc := CompatibleBiasStrip.four_threshold_calibration h hQ h23
  apply Measure.ae_smul_measure
  unfold rawSwitching
  rw [ae_finsetSum_measure_iff]
  intro t _
  split_ifs with he
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq, Filter.eventually_pure]
    rw [← he]
    fin_cases t
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  · simp

end ItoPort.FourThresholdReward
