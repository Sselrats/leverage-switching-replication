import Switching.PairActiveRoots

/-!
# The instantaneous reward envelope and the zero-cost pair value

The curve maximum is the actual Gamma integral of the pointwise best
reward. It bounds every feasible objective at nonnegative cost. In the
low-premium regime, the proved active-band limit shows that this is the
zero-cost supremum; no zero-cost optimizer or stochastic rule is asserted.
-/

noncomputable section
namespace Switching.PairFrictionlessValue
open Set MeasureTheory Filter
open scoped Topology BigOperators

def envelope (eta i j x : ℝ) : ℝ :=
  max (GeneratorIdentity.reward eta i x) (GeneratorIdentity.reward eta j x)

theorem envelope_integrable {F : ℝ} (hF : 1 < F) (eta i j : ℝ) :
    Integrable (envelope eta i j) (GammaMeasure.law F) :=
  (GreenTruncatedMoments.reward_integrable hF eta i).sup
    (GreenTruncatedMoments.reward_integrable hF eta j)

theorem envelope_eq_indicator {eta i j : ℝ} (hij : i < j) (hm : 0 < (i + j) / 2) :
    envelope eta i j = fun x => GeneratorIdentity.reward eta i x +
      (Iic (PairArea.peak eta i j)).indicator
        (fun y => GeneratorIdentity.reward eta j y - GeneratorIdentity.reward eta i y) x := by
  funext x
  have hd : GeneratorIdentity.reward eta j x - GeneratorIdentity.reward eta i x =
      (j - i) * (eta - (i + j) / 2 * x) := by
    unfold GeneratorIdentity.reward
    ring
  by_cases hx : x ≤ PairArea.peak eta i j
  · have hle : (i + j) / 2 * x ≤ eta := by
      have ht := (le_div_iff₀ hm).mp hx
      nlinarith
    have hr := mul_nonneg (sub_nonneg.mpr hij.le) (sub_nonneg.mpr hle)
    rw [← hd] at hr
    rw [envelope, max_eq_right (sub_nonneg.mp hr), indicator_of_mem (show x ∈ Iic _ from hx)]
    ring
  · have hgt : eta < (i + j) / 2 * x := by
      have ht := (div_lt_iff₀ hm).mp (lt_of_not_ge hx)
      nlinarith
    have hr := mul_neg_of_pos_of_neg (sub_pos.mpr hij) (sub_neg.mpr hgt)
    rw [← hd] at hr
    rw [envelope, max_eq_left (sub_nonpos.mp hr.le),
      indicator_of_notMem (show x ∉ Iic _ from hx), add_zero]

theorem integral_envelope_eq_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2) :
    (∫ x, envelope eta i j x ∂GammaMeasure.law F) =
      PairArea.curve F eta i j (PairArea.peak eta i j) := by
  have hi := GreenTruncatedMoments.reward_integrable hF eta i
  have hj := GreenTruncatedMoments.reward_integrable hF eta j
  have hp := PairArea.peak_pos heta hm
  rw [envelope_eq_indicator hij hm]
  change (∫ x, GeneratorIdentity.reward eta i x +
    (Iic (PairArea.peak eta i j)).indicator
      (fun y => GeneratorIdentity.reward eta j y - GeneratorIdentity.reward eta i y) x
      ∂GammaMeasure.law F) = _
  have hind : Integrable ((Iic (PairArea.peak eta i j)).indicator
      (fun y => GeneratorIdentity.reward eta j y - GeneratorIdentity.reward eta i y))
      (GammaMeasure.law F) := (hj.sub hi).indicator measurableSet_Iic
  rw [integral_add hi hind,
    integral_indicator measurableSet_Iic, integral_sub hj.integrableOn hi.integrableOn,
    StationaryAnchor.integral_reward_law hF,
    GreenTruncatedMoments.integral_Iic_reward hF hp.le,
    GreenTruncatedMoments.integral_Iic_reward hF hp.le]
  unfold PairArea.curve PairCost.pairCurve PairCost.meanReward GreenPoisson.cumulative
    GreenPoisson.flux
  ring

private theorem reward_eq (eta i j : ℝ) :
    OccupationPremium.reward (PairBandValue.levels i j) (fun _ => 0) id eta =
      fun l => GeneratorIdentity.reward eta (PairBandValue.levels i j l) := by
  funext l x
  unfold OccupationPremium.reward GeneratorIdentity.reward
  dsimp only [id_eq]
  ring

/-- The common marginal alone gives this upper bound. -/
theorem gain_le_envelope {F cost : ℝ} (hF : 1 < F) (hc : 0 ≤ cost)
    (eta i j : ℝ) (p : BalancedPremium.Policy F 1) :
    BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) cost p eta ≤
      ∫ x, envelope eta i j x ∂GammaMeasure.law F := by
  have hm := p.property.marginal hF
  have he := envelope_integrable hF eta i j
  have hem : ∀ l, Integrable (envelope eta i j) (p.val.1 l) :=
    fun l => he.mono_measure (GammaOccupation.occupation_le_law p.val.1 hm l)
  have hR : ∀ l, Integrable (GeneratorIdentity.reward eta (PairBandValue.levels i j l))
      (p.val.1 l) := fun l => (GreenTruncatedMoments.reward_integrable hF eta _).mono_measure
        (GammaOccupation.occupation_le_law p.val.1 hm l)
  have hsum : (∑ l, ∫ x, GeneratorIdentity.reward eta (PairBandValue.levels i j l) x ∂p.val.1 l) ≤
      ∫ x, envelope eta i j x ∂GammaMeasure.law F := by
    rw [← hm, integral_finsetSum_measure (fun l _ => hem l)]
    apply Finset.sum_le_sum
    intro l _
    apply integral_mono_ae (hR l) (hem l)
    refine Eventually.of_forall fun x => ?_
    fin_cases l
    · exact le_max_left _ _
    · exact le_max_right _ _
  unfold BalancedPremium.gain OccupationGap.objective
  rw [reward_eq]
  exact (sub_le_self _ (mul_nonneg hc (Finset.sum_nonneg fun _ _ => measureReal_nonneg))).trans hsum

theorem value_le_envelope {F cost : ℝ} (hF : 1 < F) (hc : 0 ≤ cost) (eta i j : ℝ) :
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta ≤
      ∫ x, envelope eta i j x ∂GammaMeasure.law F := by
  apply csSup_le
  · exact ⟨_, Set.mem_range_self (BalancedPremium.anchor 1 hF)⟩
  · rintro _ ⟨p, rfl⟩
    exact gain_le_envelope hF hc eta i j p

theorem value_le_zeroCost {F cost : ℝ} (hF : 1 < F) (hc : 0 ≤ cost) (eta i j : ℝ) :
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta ≤
      BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) 0 eta := by
  apply csSup_le
  · exact ⟨_, Set.mem_range_self (BalancedPremium.anchor 1 hF)⟩
  · rintro _ ⟨p, rfl⟩
    apply le_trans _ (BalancedPremium.gain_le_value hF _ _ le_rfl p eta)
    unfold BalancedPremium.gain OccupationGap.objective
    rw [zero_mul, sub_zero]
    exact sub_le_self _ (mul_nonneg hc (Finset.sum_nonneg fun _ _ => measureReal_nonneg))

theorem value_zeroCost_eq_peak {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) 0 eta =
      PairArea.curve F eta i j (PairArea.peak eta i j) := by
  apply le_antisymm
  · exact (value_le_envelope hF le_rfl eta i j).trans_eq
      (integral_envelope_eq_peak hF heta hij (heta.trans hm))
  · apply le_of_tendsto (SmallCostPair.value_tendsto_peak hF heta hij hm)
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact value_le_zeroCost hF hc.le eta i j

theorem value_zeroCost_eq_envelope {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) 0 eta =
      ∫ x, envelope eta i j x ∂GammaMeasure.law F := by
  rw [value_zeroCost_eq_peak hF heta hij hm, integral_envelope_eq_peak hF heta hij (heta.trans hm)]

end Switching.PairFrictionlessValue
end
