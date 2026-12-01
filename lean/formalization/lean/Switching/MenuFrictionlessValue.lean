import Switching.SmallCostAdjacentLower
import Switching.AdjacentBias

/-!
# The finite-menu frictionless envelope and zero-cost supremum

The adjacent positive reward increments telescope to the pointwise maximum
for an ordered menu of quadratic rewards on nonnegative states. Their
actual Gamma integral is the sum of adjacent curve peaks. The already
constructed small-cost feasible vectors approach this bound. Thus the full
original measure value converges to the frictionless envelope, independently
of the still separate exact positive-cost adjacent upper bound.
-/

noncomputable section
namespace Switching.MenuFrictionlessValue
open Set Filter MeasureTheory
open scoped Topology BigOperators
open SmallCostAdjacentLower

variable {N : ℕ}

def envelope (eta : ℝ) (level : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  GeneratorIdentity.reward eta (level 0) x + ∑ r : Fin N,
    (PairFrictionlessValue.envelope eta (level r.castSucc) (level r.succ) x -
      GeneratorIdentity.reward eta (level r.castSucc) x)

def peakSum (F eta : ℝ) (level : Fin (N + 1) → ℝ) : ℝ :=
  PairCost.meanReward eta (level 0) + ∑ r : Fin N,
    (PairArea.curve F eta (level r.castSucc) (level r.succ) (crossing eta level r) -
      PairCost.meanReward eta (level r.castSucc))

theorem envelope_eq_positiveIncrements (eta : ℝ) (level : Fin (N + 1) → ℝ) (x : ℝ) :
    envelope eta level x = GeneratorIdentity.reward eta (level 0) x + ∑ r : Fin N,
      max (GeneratorIdentity.reward eta (level r.succ) x -
        GeneratorIdentity.reward eta (level r.castSucc) x) 0 := by
  unfold envelope PairFrictionlessValue.envelope
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : GeneratorIdentity.reward eta (level r.castSucc) x ≤
      GeneratorIdentity.reward eta (level r.succ) x
  · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  · rw [max_eq_left (le_of_not_ge h), max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), sub_self]

theorem reward_le_envelope (eta : ℝ) (level : Fin (N + 1) → ℝ) (x : ℝ) (k : Fin (N + 1)) :
    GeneratorIdentity.reward eta (level k) x ≤ envelope eta level x := by
  rw [envelope_eq_positiveIncrements]
  have ht := AdjacentBias.sum_adjacent_differences (fun k => GeneratorIdentity.reward eta (level k) x) k
  have hs : (∑ r : Fin N, if r.val < k.val then
      GeneratorIdentity.reward eta (level r.succ) x - GeneratorIdentity.reward eta (level r.castSucc) x
      else 0) ≤ ∑ r : Fin N,
      max (GeneratorIdentity.reward eta (level r.succ) x -
        GeneratorIdentity.reward eta (level r.castSucc) x) 0 := by
    apply Finset.sum_le_sum
    intro r _
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [ht] at hs
  linarith

theorem reward_increment_sign_of_max {eta x : ℝ} {level : Fin (N + 1) → ℝ}
    (hx : 0 ≤ x) (hlevel : StrictMono level) (k : Fin (N + 1))
    (hbest : ∀ j, GeneratorIdentity.reward eta (level j) x ≤ GeneratorIdentity.reward eta (level k) x)
    (r : Fin N) :
    (r.val < k.val → 0 ≤ GeneratorIdentity.reward eta (level r.succ) x -
      GeneratorIdentity.reward eta (level r.castSucc) x) ∧
    (k.val ≤ r.val → GeneratorIdentity.reward eta (level r.succ) x -
      GeneratorIdentity.reward eta (level r.castSucc) x ≤ 0) := by
  have hab := adjacent_level_lt hlevel r
  constructor
  · intro hr
    have hak : level r.castSucc < level k := hlevel hr
    have hbk : level r.succ ≤ level k := hlevel.monotone (show r.succ ≤ k by
      change r.val + 1 ≤ k.val; omega)
    have hprod : 0 ≤ (level k - level r.castSucc) *
        (eta - (level r.castSucc + level k) / 2 * x) := by
      rw [← AdjacentBias.reward_difference]
      exact sub_nonneg.mpr (hbest r.castSucc)
    have hf := nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hak)
    rw [AdjacentBias.reward_difference]
    apply mul_nonneg (sub_nonneg.mpr hab.le)
    have hmul := mul_nonneg (sub_nonneg.mpr hbk) hx
    nlinarith
  · intro hr
    have hka : level k ≤ level r.castSucc := hlevel.monotone hr
    have hkb : level k < level r.succ := hlevel (show k < r.succ by
      change k.val < r.val + 1; omega)
    have hprod : (level r.succ - level k) *
        (eta - (level k + level r.succ) / 2 * x) ≤ 0 := by
      rw [← AdjacentBias.reward_difference]
      exact sub_nonpos.mpr (hbest r.succ)
    have hf := nonpos_of_mul_nonpos_right hprod (sub_pos.mpr hkb)
    rw [AdjacentBias.reward_difference]
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le)
    have hmul := mul_nonneg (sub_nonneg.mpr hka) hx
    nlinarith

/-- The finite sum definition is exactly the actual pointwise best reward. -/
theorem envelope_isGreatest {eta x : ℝ} {level : Fin (N + 1) → ℝ}
    (hx : 0 ≤ x) (hlevel : StrictMono level) :
    IsGreatest (Set.range fun k => GeneratorIdentity.reward eta (level k) x) (envelope eta level x) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin (N + 1) => GeneratorIdentity.reward eta (level k) x) Finset.univ_nonempty
  have hbest : ∀ j, GeneratorIdentity.reward eta (level j) x ≤ GeneratorIdentity.reward eta (level k) x :=
    fun j => hk j (Finset.mem_univ _)
  have heq : envelope eta level x = GeneratorIdentity.reward eta (level k) x := by
    rw [envelope_eq_positiveIncrements]
    have hs : (∑ r : Fin N, max (GeneratorIdentity.reward eta (level r.succ) x -
        GeneratorIdentity.reward eta (level r.castSucc) x) 0) =
        ∑ r : Fin N, if r.val < k.val then
          GeneratorIdentity.reward eta (level r.succ) x - GeneratorIdentity.reward eta (level r.castSucc) x
        else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      have hg := reward_increment_sign_of_max hx hlevel k hbest r
      by_cases hr : r.val < k.val
      · simp only [ite_eq_left hr, max_eq_left (hg.1 hr)]
      · simp only [ite_eq_right hr, max_eq_right (hg.2 (Nat.le_of_not_gt hr))]
    rw [hs, AdjacentBias.sum_adjacent_differences
      (fun j => GeneratorIdentity.reward eta (level j) x) k]
    ring
  exact ⟨⟨k, heq.symm⟩, by rintro _ ⟨j, rfl⟩; exact reward_le_envelope eta level x j⟩

theorem envelope_integrable {F : ℝ} (hF : 1 < F) (eta : ℝ) (level : Fin (N + 1) → ℝ) :
    Integrable (envelope eta level) (GammaMeasure.law F) :=
  (GreenTruncatedMoments.reward_integrable hF eta (level 0)).add
    (integrable_finsetSum _ (fun r _ =>
      (PairFrictionlessValue.envelope_integrable hF eta (level r.castSucc) (level r.succ)).sub
        (GreenTruncatedMoments.reward_integrable hF eta (level r.castSucc))))

theorem integral_envelope_eq_peakSum {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    (∫ x, envelope eta level x ∂GammaMeasure.law F) = peakSum F eta level := by
  have hi (r : Fin N) : Integrable (fun x =>
      PairFrictionlessValue.envelope eta (level r.castSucc) (level r.succ) x -
        GeneratorIdentity.reward eta (level r.castSucc) x) (GammaMeasure.law F) :=
    (PairFrictionlessValue.envelope_integrable hF eta
      (level r.castSucc) (level r.succ)).sub
        (GreenTruncatedMoments.reward_integrable hF eta (level r.castSucc))
  change (∫ x, GeneratorIdentity.reward eta (level 0) x + ∑ r : Fin N,
    (PairFrictionlessValue.envelope eta (level r.castSucc) (level r.succ) x -
      GeneratorIdentity.reward eta (level r.castSucc) x) ∂GammaMeasure.law F) = _
  rw [integral_add (GreenTruncatedMoments.reward_integrable hF eta (level 0))
    (integrable_finsetSum Finset.univ (fun r _ => hi r)),
    integral_finsetSum Finset.univ (fun r _ => hi r),
    StationaryAnchor.integral_reward_law hF]
  unfold peakSum
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_sub (PairFrictionlessValue.envelope_integrable hF eta _ _)
    (GreenTruncatedMoments.reward_integrable hF eta _),
    PairFrictionlessValue.integral_envelope_eq_peak hF heta (adjacent_level_lt hlevel r)
      (midpoint_pos hnonneg hlevel r), StationaryAnchor.integral_reward_law hF]
  rfl

theorem gain_le_envelope {F cost : ℝ} (hF : 1 < F) (hc : 0 ≤ cost)
    (eta : ℝ) (level : Fin (N + 1) → ℝ) (p : BalancedPremium.Policy F N) :
    BalancedPremium.gain level (fun _ => 0) cost p eta ≤ ∫ x, envelope eta level x ∂GammaMeasure.law F := by
  have hm := p.property.marginal hF
  have he := envelope_integrable hF eta level
  have hem : ∀ k, Integrable (envelope eta level) (p.val.1 k) :=
    fun k => he.mono_measure (GammaOccupation.occupation_le_law p.val.1 hm k)
  have hR : ∀ k, Integrable (GeneratorIdentity.reward eta (level k)) (p.val.1 k) :=
    fun k => (GreenTruncatedMoments.reward_integrable hF eta _).mono_measure
      (GammaOccupation.occupation_le_law p.val.1 hm k)
  have hsum : (∑ k, ∫ x, GeneratorIdentity.reward eta (level k) x ∂p.val.1 k) ≤
      ∫ x, envelope eta level x ∂GammaMeasure.law F := by
    rw [← hm, integral_finsetSum_measure (fun k _ => hem k)]
    exact Finset.sum_le_sum fun k _ => integral_mono_ae (hR k) (hem k)
      (Eventually.of_forall fun x => reward_le_envelope eta level x k)
  have hreward : OccupationPremium.reward level (fun _ => 0) id eta =
      fun k => GeneratorIdentity.reward eta (level k) := by
    funext k x
    unfold OccupationPremium.reward GeneratorIdentity.reward
    dsimp only [id_eq]
    ring
  unfold BalancedPremium.gain OccupationGap.objective
  rw [hreward]
  exact (sub_le_self _ (mul_nonneg hc (Finset.sum_nonneg fun _ _ => measureReal_nonneg))).trans hsum

theorem value_le_envelope {F cost : ℝ} (hF : 1 < F) (hc : 0 ≤ cost)
    (eta : ℝ) (level : Fin (N + 1) → ℝ) :
    BalancedPremium.value F N level (fun _ => 0) cost eta ≤ ∫ x, envelope eta level x ∂GammaMeasure.law F := by
  apply csSup_le
  · exact ⟨_, Set.mem_range_self (BalancedPremium.anchor N hF)⟩
  · rintro _ ⟨p, rfl⟩
    exact gain_le_envelope hF hc eta level p

theorem value_le_zeroCost {F cost : ℝ} (hF : 1 < F) (hc : 0 ≤ cost)
    (eta : ℝ) (level : Fin (N + 1) → ℝ) :
    BalancedPremium.value F N level (fun _ => 0) cost eta ≤
      BalancedPremium.value F N level (fun _ => 0) 0 eta := by
  apply csSup_le
  · exact ⟨_, Set.mem_range_self (BalancedPremium.anchor N hF)⟩
  · rintro _ ⟨p, rfl⟩
    apply le_trans _ (BalancedPremium.gain_le_value hF _ _ le_rfl p eta)
    unfold BalancedPremium.gain OccupationGap.objective
    rw [zero_mul, sub_zero]
    exact sub_le_self _ (mul_nonneg hc (Finset.sum_nonneg fun _ _ => measureReal_nonneg))

theorem incrementSum_tendsto_peakSum {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    Tendsto (incrementSum F eta level) (𝓝[>] 0) (𝓝 (peakSum F eta level)) := by
  exact tendsto_const_nhds.add (tendsto_finsetSum _ (fun r _ =>
    (GeneralSmallCostPair.value_tendsto_peak hF heta (hnonneg r.castSucc)
      (adjacent_level_lt hlevel r)).sub_const (PairCost.meanReward eta (level r.castSucc))))

theorem value_tendsto_envelope {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    Tendsto (fun cost => BalancedPremium.value F N level (fun _ => 0) cost eta) (𝓝[>] 0)
      (𝓝 (∫ x, envelope eta level x ∂GammaMeasure.law F)) := by
  rw [integral_envelope_eq_peakSum hF heta hnonneg hlevel]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (incrementSum_tendsto_peakSum hF heta hnonneg hlevel) tendsto_const_nhds
    (eventually_incrementSum_le_value hF heta hnonneg hlevel)
  filter_upwards [self_mem_nhdsWithin] with cost hc
  exact (value_le_envelope hF hc.le eta level).trans_eq
    (integral_envelope_eq_peakSum hF heta hnonneg hlevel)

/-- Exact zero-cost supremum; this does not assert a zero-cost optimizer. -/
theorem value_zeroCost_eq_envelope {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    BalancedPremium.value F N level (fun _ => 0) 0 eta =
      ∫ x, envelope eta level x ∂GammaMeasure.law F := by
  apply le_antisymm (value_le_envelope hF le_rfl eta level)
  apply le_of_tendsto (value_tendsto_envelope hF heta hnonneg hlevel)
  filter_upwards [self_mem_nhdsWithin] with cost hc
  exact value_le_zeroCost hF hc.le eta level

end Switching.MenuFrictionlessValue
end
