import Switching.PathCycleReward
import Switching.PathCycle
import Switching.OccupationRestriction
import Switching.BalancedPremium

/-!
# The exact path threshold for the original measure problem

An actual increasing path is embedded into the full menu by zero extension.
Its constructed positive-state occupation and switching measures satisfy
the original normalized C2 balance and have objective equal to anchor reward
plus the explicit cycle ratio. Thus a cost below the finite path threshold
admits an improving feasible vector. Combined with the actual upper
certificate, this proves both directions of anchor optimality for the
measure problem. It does not identify this value with stochastic CIR gain.
-/

noncomputable section
namespace Switching.MeasureThreshold
open MeasureTheory Set

/-- The actual strictly increasing vertex sequence is an injective label map. -/
def pathInclusion {k N : ℕ} (v : ℕ → ℕ)
    (hstep : ∀ h, h < k → v h < v (h + 1))
    (hbound : ∀ h, h ≤ k → v h ≤ N) : Fin (k + 1) ↪ Fin (N + 1) where
  toFun i := ⟨v i, Nat.lt_succ_of_le (hbound i (Nat.le_of_lt_succ i.isLt))⟩
  inj' := by
    have hs : StrictMono (fun i : Fin (k + 1) =>
        (⟨v i, Nat.lt_succ_of_le (hbound i (Nat.le_of_lt_succ i.isLt))⟩ : Fin (N + 1))) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact hstep i i.isLt
    exact hs.injective

theorem pathInclusion_val {k N : ℕ} (v : ℕ → ℕ)
    (hstep : ∀ h, h < k → v h < v (h + 1))
    (hbound : ∀ h, h ≤ k → v h ≤ N) (i : Fin (k + 1)) :
    (pathInclusion v hstep hbound i).val = v i := rfl

/-- A positive explicit cycle ratio is realized by an actual feasible
full-menu measure vector with a strictly larger objective. -/
theorem improving_of_ordered_path {F eta cost : ℝ} {level : ℕ → ℝ} {N k : ℕ}
    (hF : 1 < F) (hk : 0 < k) (v : ℕ → ℕ) (crossing : Fin k → ℝ) (entry : ℝ)
    (hv0 : v 0 = 0) (hbound : ∀ h, h ≤ k → v h ≤ N)
    (hstep : ∀ h, h < k → v h < v (h + 1))
    (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (hgain : 0 < CycleNumerator.numerator F eta cost
      (fun i : Fin k => level (v i)) (fun i : Fin k => level (v (i.val + 1)))
      crossing entry / CycleNumerator.duration F entry (crossing ⟨0, hk⟩)) :
    ∃ (m : Fin (N + 1) → Measure ℝ) (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ),
      BalancedOccupation.Feasible F m n ∧ PairCost.meanReward eta (level 0) <
        OccupationGap.objective m n
          (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost := by
  let ι := pathInclusion v hstep hbound
  let m := PathCycleOccupation.occupation F entry crossing
  let n := PathCycleOccupation.switching hk F entry crossing
  have hf := PathCycleOccupation.feasible hk crossing hF he hentry hcross
  refine ⟨OccupationRestriction.extendOccupation ι m, OccupationRestriction.extendSwitching ι n,
    OccupationRestriction.feasible_extend ι hf, ?_⟩
  rw [OccupationRestriction.objective_extend]
  change PairCost.meanReward eta (level 0) <
    OccupationGap.objective m n
      (fun i : Fin (k + 1) => GeneratorIdentity.reward eta (level (v i))) cost
  have hJ := PathCycleReward.objective_eq hk crossing hF he hentry hcross eta cost
    (fun i : Fin (k + 1) => level (v i))
  simp only [PathCycleOccupation.duration_eq hk, Fin.val_zero, hv0,
    Fin.val_castSucc, Fin.val_succ] at hJ
  change OccupationGap.objective m n
    (fun i : Fin (k + 1) => GeneratorIdentity.reward eta (level (v i))) cost = _ at hJ
  rw [hJ]
  exact lt_add_of_pos_right _ hgain

theorem below_threshold_has_improving_vector
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : 0 ≤ cost) (hbelow : cost < FiniteMenuThreshold.gammaThreshold F eta level N) :
    ∃ (m : Fin (N + 1) → Measure ℝ) (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ),
      BalancedOccupation.Feasible F m n ∧ PairCost.meanReward eta (level 0) <
        OccupationGap.objective m n
          (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost := by
  obtain ⟨k, hk, v, crossing, entry, hv0, hbound, hstep, _, hcross, he, hentry, _, hgain⟩ :=
    PathCycle.below_threshold_has_positive_ratio hF heta horder hpremium hcost hbelow
  exact improving_of_ordered_path hF hk v crossing entry hv0 hbound hstep he hentry hcross hgain

/-- The finite path maximum is the exact inactivity threshold of the
original normalized compact-balanced measure objective. -/
theorem threshold_le_iff_all_objectives_le_anchor
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2) (hcost : 0 ≤ cost) :
    FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost ↔
      ∀ (m : Fin (N + 1) → Measure ℝ) (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ),
        BalancedOccupation.Feasible F m n → OccupationGap.objective m n
          (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost ≤
            PairCost.meanReward eta (level 0) := by
  constructor
  · intro hthreshold m n hf
    exact BalancedOccupation.objective_le_anchor hF heta horder hpremium hthreshold m n hf
  · intro hupper
    by_contra h
    obtain ⟨m, n, hf, hgain⟩ := below_threshold_has_improving_vector
      hF heta horder hpremium hcost (lt_of_not_ge h)
    exact (not_lt_of_ge (hupper m n hf)) hgain

theorem anchor_isGreatest_iff_threshold_le
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2) (hcost : 0 ≤ cost) :
    IsGreatest {g : ℝ | ∃ (m : Fin (N + 1) → Measure ℝ)
      (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ), BalancedOccupation.Feasible F m n ∧
        OccupationGap.objective m n
          (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost = g}
      (PairCost.meanReward eta (level 0)) ↔
        FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost := by
  constructor
  · intro hg
    apply (threshold_le_iff_all_objectives_le_anchor hF heta horder hpremium hcost).2
    intro m n hf
    exact hg.2 ⟨m, n, hf, rfl⟩
  · exact BalancedOccupation.anchor_isGreatest hF heta horder hpremium

theorem zero_fee_reward {N : ℕ} (level : ℕ → ℝ) (eta : ℝ) :
    OccupationPremium.reward (fun i : Fin (N + 1) => level i) (fun _ => 0) id eta =
      (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) := by
  funext i x
  unfold OccupationPremium.reward GeneratorIdentity.reward
  dsimp only [id_eq]
  ring

theorem value_eq_anchor_of_threshold
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hthreshold : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost) :
    BalancedPremium.value F N (fun i => level i) (fun _ => 0) cost eta =
      PairCost.meanReward eta (level 0) := by
  unfold BalancedPremium.value
  rw [BalancedPremium.gain_range_eq_objectives, zero_fee_reward]
  exact (BalancedOccupation.anchor_isGreatest hF heta horder hpremium hthreshold).csSup_eq

theorem anchor_lt_value_of_below
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2) (hcost : 0 ≤ cost)
    (hbelow : cost < FiniteMenuThreshold.gammaThreshold F eta level N) :
    PairCost.meanReward eta (level 0) <
      BalancedPremium.value F N (fun i => level i) (fun _ => 0) cost eta := by
  obtain ⟨m, n, hf, hgain⟩ := below_threshold_has_improving_vector
    hF heta horder hpremium hcost hbelow
  let p : BalancedPremium.Policy F N := ⟨(m, n), hf⟩
  have hu := BalancedPremium.gain_le_value hF (fun i => level i) (fun _ => 0) hcost p eta
  change OccupationGap.objective m n
    (OccupationPremium.reward (fun i : Fin (N + 1) => level i) (fun _ => 0) id eta) cost ≤ _ at hu
  rw [zero_fee_reward] at hu
  exact hgain.trans_le hu

/-- The same threshold equivalence for the finite real supremum defined
over the actual balanced occupation class. -/
theorem value_eq_anchor_iff_threshold_le
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2) (hcost : 0 ≤ cost) :
    BalancedPremium.value F N (fun i => level i) (fun _ => 0) cost eta =
      PairCost.meanReward eta (level 0) ↔
        FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost := by
  constructor
  · intro heq
    by_contra h
    have hstrict := anchor_lt_value_of_below hF heta horder hpremium hcost (lt_of_not_ge h)
    rw [heq] at hstrict
    exact lt_irrefl _ hstrict
  · exact value_eq_anchor_of_threshold hF heta horder hpremium

end Switching.MeasureThreshold
end
