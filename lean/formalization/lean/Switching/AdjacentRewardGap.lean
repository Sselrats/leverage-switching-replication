import Switching.GeneralSmallCostPair

/-!
# Strict reward deficits around an adjacent crossing

At a pair crossing, every level outside the closed interval between its
endpoints has strictly smaller reward. A finite family therefore has one
strictly positive uniform deficit on a compact neighborhood of that crossing.
This supplies the margin for the later all-jump bias smoothing argument.
-/

noncomputable section
namespace Switching.AdjacentRewardGap
open Set Filter
open scoped Topology

theorem reward_gap_at_crossing {eta i j : ℝ} (hm : 0 < (i + j) / 2) (k : ℝ) :
    GeneratorIdentity.reward eta i (PairArea.peak eta i j) -
      GeneratorIdentity.reward eta k (PairArea.peak eta i j) =
        (k - i) * (k - j) * eta / (i + j) := by
  have hden : i + j ≠ 0 := by linarith
  unfold GeneratorIdentity.reward PairArea.peak
  field_simp
  ring

theorem pair_rewards_eq_at_crossing {eta i j : ℝ} (hm : 0 < (i + j) / 2) :
    GeneratorIdentity.reward eta i (PairArea.peak eta i j) =
      GeneratorIdentity.reward eta j (PairArea.peak eta i j) := by
  have h := reward_gap_at_crossing (eta := eta) hm j
  simp only [sub_self, mul_zero, zero_mul, zero_div] at h
  exact sub_eq_zero.mp h

theorem reward_gap_pos_at_crossing {eta i j k : ℝ}
    (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2) (hk : k < i ∨ j < k) :
    0 < min (GeneratorIdentity.reward eta i (PairArea.peak eta i j))
      (GeneratorIdentity.reward eta j (PairArea.peak eta i j)) -
      GeneratorIdentity.reward eta k (PairArea.peak eta i j) := by
  rw [← pair_rewards_eq_at_crossing hm, min_self, reward_gap_at_crossing hm]
  have hprod : 0 < (k - i) * (k - j) := by
    rcases hk with hk | hk
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hk) (sub_neg.mpr (hk.trans hij))
    · exact mul_pos (sub_pos.mpr (hij.trans hk)) (sub_pos.mpr hk)
  exact div_pos (mul_pos hprod heta) (by linarith)

private theorem finite_positive_margin {Label : Type*} [DecidableEq Label]
    (S : Finset Label) (f : Label → ℝ) (hf : ∀ k ∈ S, 0 < f k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ S, δ < f k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert k S hk ih =>
    have hkpos := hf k (Finset.mem_insert_self k S)
    obtain ⟨δ, hδ, hs⟩ := ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))
    refine ⟨min δ (f k / 2), lt_min hδ (half_pos hkpos), ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (min_le_right _ _).trans_lt (half_lt_self hkpos)
    · exact (min_le_left _ _).trans_lt (hs a ha)

private theorem reward_continuous (eta l : ℝ) : Continuous (GeneratorIdentity.reward eta l) :=
  continuous_const.sub ((continuous_const.mul continuous_id).div_const 2)

/-- A concrete positive interval and margin are derived for all inactive
levels at once; neither is an external certificate assumption. -/
theorem exists_interval_gap {Label : Type*} [DecidableEq Label]
    {eta i j : ℝ} (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2)
    (S : Finset Label) (level : Label → ℝ)
    (hout : ∀ k ∈ S, level k < i ∨ j < level k) :
    ∃ a b δ : ℝ, 0 < a ∧ a < PairArea.peak eta i j ∧ PairArea.peak eta i j < b ∧
      0 < δ ∧ ∀ x ∈ Icc a b, ∀ k ∈ S,
        δ ≤ min (GeneratorIdentity.reward eta i x) (GeneratorIdentity.reward eta j x) -
          GeneratorIdentity.reward eta (level k) x := by
  let gap := fun k x => min (GeneratorIdentity.reward eta i x) (GeneratorIdentity.reward eta j x) -
    GeneratorIdentity.reward eta (level k) x
  have hp := PairArea.peak_pos heta hm
  obtain ⟨δ, hδ, hgap⟩ := finite_positive_margin S (fun k => gap k (PairArea.peak eta i j))
    (fun k hk => reward_gap_pos_at_crossing heta hij hm (hout k hk))
  have he : ∀ᶠ x in 𝓝 (PairArea.peak eta i j), 0 < x ∧ ∀ k ∈ S, δ < gap k x := by
    apply Filter.Eventually.and (eventually_gt_nhds hp)
    apply (S.eventually_all).2
    intro k hk
    exact (((reward_continuous eta i).min (reward_continuous eta j)).sub
      (reward_continuous eta (level k))).continuousAt.tendsto.eventually
        (eventually_gt_nhds (hgap k hk))
  obtain ⟨a, b, hab, hsub⟩ := he.exists_Ioo_subset
  let a' := (a + PairArea.peak eta i j) / 2
  let b' := (PairArea.peak eta i j + b) / 2
  have ha' : a < a' := by dsimp [a']; linarith [hab.1]
  have ha'p : a' < PairArea.peak eta i j := by dsimp [a']; linarith [hab.1]
  have hpb' : PairArea.peak eta i j < b' := by dsimp [b']; linarith [hab.2]
  have hb' : b' < b := by dsimp [b']; linarith [hab.2]
  have hab' : a' < b := ha'p.trans hab.2
  refine ⟨a', b', δ, (hsub ⟨ha', hab'⟩).1, ha'p, hpb', hδ, ?_⟩
  intro x hx k hk
  exact ((hsub ⟨ha'.trans_le hx.1, hx.2.trans_lt hb'⟩).2 k hk).le

end Switching.AdjacentRewardGap
end
