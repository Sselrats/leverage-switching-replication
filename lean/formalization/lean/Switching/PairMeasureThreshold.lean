import Switching.MeasureThreshold

/-!
# The exact two-label inactivity threshold of the measure problem

An anchored increasing path in a two-label menu is either the zero path
or the single edge. Thus its finite path threshold is the actual pair-cost
integral. The original compact-balanced measure supremum equals the better
holding reward exactly at and above this cost. Below it, an actual feasible
occupation and switching vector strictly improves on both holding rewards.

The hypotheses retain positive premium, the low-premium midpoint condition,
increasing labels, `F > 1`, and nonnegative switching cost. No active-band
optimizer, stochastic realization, or stochastic value identity is asserted.
-/

noncomputable section
namespace Switching.PairMeasureThreshold
open MeasureTheory Set PathCertificate

/-- With endpoints in `{0,1}`, there are exactly two anchored paths. -/
theorem costPath_one_cases {c : ℕ → ℕ → ℝ} {b k : ℕ} {s : ℝ}
    (hb : b ≤ 1) (hp : CostPath c b k s) :
    (b = 0 ∧ k = 0 ∧ s = 0) ∨ (b = 1 ∧ k = 1 ∧ s = c 0 1) := by
  cases hp with
  | zero => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @step a b k s hab hp =>
    have ha : a = 0 := by omega
    have hb' : b = 1 := by omega
    subst a b
    cases hp with
    | zero => simp
    | step h _ => omega

/-- The zero path matters for arbitrary signed edge weights. -/
theorem threshold_one_eq_max (c : ℕ → ℕ → ℝ) :
    FiniteMenuThreshold.threshold c 1 = max 0 (c 0 1) := by
  apply le_antisymm
  · obtain ⟨b, k, s, hb, hp, heq⟩ := FiniteMenuThreshold.threshold_attained c 1
    rcases costPath_one_cases hb hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hz : FiniteMenuThreshold.threshold c 1 = 0 := by simpa using heq.symm
      rw [hz]
      exact le_max_left _ _
    · have hs : c 0 1 = FiniteMenuThreshold.threshold c 1 := by
        norm_num at heq
        linarith
      rw [← hs]
      exact le_max_right _ _
  · apply max_le (FiniteMenuThreshold.threshold_nonneg c 1)
    have hs := FiniteMenuThreshold.score_le_threshold (by omega : 1 ≤ 1)
      (CostPath.step (by omega : 0 < 1) (CostPath.zero (c := c)))
    norm_num at hs
    linarith

theorem threshold_one_eq {c : ℕ → ℕ → ℝ} (hc : 0 ≤ c 0 1) :
    FiniteMenuThreshold.threshold c 1 = c 0 1 := by
  rw [threshold_one_eq_max, max_eq_right hc]

theorem gammaCost_pos {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2) :
    0 < PairCost.gammaCost F eta i j :=
  PairCost.cost_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
    hF heta hij hm

/-- Only the first two entries of the level sequence are relevant. -/
theorem gammaThreshold_one_eq {F eta : ℝ} {level : ℕ → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hpair : level 0 < level 1)
    (hm : eta < (level 0 + level 1) / 2) :
    FiniteMenuThreshold.gammaThreshold F eta level 1 =
      PairCost.gammaCost F eta (level 0) (level 1) :=
  threshold_one_eq (gammaCost_pos hF heta hpair hm).le

/-- A natural-index extension of the two physical labels. -/
def pairLevel (i j : ℝ) (n : ℕ) : ℝ := if n = 0 then i else j

@[simp] theorem pairLevel_zero (i j : ℝ) : pairLevel i j 0 = i := rfl

@[simp] theorem pairLevel_one (i j : ℝ) : pairLevel i j 1 = j := rfl

theorem pairLevel_order {i j : ℝ} (hij : i < j) :
    ∀ a b, a < b → b ≤ 1 → pairLevel i j a < pairLevel i j b := by
  intro a b hab hb
  have ha : a = 0 := by omega
  have hb' : b = 1 := by omega
  subst a b
  exact hij

/-- The value is the real supremum over the original two-label balanced class. -/
def value (F eta cost i j : ℝ) : ℝ :=
  BalancedPremium.value F 1 (fun l => pairLevel i j l) (fun _ => 0) cost eta

/-- The comparison uses both holding rewards, without assuming which is best
in its definition. The low-premium hypotheses identify the first one. -/
def bestHolding (eta i j : ℝ) : ℝ :=
  max (PairCost.meanReward eta i) (PairCost.meanReward eta j)

theorem bestHolding_eq {eta i j : ℝ} (hij : i < j) (hm : eta < (i + j) / 2) :
    bestHolding eta i j = PairCost.meanReward eta i :=
  PairCost.max_meanReward_eq_left hij hm

theorem pair_threshold_eq {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    FiniteMenuThreshold.gammaThreshold F eta (pairLevel i j) 1 =
      PairCost.gammaCost F eta i j :=
  gammaThreshold_one_eq hF heta hij hm

/-- Inactivity, including equality at the threshold, for the measure value. -/
theorem value_eq_bestHolding_iff {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j)
    (hm : eta < (i + j) / 2) (hcost : 0 ≤ cost) :
    value F eta cost i j = bestHolding eta i j ↔
      PairCost.gammaCost F eta i j ≤ cost := by
  rw [bestHolding_eq hij hm]
  simpa only [value, pairLevel_zero, pairLevel_one, pair_threshold_eq hF heta hij hm]
    using MeasureThreshold.value_eq_anchor_iff_threshold_le
      hF heta (pairLevel_order hij) hm hcost

/-- The same threshold controls every actual feasible objective. -/
theorem pairCost_le_iff_all_objectives_le {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j)
    (hm : eta < (i + j) / 2) (hcost : 0 ≤ cost) :
    PairCost.gammaCost F eta i j ≤ cost ↔
      ∀ (m : Fin 2 → Measure ℝ) (n : OccupationGap.Edge (Fin 2) → Measure ℝ),
        BalancedOccupation.Feasible F m n → OccupationGap.objective m n
          (fun l : Fin 2 => GeneratorIdentity.reward eta (pairLevel i j l)) cost ≤
            bestHolding eta i j := by
  rw [bestHolding_eq hij hm]
  simpa only [pairLevel_zero, pairLevel_one, pair_threshold_eq hF heta hij hm]
    using MeasureThreshold.threshold_le_iff_all_objectives_le_anchor
      hF heta (pairLevel_order hij) hm hcost

/-- Below the threshold, finite measures satisfying the original compact C2
balance actually witness strict improvement over both constant holdings. -/
theorem below_pairCost_has_improving_vector {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j)
    (hm : eta < (i + j) / 2) (hcost : 0 ≤ cost)
    (hbelow : cost < PairCost.gammaCost F eta i j) :
    ∃ (m : Fin 2 → Measure ℝ) (n : OccupationGap.Edge (Fin 2) → Measure ℝ),
      BalancedOccupation.Feasible F m n ∧ bestHolding eta i j <
        OccupationGap.objective m n
          (fun l : Fin 2 => GeneratorIdentity.reward eta (pairLevel i j l)) cost := by
  rw [bestHolding_eq hij hm]
  have ht : cost < FiniteMenuThreshold.gammaThreshold F eta (pairLevel i j) 1 := by
    rwa [pair_threshold_eq hF heta hij hm]
  exact MeasureThreshold.below_threshold_has_improving_vector
    hF heta (pairLevel_order hij) hm hcost ht

theorem bestHolding_lt_value_of_below {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j)
    (hm : eta < (i + j) / 2) (hcost : 0 ≤ cost)
    (hbelow : cost < PairCost.gammaCost F eta i j) :
    bestHolding eta i j < value F eta cost i j := by
  rw [bestHolding_eq hij hm]
  have ht : cost < FiniteMenuThreshold.gammaThreshold F eta (pairLevel i j) 1 := by
    rwa [pair_threshold_eq hF heta hij hm]
  exact MeasureThreshold.anchor_lt_value_of_below
    hF heta (pairLevel_order hij) hm hcost ht

/-- The threshold uses the concrete Gamma cumulative-to-flux ratio sigma. -/
theorem gammaCost_eq_sigma {F eta i j : ℝ}
    (hF : 1 < F) (hij : i < j) (hm : eta < (i + j) / 2) :
    PairCost.gammaCost F eta i j = (j - i) / 2 * CIRRatio.sigma F eta ((i + j) / 2) := by
  rw [CIRRatio.sigma_eq_theta hF eta]
  have h := PairCost.twice_gammaCost_eq_sigma hF hij hm
  linarith

theorem pair_threshold_eq_sigma {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    FiniteMenuThreshold.gammaThreshold F eta (pairLevel i j) 1 =
      (j - i) / 2 * CIRRatio.sigma F eta ((i + j) / 2) := by
  rw [pair_threshold_eq hF heta hij hm, gammaCost_eq_sigma hF hij hm]

theorem value_eq_bestHolding_iff_sigma_le {F eta cost i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j)
    (hm : eta < (i + j) / 2) (hcost : 0 ≤ cost) :
    value F eta cost i j = bestHolding eta i j ↔
      (j - i) / 2 * CIRRatio.sigma F eta ((i + j) / 2) ≤ cost := by
  rw [value_eq_bestHolding_iff hF heta hij hm hcost, gammaCost_eq_sigma hF hij hm]

end Switching.PairMeasureThreshold
end
