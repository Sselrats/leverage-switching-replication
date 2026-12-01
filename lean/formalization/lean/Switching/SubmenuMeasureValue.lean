import Switching.BalancedMenuValue

/-!
# Reindexing actual submenu values and evaluating singleton menus

An arbitrary finite label inclusion whose range is the retained submenu
identifies the full-space supported feasible class with the original reduced
balanced class. Their actual objective sets, and hence their suprema, agree.
This identity uses no premium, cost, ordering, or shape-parameter restrictions.

For a single label, compact balance forces its occupation measure to be the
Gamma law and there are no off-diagonal switching edges. Thus every feasible
objective equals the fee-adjusted holding mean. The singleton value is this
mean for every real premium and switching cost, assuming only `1 < F`.
No stochastic realization or policy-value identification is asserted.
-/

noncomputable section
namespace Switching.SubmenuMeasureValue
open MeasureTheory Set
open OccupationRestriction
open scoped BigOperators

variable {Label : Type*} [Fintype Label] [DecidableEq Label]

section Inclusion
variable {Small : Type*} [Fintype Small] [DecidableEq Small]

omit [Fintype Small] [DecidableEq Small] [Fintype Label] [DecidableEq Label] in
theorem supported_iff_of_range (ι : Small ↪ Label) (S : Finset Label)
    (hrange : Set.range ι = (S : Set Label))
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ) :
    Supported ι m n ↔ Supported (submenuInclusion S) m n := by
  rw [submenu_supported_iff]
  simp only [Supported, hrange, Finset.mem_coe]

/-- Both directions are actual feasible-vector restriction/extension, with
exact preservation of the integral reward and total switching mass. -/
theorem objectiveSet_eq_reindexed (F : ℝ) (ι : Small ↪ Label) (S : Finset Label)
    (hrange : Set.range ι = (S : Set Label)) (R : Label → ℝ → ℝ) (cost : ℝ) :
    BalancedMenuValue.objectiveSet F R cost S =
      OptimalOccupationFaces.values F (fun i => R (ι i)) cost := by
  ext g
  constructor
  · rintro ⟨m, n, hf, hs, hJ⟩
    have hs' := (supported_iff_of_range ι S hrange m n).2 hs
    exact ⟨restrictOccupation ι m, restrictSwitching ι n,
      feasible_restrict ι hf hs', (objective_restrict ι hs' R cost).trans hJ⟩
  · rintro ⟨m, n, hf, hJ⟩
    exact ⟨extendOccupation ι m, extendSwitching ι n, feasible_extend ι hf,
      (supported_iff_of_range ι S hrange _ _).1 (supported_extend ι m n),
      (objective_extend ι m n R cost).trans hJ⟩

end Inclusion

/-- Reindexing into `Fin (d+1)` identifies the actual submenu value with the
existing balanced-premium value, without an attainment or finiteness premise. -/
theorem value_eq_reindexed (F : ℝ) (d : ℕ) (ι : Fin (d + 1) ↪ Label) (S : Finset Label)
    (hrange : Set.range ι = (S : Set Label)) (leverage fee : Label → ℝ) (cost premium : ℝ) :
    BalancedMenuValue.value F leverage fee cost premium S =
      BalancedPremium.value F d (fun i => leverage (ι i)) (fun i => fee (ι i)) cost premium := by
  unfold BalancedMenuValue.value BalancedPremium.value
  rw [objectiveSet_eq_reindexed F ι S hrange,
    BalancedPremium.gain_range_eq_objectives]
  rfl

/-- The standard finite bounds transfer through any such enumeration. -/
theorem reindexed_value_bounds {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (d : ℕ) (ι : Fin (d + 1) ↪ Label) (S : Finset Label)
    (hrange : Set.range ι = (S : Set Label)) (leverage fee : Label → ℝ) (premium : ℝ) :
    leverage (ι 0) * premium - fee (ι 0) - leverage (ι 0) ^ 2 / 2 ≤
        BalancedMenuValue.value F leverage fee cost premium S ∧
      BalancedMenuValue.value F leverage fee cost premium S ≤
        ∑ i : Fin (d + 1), |leverage (ι i) * premium - fee (ι i)| := by
  rw [value_eq_reindexed F d ι S hrange leverage fee cost premium]
  exact BalancedPremium.value_bounds (N := d) hF (fun i => leverage (ι i))
    (fun i => fee (ι i)) hcost premium

/-- The single occupation component is the derived Gamma marginal. -/
theorem singleton_occupation_eq_law {F : ℝ} (hF : 1 < F)
    {m : Fin 1 → Measure ℝ} {n : OccupationGap.Edge (Fin 1) → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) : m 0 = GammaMeasure.law F := by
  simpa only [Fin.sum_univ_one] using hf.marginal hF

/-- A single-label feasible objective is the holding mean for every real
premium and cost. The zero switching term follows from the empty edge type. -/
theorem singleton_objective {F : ℝ} (hF : 1 < F)
    {m : Fin 1 → Measure ℝ} {n : OccupationGap.Edge (Fin 1) → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) (leverage fee : Fin 1 → ℝ) (cost premium : ℝ) :
    OccupationGap.objective m n (OccupationPremium.reward leverage fee id premium) cost =
      leverage 0 * premium - fee 0 - leverage 0 ^ 2 / 2 := by
  have : IsEmpty (OccupationGap.Edge (Fin 1)) :=
    ⟨fun e => e.property (Subsingleton.elim _ _)⟩
  unfold OccupationGap.objective
  simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero]
  rw [singleton_occupation_eq_law hF hf]
  exact GammaOccupation.integral_reward_law hF leverage fee premium 0

/-- There is exactly one attainable numerical objective, witnessed by the
actual Gamma holding vector; no supremum boundedness is assumed. -/
theorem singleton_gain_range {F : ℝ} (hF : 1 < F) (leverage fee : Fin 1 → ℝ)
    (cost premium : ℝ) :
    Set.range (fun p : BalancedPremium.Policy F 0 => BalancedPremium.gain leverage fee cost p premium) =
      {leverage 0 * premium - fee 0 - leverage 0 ^ 2 / 2} := by
  ext g
  constructor
  · rintro ⟨p, rfl⟩
    exact singleton_objective hF p.property leverage fee cost premium
  · intro hg
    rw [Set.mem_singleton_iff] at hg
    exact ⟨BalancedPremium.anchor 0 hF, (BalancedPremium.anchor_gain hF leverage fee cost premium).trans hg.symm⟩

theorem singleton_value {F : ℝ} (hF : 1 < F) (leverage fee : Fin 1 → ℝ)
    (cost premium : ℝ) :
    BalancedPremium.value F 0 leverage fee cost premium =
      leverage 0 * premium - fee 0 - leverage 0 ^ 2 / 2 := by
  unfold BalancedPremium.value
  rw [singleton_gain_range hF leverage fee cost premium, csSup_singleton]

omit [Fintype Label] [DecidableEq Label] in
theorem range_holdingInclusion (k : Label) :
    Set.range (BalancedMenuValue.holdingInclusion k) = ({k} : Set Label) := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    exact Set.mem_singleton k
  · intro hi
    exact ⟨0, (Set.mem_singleton_iff.mp hi).symm⟩

/-- A singleton submenu has its actual holding value, regardless of cost sign. -/
theorem value_singleton {F : ℝ} (hF : 1 < F) (leverage fee : Label → ℝ)
    (cost premium : ℝ) (k : Label) :
    BalancedMenuValue.value F leverage fee cost premium {k} =
      leverage k * premium - fee k - leverage k ^ 2 / 2 := by
  rw [value_eq_reindexed F 0 (BalancedMenuValue.holdingInclusion k) {k}
    (by simpa only [Finset.coe_singleton] using range_holdingInclusion k)]
  exact singleton_value hF _ _ cost premium

/-- The manuscript's zero-fee stationary mean, with no premium restriction. -/
theorem value_singleton_zero_fee {F : ℝ} (hF : 1 < F) (leverage : Label → ℝ)
    (cost premium : ℝ) (k : Label) :
    BalancedMenuValue.value F leverage (fun _ => 0) cost premium {k} =
      PairCost.meanReward premium (leverage k) := by
  rw [value_singleton hF]
  simp only [sub_zero, PairCost.meanReward, mul_comm (leverage k) premium]

theorem singleton_value_zero_fee {F : ℝ} (hF : 1 < F) (leverage : Fin 1 → ℝ)
    (cost premium : ℝ) :
    BalancedPremium.value F 0 leverage (fun _ => 0) cost premium =
      PairCost.meanReward premium (leverage 0) := by
  rw [singleton_value hF]
  simp only [sub_zero, PairCost.meanReward, mul_comm (leverage 0) premium]

end Switching.SubmenuMeasureValue
end
