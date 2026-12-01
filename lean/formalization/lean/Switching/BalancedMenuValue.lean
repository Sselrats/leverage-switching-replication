import Switching.OccupationRestriction
import Switching.BalancedPremium
import Switching.MinimalMenus
import Switching.OptimalOccupationFaces

/-!
# Values of actual balanced occupation submenus

A submenu is represented in one fixed finite label space by zero occupation
outside the submenu and zero switching flow on every incident outside edge.
The corresponding feasible objective set equals the original balanced
measure problem on the reduced label type, by actual restriction and zero
extension. No optimizer attainment is needed.

For the affine CIR reward, a nonempty submenu has a feasible constant-holding
vector, and nonnegative switching cost gives a finite upper bound. Inclusion
therefore implies value monotonicity. This discharges `MinimalMenus`' abstract
`ValueMonotone` hypothesis for this actual measure problem. Empty submenus
are infeasible and excluded from the substantive value inequalities; the
real supremum convention for the empty set is not used as an economic value.
No stochastic realization, strong duality, or intersection closure is asserted.
-/

noncomputable section
namespace Switching.BalancedMenuValue
open MeasureTheory Set
open OccupationRestriction
open scoped BigOperators

variable {Label : Type*} [Fintype Label] [DecidableEq Label]

/-- Actual objectives of full-space balanced vectors supported on the submenu. -/
def objectiveSet (F : ℝ) (R : Label → ℝ → ℝ) (cost : ℝ) (S : Finset Label) : Set ℝ :=
  {g | ∃ (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ),
    BalancedOccupation.Feasible F m n ∧ Supported (submenuInclusion S) m n ∧
      OccupationGap.objective m n R cost = g}

/-- The actual affine-reward submenu value, with premium-independent feasibility. -/
def value (F : ℝ) (leverage fee : Label → ℝ) (cost premium : ℝ) (S : Finset Label) : ℝ :=
  sSup (objectiveSet F (OccupationPremium.reward leverage fee id premium) cost S)

omit [Fintype Label] [DecidableEq Label] in
theorem supported_mono {S T : Finset Label} (hST : S ⊆ T)
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hs : Supported (submenuInclusion S) m n) : Supported (submenuInclusion T) m n := by
  rw [submenu_supported_iff] at hs ⊢
  refine ⟨fun i hi => hs.1 i (fun h => hi (hST h)), ?_⟩
  intro e he
  apply hs.2 e
  exact he.elim (fun h => Or.inl (fun hS => h (hST hS)))
    (fun h => Or.inr (fun hS => h (hST hS)))

/-- A singleton label space embeds at any chosen retained label. -/
def holdingInclusion (k : Label) : Fin 1 ↪ Label where
  toFun _ := k
  inj' _ _ _ := Subsingleton.elim _ _

def holdingOccupation (F : ℝ) (k : Label) : Label → Measure ℝ :=
  extendOccupation (holdingInclusion k) (StationaryAnchor.occupation 0 F)

def holdingSwitching (k : Label) : OccupationGap.Edge Label → Measure ℝ :=
  extendSwitching (holdingInclusion k) (StationaryAnchor.switching 0)

omit [Fintype Label] in
theorem holdingOccupation_apply (F : ℝ) (k i : Label) :
    holdingOccupation F k i = if i = k then GammaMeasure.law F else 0 := by
  unfold holdingOccupation extendOccupation zeroExtend
  change (∑ j : Fin 1, if k = i then StationaryAnchor.occupation 0 F j else 0) = _
  simp only [Fin.sum_univ_one, StationaryAnchor.occupation, ite_true]
  by_cases h : i = k
  · subst i
    simp
  · simp [h, Ne.symm h]

omit [Fintype Label] in
theorem holdingSwitching_eq_zero (k : Label) : holdingSwitching k = fun _ => 0 := by
  funext e
  simp [holdingSwitching, extendSwitching, zeroExtend, StationaryAnchor.switching]

theorem holding_feasible {F : ℝ} (hF : 1 < F) (k : Label) :
    BalancedOccupation.Feasible F (holdingOccupation F k) (holdingSwitching k) :=
  feasible_extend (holdingInclusion k) (BalancedOccupation.anchor_feasible 0 hF)

omit [Fintype Label] in
theorem holding_supported (F : ℝ) {S : Finset Label} {k : Label} (hk : k ∈ S) :
    Supported (submenuInclusion S) (holdingOccupation F k) (holdingSwitching k) := by
  rw [submenu_supported_iff]
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [holdingOccupation_apply]
    have hne : i ≠ k := fun he => hi (he.symm ▸ hk)
    simp only [hne, ite_false]
  · intro e _
    rw [holdingSwitching_eq_zero]

theorem holding_objective {F : ℝ} (hF : 1 < F) (leverage fee : Label → ℝ)
    (cost premium : ℝ) (k : Label) :
    OccupationGap.objective (holdingOccupation F k) (holdingSwitching k)
      (OccupationPremium.reward leverage fee id premium) cost =
      leverage k * premium - fee k - leverage k ^ 2 / 2 := by
  rw [holdingOccupation, holdingSwitching, objective_extend]
  change BalancedPremium.gain (fun _ : Fin 1 => leverage k) (fun _ => fee k)
    cost (BalancedPremium.anchor 0 hF) premium = _
  exact BalancedPremium.anchor_gain hF _ _ cost premium

theorem objectiveSet_nonempty {F : ℝ} (hF : 1 < F) (R : Label → ℝ → ℝ)
    (cost : ℝ) {S : Finset Label} (hS : S.Nonempty) : (objectiveSet F R cost S).Nonempty := by
  obtain ⟨k, hk⟩ := hS
  exact ⟨_, holdingOccupation F k, holdingSwitching k, holding_feasible hF k,
    holding_supported F hk, rfl⟩

theorem objectiveSet_empty (F : ℝ) (R : Label → ℝ → ℝ) (cost : ℝ) :
    objectiveSet F R cost ∅ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro g ⟨m, n, hf, hs, _⟩
  exact Finset.not_nonempty_empty (submenu_nonempty_of_feasible hf hs)

theorem objectiveSet_nonempty_iff {F : ℝ} (hF : 1 < F) (R : Label → ℝ → ℝ)
    (cost : ℝ) (S : Finset Label) : (objectiveSet F R cost S).Nonempty ↔ S.Nonempty := by
  constructor
  · rintro ⟨g, m, n, hf, hs, _⟩
    exact submenu_nonempty_of_feasible hf hs
  · exact objectiveSet_nonempty hF R cost

theorem objectiveSet_mono (F : ℝ) (R : Label → ℝ → ℝ) (cost : ℝ)
    {S T : Finset Label} (hST : S ⊆ T) : objectiveSet F R cost S ⊆ objectiveSet F R cost T := by
  rintro g ⟨m, n, hf, hs, hJ⟩
  exact ⟨m, n, hf, supported_mono hST hs, hJ⟩

/-- Restricting or extending actual vectors preserves exactly the attainable
objective set, including feasibility and all switching measures. -/
theorem objectiveSet_eq_reduced (F : ℝ) (R : Label → ℝ → ℝ) (cost : ℝ) (S : Finset Label) :
    objectiveSet F R cost S =
      OptimalOccupationFaces.values F (fun i : {i : Label // i ∈ S} => R i.val) cost := by
  ext g
  constructor
  · rintro ⟨m, n, hf, hs, hJ⟩
    exact ⟨restrictOccupation (submenuInclusion S) m, restrictSwitching (submenuInclusion S) n,
      feasible_restrict (submenuInclusion S) hf hs, (objective_restrict _ hs R cost).trans hJ⟩
  · rintro ⟨m, n, hf, hJ⟩
    exact ⟨extendOccupation (submenuInclusion S) m, extendSwitching (submenuInclusion S) n,
      feasible_extend (submenuInclusion S) hf, supported_extend (submenuInclusion S) m n,
      (objective_extend (submenuInclusion S) m n R cost).trans hJ⟩

theorem value_eq_reduced (F : ℝ) (leverage fee : Label → ℝ) (cost premium : ℝ)
    (S : Finset Label) : value F leverage fee cost premium S =
      sSup (OptimalOccupationFaces.values F
        (OccupationPremium.reward (fun i : {i : Label // i ∈ S} => leverage i.val)
          (fun i => fee i.val) id premium) cost) := by
  unfold value
  rw [objectiveSet_eq_reduced]
  rfl

/-- The marginal and reward integrability are consequences of actual compact
balance, with no separate marginal or first-moment hypothesis. -/
theorem reward_integrable {F : ℝ} (hF : 1 < F) {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hf : BalancedOccupation.Feasible F m n)
    (leverage fee : Label → ℝ) (premium : ℝ) (i : Label) :
    Integrable (OccupationPremium.reward leverage fee id premium i) (m i) :=
  GammaOccupation.reward_integrable hF m (hf.marginal hF) leverage fee premium i

theorem objective_le_sum_abs_rewards {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (leverage fee : Label → ℝ) (premium : ℝ) {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hf : BalancedOccupation.Feasible F m n) :
    OccupationGap.objective m n (OccupationPremium.reward leverage fee id premium) cost ≤
      ∑ i, |leverage i * premium - fee i| :=
  GammaOccupation.gain_le_sum_abs_rewards hF m (hf.marginal hF) leverage fee hcost
    (Finset.sum_nonneg fun _ _ => measureReal_nonneg)

theorem objectiveSet_bddAbove {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (leverage fee : Label → ℝ) (premium : ℝ) (S : Finset Label) :
    BddAbove (objectiveSet F (OccupationPremium.reward leverage fee id premium) cost S) := by
  refine ⟨∑ i, |leverage i * premium - fee i|, ?_⟩
  rintro g ⟨m, n, hf, _, rfl⟩
  exact objective_le_sum_abs_rewards hF hcost leverage fee premium hf

theorem value_le_sum_abs_rewards {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (leverage fee : Label → ℝ) (premium : ℝ) {S : Finset Label} (hS : S.Nonempty) :
    value F leverage fee cost premium S ≤ ∑ i, |leverage i * premium - fee i| := by
  apply csSup_le (objectiveSet_nonempty hF _ cost hS)
  rintro g ⟨m, n, hf, _, rfl⟩
  exact objective_le_sum_abs_rewards hF hcost leverage fee premium hf

theorem holding_le_value {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (leverage fee : Label → ℝ) (premium : ℝ) {S : Finset Label} {k : Label} (hk : k ∈ S) :
    leverage k * premium - fee k - leverage k ^ 2 / 2 ≤ value F leverage fee cost premium S := by
  apply le_csSup (objectiveSet_bddAbove hF hcost leverage fee premium S)
  exact ⟨holdingOccupation F k, holdingSwitching k, holding_feasible hF k,
    holding_supported F hk, holding_objective hF leverage fee cost premium k⟩

/-- Both bounds are genuine finite real numbers for each retained holding label. -/
theorem value_bounds {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (leverage fee : Label → ℝ) (premium : ℝ) {S : Finset Label} {k : Label} (hk : k ∈ S) :
    leverage k * premium - fee k - leverage k ^ 2 / 2 ≤ value F leverage fee cost premium S ∧
      value F leverage fee cost premium S ≤ ∑ i, |leverage i * premium - fee i| :=
  ⟨holding_le_value hF hcost leverage fee premium hk,
    value_le_sum_abs_rewards hF hcost leverage fee premium ⟨k, hk⟩⟩

/-- Inclusion monotonicity of the actual balanced-measure supremum, without
attainment. The smaller menu is explicitly required to be nonempty. -/
theorem value_mono {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (leverage fee : Label → ℝ) (premium : ℝ) {S T : Finset Label}
    (hS : S.Nonempty) (hST : S ⊆ T) :
    value F leverage fee cost premium S ≤ value F leverage fee cost premium T :=
  csSup_le_csSup (objectiveSet_bddAbove hF hcost leverage fee premium T)
    (objectiveSet_nonempty hF _ cost hS) (objectiveSet_mono F _ cost hST)

theorem valueMonotone {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (leverage fee : Label → ℝ) (premium : ℝ) (full : Finset Label) :
    MinimalMenus.ValueMonotone full (value F leverage fee cost premium) := by
  intro S T hS hST _
  exact value_mono hF hcost leverage fee premium hS hST

theorem objectiveSet_univ (F : ℝ) (R : Label → ℝ → ℝ) (cost : ℝ) :
    objectiveSet F R cost Finset.univ = OptimalOccupationFaces.values F R cost := by
  ext g
  constructor
  · rintro ⟨m, n, hf, _, hJ⟩
    exact ⟨m, n, hf, hJ⟩
  · rintro ⟨m, n, hf, hJ⟩
    refine ⟨m, n, hf, ?_, hJ⟩
    rw [submenu_supported_iff]
    simp

theorem value_univ_eq_balancedPremium (F : ℝ) (N : ℕ)
    (leverage fee : Fin (N + 1) → ℝ) (cost premium : ℝ) :
    value F leverage fee cost premium Finset.univ =
      BalancedPremium.value F N leverage fee cost premium := by
  unfold value BalancedPremium.value
  rw [objectiveSet_univ, BalancedPremium.gain_range_eq_objectives]
  rfl

/-- Actual preserving submenus are exactly those containing a minimal one;
the monotonicity premise of the abstract theorem has been discharged. -/
theorem preserving_iff_contains_minimal {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (leverage fee : Label → ℝ) (premium : ℝ) {full S : Finset Label} (hS : S ⊆ full) :
    MinimalMenus.Preserving full (value F leverage fee cost premium) S ↔
      ∃ A ∈ MinimalMenus.minimalMenus full (value F leverage fee cost premium), A ⊆ S :=
  MinimalMenus.preserving_iff_contains_minimal
    (valueMonotone hF hcost leverage fee premium full) hS

theorem indispensable_eq_intersection {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (leverage fee : Label → ℝ) (premium : ℝ) {full : Finset Label} (hcard : 2 ≤ full.card) :
    MinimalMenus.indispensable full (value F leverage fee cost premium) =
      ⋂ A ∈ MinimalMenus.minimalMenus full (value F leverage fee cost premium), (A : Set Label) :=
  MinimalMenus.indispensable_eq_intersection
    (valueMonotone hF hcost leverage fee premium full) hcard

/-- This equivalence does not assert that preserving menus are intersection closed. -/
theorem intersectionClosed_iff_unique_minimal {F cost : ℝ} (hF : 1 < F) (hcost : 0 ≤ cost)
    (leverage fee : Label → ℝ) (premium : ℝ) {full : Finset Label} (hfull : full.Nonempty) :
    MinimalMenus.IntersectionClosed full (value F leverage fee cost premium) ↔
      ∃! A, MinimalMenus.MinimalPreserving full (value F leverage fee cost premium) A :=
  MinimalMenus.intersectionClosed_iff_unique_minimal hfull
    (valueMonotone hF hcost leverage fee premium full)

end Switching.BalancedMenuValue
end
