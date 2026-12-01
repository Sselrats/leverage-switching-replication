import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Minimal
import Mathlib.Order.Antichain

/-!
# The finite combinatorics of minimal preserving menus

For an arbitrary real-valued function on finite menus, monotonicity under
inclusion implies the combinatorial assertions of Proposition `prop:minimal`.
Preserving menus are explicitly nonempty. Thus binary intersection closure
requires every intersection to remain nonempty, as well as preserve value.
The deletion-value characterization assumes at least two ground labels so
every single-label deletion is still a valid nonempty menu.

No identification of this arbitrary value function with a CIR control value,
attainment of an optimizer, or occupation-support assertion is made here.
-/

namespace Switching.MinimalMenus

variable {α : Type*}

/-- Only nonempty menus contained in `full` enter the value monotonicity premise. -/
def ValueMonotone (full : Finset α) (value : Finset α → ℝ) : Prop :=
  ∀ ⦃A B : Finset α⦄, A.Nonempty → A ⊆ B → B ⊆ full → value A ≤ value B

/-- The empty menu is excluded even if its arbitrary numerical value matches. -/
def Preserving (full : Finset α) (value : Finset α → ℝ) (N : Finset α) : Prop :=
  N.Nonempty ∧ N ⊆ full ∧ value N = value full

def MinimalPreserving (full : Finset α) (value : Finset α → ℝ) (N : Finset α) : Prop :=
  Minimal (Preserving full value) N

def minimalMenus (full : Finset α) (value : Finset α → ℝ) : Set (Finset α) :=
  {N | MinimalPreserving full value N}

def indispensable [DecidableEq α] (full : Finset α) (value : Finset α → ℝ) : Set α :=
  {k | k ∈ full ∧ value (full.erase k) < value full}

/-- Closure includes the requirement that each binary intersection is nonempty. -/
def IntersectionClosed [DecidableEq α] (full : Finset α) (value : Finset α → ℝ) : Prop :=
  ∀ ⦃A B : Finset α⦄, Preserving full value A → Preserving full value B →
    Preserving full value (A ∩ B)

theorem full_preserving {full : Finset α} (value : Finset α → ℝ) (hfull : full.Nonempty) :
    Preserving full value full := ⟨hfull, Finset.Subset.refl _, rfl⟩

theorem empty_not_preserving (full : Finset α) (value : Finset α → ℝ) :
    ¬ Preserving full value ∅ := fun h => Finset.not_nonempty_empty h.1

/-- Preservation passes upwards among submenus of the full menu. -/
theorem preserving_upward {full A B : Finset α} {value : Finset α → ℝ}
    (hmono : ValueMonotone full value) (hA : Preserving full value A)
    (hAB : A ⊆ B) (hB : B ⊆ full) : Preserving full value B := by
  have hBne := hA.1.mono hAB
  refine ⟨hBne, hB, le_antisymm (hmono hBne hB (Finset.Subset.refl _)) ?_⟩
  rw [← hA.2.2]
  exact hmono hA.1 hAB hB

/-- Finite descent constructs a minimal preserving menu inside any preserving menu. -/
theorem exists_minimal_subset {full N : Finset α} {value : Finset α → ℝ}
    (hN : Preserving full value N) :
    ∃ A, A ⊆ N ∧ MinimalPreserving full value A :=
  exists_minimal_le_of_wellFoundedLT (Preserving full value) N hN

theorem minimalMenus_nonempty {full : Finset α} (value : Finset α → ℝ)
    (hfull : full.Nonempty) : (minimalMenus full value).Nonempty := by
  obtain ⟨A, _, hA⟩ := exists_minimal_subset (full_preserving value hfull)
  exact ⟨A, hA⟩

theorem minimalMenus_finite (full : Finset α) (value : Finset α → ℝ) :
    (minimalMenus full value).Finite := by
  apply full.powerset.finite_toSet.subset
  intro A hA
  exact Finset.mem_powerset.mpr hA.1.2.1

theorem minimal_eq_of_subset {full A B : Finset α} {value : Finset α → ℝ}
    (hA : MinimalPreserving full value A) (hB : MinimalPreserving full value B)
    (hAB : A ⊆ B) : A = B :=
  Finset.Subset.antisymm hAB (hB.2 hA.1 hAB)

theorem minimalMenus_antichain (full : Finset α) (value : Finset α → ℝ) :
    IsAntichain (fun A B : Finset α => A ⊆ B) (minimalMenus full value) := by
  intro A hA B hB hne hAB
  exact hne (minimal_eq_of_subset hA hB hAB)

/-- A submenu preserves value exactly when it contains some minimal preserving menu. -/
theorem preserving_iff_contains_minimal {full N : Finset α} {value : Finset α → ℝ}
    (hmono : ValueMonotone full value) (hN : N ⊆ full) :
    Preserving full value N ↔ ∃ A ∈ minimalMenus full value, A ⊆ N := by
  constructor
  · intro hp
    obtain ⟨A, hAN, hA⟩ := exists_minimal_subset hp
    exact ⟨A, hA, hAN⟩
  · rintro ⟨A, hA, hAN⟩
    exact preserving_upward hmono hA.1 hAN hN

/-- At least two ground labels ensure deletion does not evaluate an empty menu. -/
theorem erase_nonempty [DecidableEq α] {full : Finset α} (hcard : 2 ≤ full.card) (k : α) :
    (full.erase k).Nonempty :=
  (Finset.one_lt_card_iff_nontrivial.mp hcard).erase_nonempty

/-- A label is indispensable exactly when all minimal preserving menus contain it. -/
theorem indispensable_iff_mem_all_minimal [DecidableEq α]
    {full : Finset α} {value : Finset α → ℝ}
    (hmono : ValueMonotone full value) (hcard : 2 ≤ full.card) (k : α) :
    k ∈ indispensable full value ↔ ∀ A ∈ minimalMenus full value, k ∈ A := by
  constructor
  · intro hk A hA
    by_contra hkA
    have hsub : A ⊆ full.erase k := Finset.subset_erase.mpr ⟨hA.1.2.1, hkA⟩
    have he := preserving_upward hmono hA.1 hsub (Finset.erase_subset _ _)
    exact (ne_of_lt hk.2) he.2.2
  · intro hall
    have hfull : full.Nonempty :=
      (erase_nonempty hcard k).mono (Finset.erase_subset _ _)
    obtain ⟨A, hA⟩ := minimalMenus_nonempty value hfull
    refine ⟨hA.1.2.1 (hall A hA), ?_⟩
    have hle := hmono (erase_nonempty hcard k) (Finset.erase_subset _ _)
      (Finset.Subset.refl full)
    apply lt_of_le_of_ne hle
    intro heq
    have he : Preserving full value (full.erase k) :=
      ⟨erase_nonempty hcard k, Finset.erase_subset _ _, heq⟩
    obtain ⟨B, hBsub, hB⟩ := exists_minimal_subset he
    exact Finset.notMem_erase k full (hBsub (hall B hB))

/-- The literal intersection identity for indispensable labels. -/
theorem indispensable_eq_intersection [DecidableEq α]
    {full : Finset α} {value : Finset α → ℝ}
    (hmono : ValueMonotone full value) (hcard : 2 ≤ full.card) :
    indispensable full value = ⋂ A ∈ minimalMenus full value, (A : Set α) := by
  ext k
  simp only [Set.mem_iInter, Finset.mem_coe]
  exact indispensable_iff_mem_all_minimal hmono hcard k

/-- Binary intersection closure is equivalent to a unique minimal preserving menu.
No convention that discards empty intersections is used. -/
theorem intersectionClosed_iff_unique_minimal [DecidableEq α]
    {full : Finset α} {value : Finset α → ℝ}
    (hfull : full.Nonempty) (hmono : ValueMonotone full value) :
    IntersectionClosed full value ↔ ∃! A, MinimalPreserving full value A := by
  constructor
  · intro hclosed
    obtain ⟨A, hA⟩ := minimalMenus_nonempty value hfull
    refine ⟨A, hA, ?_⟩
    intro B hB
    have hI := hclosed hA.1 hB.1
    have hAI := hA.2 hI Finset.inter_subset_left
    have hBI := hB.2 hI Finset.inter_subset_right
    exact Finset.Subset.antisymm (hBI.trans Finset.inter_subset_left)
      (hAI.trans Finset.inter_subset_right)
  · rintro ⟨A, hA, hunique⟩ B C hB hC
    obtain ⟨B₀, hB₀sub, hB₀⟩ := exists_minimal_subset hB
    obtain ⟨C₀, hC₀sub, hC₀⟩ := exists_minimal_subset hC
    have hAB : A ⊆ B := (hunique B₀ hB₀) ▸ hB₀sub
    have hAC : A ⊆ C := (hunique C₀ hC₀) ▸ hC₀sub
    exact preserving_upward hmono hA.1 (Finset.subset_inter hAB hAC)
      (Finset.inter_subset_left.trans hB.2.1)

/-- Two disjoint preserving menus obstruct intersection closure because the
empty intersection is not a preserving menu. -/
theorem not_intersectionClosed_of_disjoint [DecidableEq α]
    {full A B : Finset α} {value : Finset α → ℝ}
    (hA : Preserving full value A) (hB : Preserving full value B) (hdisj : Disjoint A B) :
    ¬ IntersectionClosed full value := by
  intro hclosed
  have hI := hclosed hA hB
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj] at hI
  exact empty_not_preserving full value hI

end Switching.MinimalMenus
