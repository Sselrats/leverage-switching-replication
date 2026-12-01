import Switching.BalancedOccupation

/-!
# Actual restriction and zero extension of occupation and switching measures

A finite label inclusion induces an inclusion of directed off-diagonal
edges. Occupation and switching measures are extended by explicit finite
sums with zero outside the image. The normalized compact-balanced feasible
class is preserved in both directions, and the actual reward-cost objective
is unchanged. Restriction requires zero occupation outside the submenu and
zero flow on every edge with an outside endpoint.

No optimal value, attainment, strong duality, or stochastic realization is
assumed. Objective equalities reindex individual measures exactly; they do
not split an integral against a sum of different measures.
-/

noncomputable section
namespace Switching.OccupationRestriction
open MeasureTheory Set Filter
open scoped BigOperators

variable {Small Label : Type*} [Fintype Small] [Fintype Label]
  [DecidableEq Small] [DecidableEq Label]

/-- Explicit finite-sum extension by zero along an injective inclusion. -/
def zeroExtend {A : Type*} [AddCommMonoid A] (ι : Small ↪ Label) (f : Small → A) (i : Label) : A :=
  ∑ j, if ι j = i then f j else 0

omit [Fintype Label] in
@[simp] theorem zeroExtend_apply {A : Type*} [AddCommMonoid A]
    (ι : Small ↪ Label) (f : Small → A) (j : Small) : zeroExtend ι f (ι j) = f j := by
  simp [zeroExtend, ι.injective.eq_iff]

omit [Fintype Label] [DecidableEq Small] in
theorem zeroExtend_eq_zero {A : Type*} [AddCommMonoid A]
    (ι : Small ↪ Label) (f : Small → A) {i : Label} (hi : i ∉ range ι) : zeroExtend ι f i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (fun he => hi ⟨j, he⟩)

omit [DecidableEq Small] in
theorem sum_zeroExtend {A : Type*} [AddCommMonoid A]
    (ι : Small ↪ Label) (f : Small → A) : (∑ i, zeroExtend ι f i) = ∑ j, f j := by
  unfold zeroExtend
  rw [Finset.sum_comm]
  simp

/-- Reindex after evaluating a function which vanishes at a zero entry. -/
theorem sum_map_zeroExtend {A C : Type*} [AddCommMonoid A] [AddCommMonoid C]
    (ι : Small ↪ Label) (f : Small → A) (g : Label → A → C) (hg : ∀ i, g i 0 = 0) :
    (∑ i, g i (zeroExtend ι f i)) = ∑ j, g (ι j) (f j) := by
  have heq : (fun i => g i (zeroExtend ι f i)) = zeroExtend ι (fun j => g (ι j) (f j)) := by
    funext i
    by_cases hi : i ∈ range ι
    · obtain ⟨j, rfl⟩ := hi
      simp
    · rw [zeroExtend_eq_zero ι f hi, zeroExtend_eq_zero ι _ hi, hg i]
  rw [heq, sum_zeroExtend]

/-- The endpoints remain distinct under an injective label inclusion. -/
def edgeInclusion (ι : Small ↪ Label) : OccupationGap.Edge Small ↪ OccupationGap.Edge Label where
  toFun e := ⟨(ι e.val.1, ι e.val.2), fun h => e.property (ι.injective h)⟩
  inj' := by
    intro e f h
    apply Subtype.ext
    apply Prod.ext
    · exact ι.injective (congrArg (fun a : OccupationGap.Edge Label => a.val.1) h)
    · exact ι.injective (congrArg (fun a : OccupationGap.Edge Label => a.val.2) h)

omit [Fintype Small] [Fintype Label] [DecidableEq Small] [DecidableEq Label] in
@[simp] theorem edgeInclusion_source (ι : Small ↪ Label) (e : OccupationGap.Edge Small) :
    (edgeInclusion ι e).val.1 = ι e.val.1 := rfl

omit [Fintype Small] [Fintype Label] [DecidableEq Small] [DecidableEq Label] in
@[simp] theorem edgeInclusion_target (ι : Small ↪ Label) (e : OccupationGap.Edge Small) :
    (edgeInclusion ι e).val.2 = ι e.val.2 := rfl

omit [Fintype Small] [Fintype Label] [DecidableEq Small] [DecidableEq Label] in
theorem mem_range_edgeInclusion (ι : Small ↪ Label) (e : OccupationGap.Edge Label) :
    e ∈ range (edgeInclusion ι) ↔ e.val.1 ∈ range ι ∧ e.val.2 ∈ range ι := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨⟨f.val.1, rfl⟩, ⟨f.val.2, rfl⟩⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hij : i ≠ j := by
      intro he
      apply e.property
      rw [← hi, ← hj, he]
    refine ⟨⟨(i, j), hij⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext hi hj

def extendOccupation (ι : Small ↪ Label) (m : Small → Measure ℝ) : Label → Measure ℝ :=
  zeroExtend ι m

def extendSwitching (ι : Small ↪ Label) (n : OccupationGap.Edge Small → Measure ℝ) :
    OccupationGap.Edge Label → Measure ℝ := zeroExtend (edgeInclusion ι) n

def restrictOccupation (ι : Small ↪ Label) (m : Label → Measure ℝ) : Small → Measure ℝ :=
  fun j => m (ι j)

def restrictSwitching (ι : Small ↪ Label) (n : OccupationGap.Edge Label → Measure ℝ) :
    OccupationGap.Edge Small → Measure ℝ := fun e => n (edgeInclusion ι e)

/-- This is the actual zero-occupation, zero-incident-flow face. -/
def Supported (ι : Small ↪ Label) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ) : Prop :=
  (∀ i, i ∉ range ι → m i = 0) ∧
    (∀ e, e.val.1 ∉ range ι ∨ e.val.2 ∉ range ι → n e = 0)

omit [Fintype Label] [DecidableEq Small] in
theorem Supported.switching_zero {ι : Small ↪ Label} {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hs : Supported ι m n)
    {e : OccupationGap.Edge Label} (he : e ∉ range (edgeInclusion ι)) : n e = 0 := by
  apply hs.2 e
  by_contra h
  apply he
  apply (mem_range_edgeInclusion ι e).2
  simpa only [not_or, not_not] using h

omit [Fintype Label] in
@[simp] theorem restrict_extend_occupation (ι : Small ↪ Label) (m : Small → Measure ℝ) :
    restrictOccupation ι (extendOccupation ι m) = m := by
  funext j
  exact zeroExtend_apply ι m j

omit [Fintype Label] in
@[simp] theorem restrict_extend_switching (ι : Small ↪ Label)
    (n : OccupationGap.Edge Small → Measure ℝ) : restrictSwitching ι (extendSwitching ι n) = n := by
  funext e
  exact zeroExtend_apply (edgeInclusion ι) n e

omit [Fintype Label] in
theorem extend_restrict_occupation {ι : Small ↪ Label} {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hs : Supported ι m n) :
    extendOccupation ι (restrictOccupation ι m) = m := by
  funext i
  by_cases hi : i ∈ range ι
  · obtain ⟨j, rfl⟩ := hi
    exact zeroExtend_apply ι _ j
  · exact (zeroExtend_eq_zero ι _ hi).trans (hs.1 i hi).symm

omit [Fintype Label] in
theorem extend_restrict_switching {ι : Small ↪ Label} {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hs : Supported ι m n) :
    extendSwitching ι (restrictSwitching ι n) = n := by
  funext e
  by_cases he : e ∈ range (edgeInclusion ι)
  · obtain ⟨f, rfl⟩ := he
    exact zeroExtend_apply (edgeInclusion ι) _ f
  · exact (zeroExtend_eq_zero (edgeInclusion ι) _ he).trans (hs.switching_zero he).symm

omit [Fintype Label] in
theorem supported_extend (ι : Small ↪ Label) (m : Small → Measure ℝ)
    (n : OccupationGap.Edge Small → Measure ℝ) : Supported ι (extendOccupation ι m) (extendSwitching ι n) := by
  refine ⟨fun i hi => zeroExtend_eq_zero ι m hi, ?_⟩
  intro e he
  apply zeroExtend_eq_zero (edgeInclusion ι) n
  intro hmem
  obtain ⟨hsrc, hdst⟩ := (mem_range_edgeInclusion ι e).1 hmem
  exact he.elim (fun h => h hsrc) (fun h => h hdst)

/-- Labelwise balance on an included label is exactly its reduced balance. -/
theorem labelBalance_extend_at (ι : Small ↪ Label) (F : ℝ)
    (m : Small → Measure ℝ) (n : OccupationGap.Edge Small → Measure ℝ) (i : Small) (φ : ℝ → ℝ) :
    CompactBalance.labelBalance F (extendOccupation ι m) (extendSwitching ι n) (ι i) φ =
      CompactBalance.labelBalance F m n i φ := by
  unfold CompactBalance.labelBalance extendOccupation extendSwitching
  rw [zeroExtend_apply]
  rw [sum_map_zeroExtend (edgeInclusion ι) n
    (fun e ν => if e.val.2 = ι i then ∫ x, φ x ∂ν else 0) (by intro e; simp)]
  rw [sum_map_zeroExtend (edgeInclusion ι) n
    (fun e ν => if e.val.1 = ι i then ∫ x, φ x ∂ν else 0) (by intro e; simp)]
  simp only [edgeInclusion_source, edgeInclusion_target, ι.injective.eq_iff]

theorem labelBalance_extend_outside (ι : Small ↪ Label) (F : ℝ)
    (m : Small → Measure ℝ) (n : OccupationGap.Edge Small → Measure ℝ) {i : Label}
    (hi : i ∉ range ι) (φ : ℝ → ℝ) :
    CompactBalance.labelBalance F (extendOccupation ι m) (extendSwitching ι n) i φ = 0 := by
  unfold CompactBalance.labelBalance extendOccupation extendSwitching
  rw [zeroExtend_eq_zero ι m hi]
  rw [sum_map_zeroExtend (edgeInclusion ι) n
    (fun e ν => if e.val.2 = i then ∫ x, φ x ∂ν else 0) (by intro e; simp)]
  rw [sum_map_zeroExtend (edgeInclusion ι) n
    (fun e ν => if e.val.1 = i then ∫ x, φ x ∂ν else 0) (by intro e; simp)]
  have hne (j : Small) : ι j ≠ i := fun he => hi ⟨j, he⟩
  simp [hne]

theorem feasible_extend (ι : Small ↪ Label) {F : ℝ}
    {m : Small → Measure ℝ} {n : OccupationGap.Edge Small → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) :
    BalancedOccupation.Feasible F (extendOccupation ι m) (extendSwitching ι n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ range ι
    · obtain ⟨j, rfl⟩ := hi
      simpa only [extendOccupation, zeroExtend_apply] using hf.occupation_finite j
    · rw [show extendOccupation ι m i = 0 from zeroExtend_eq_zero ι m hi]
      infer_instance
  · intro e
    by_cases he : e ∈ range (edgeInclusion ι)
    · obtain ⟨f, rfl⟩ := he
      simpa only [extendSwitching, zeroExtend_apply] using hf.switching_finite f
    · rw [show extendSwitching ι n e = 0 from zeroExtend_eq_zero (edgeInclusion ι) n he]
      infer_instance
  · simpa only [extendOccupation, sum_zeroExtend] using hf.mass_one
  · intro i
    by_cases hi : i ∈ range ι
    · obtain ⟨j, rfl⟩ := hi
      simpa only [extendOccupation, zeroExtend_apply] using hf.occupation_positive j
    · rw [show extendOccupation ι m i = 0 from zeroExtend_eq_zero ι m hi]
      simp
  · intro e
    by_cases he : e ∈ range (edgeInclusion ι)
    · obtain ⟨f, rfl⟩ := he
      simpa only [extendSwitching, zeroExtend_apply] using hf.switching_positive f
    · rw [show extendSwitching ι n e = 0 from zeroExtend_eq_zero (edgeInclusion ι) n he]
      simp
  · intro i φ
    by_cases hi : i ∈ range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [labelBalance_extend_at]
      exact hf.balance j φ
    · exact labelBalance_extend_outside ι F m n hi φ

theorem feasible_restrict (ι : Small ↪ Label) {F : ℝ}
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) (hs : Supported ι m n) :
    BalancedOccupation.Feasible F (restrictOccupation ι m) (restrictSwitching ι n) := by
  refine ⟨fun i => hf.occupation_finite (ι i), fun e => hf.switching_finite (edgeInclusion ι e),
    ?_, fun i => hf.occupation_positive (ι i), fun e => hf.switching_positive (edgeInclusion ι e), ?_⟩
  · have heq : (∑ i, restrictOccupation ι m i) = ∑ j, m j := by
      rw [← sum_zeroExtend ι (restrictOccupation ι m)]
      change (∑ j, extendOccupation ι (restrictOccupation ι m) j) = _
      rw [extend_restrict_occupation hs]
    rw [heq]
    exact hf.mass_one
  · intro i φ
    rw [← labelBalance_extend_at ι F]
    rw [extend_restrict_occupation hs, extend_restrict_switching hs]
    exact hf.balance (ι i) φ

/-- Pure reindexing preserves the actual objective, without any integral-splitting premise. -/
theorem objective_extend (ι : Small ↪ Label) (m : Small → Measure ℝ)
    (n : OccupationGap.Edge Small → Measure ℝ) (R : Label → ℝ → ℝ) (cost : ℝ) :
    OccupationGap.objective (extendOccupation ι m) (extendSwitching ι n) R cost =
      OccupationGap.objective m n (fun i => R (ι i)) cost := by
  unfold OccupationGap.objective extendOccupation extendSwitching
  rw [sum_map_zeroExtend ι m (fun i ν => ∫ x, R i x ∂ν) (by intro i; simp)]
  rw [sum_map_zeroExtend (edgeInclusion ι) n (fun _ ν => ν.real univ) (by intro e; simp)]

omit [Fintype Label] in
/-- The same reindexing also preserves genuine integrability of all reward terms. -/
theorem reward_integrable_extend_iff (ι : Small ↪ Label) (m : Small → Measure ℝ)
    (R : Label → ℝ → ℝ) :
    (∀ i, Integrable (R i) (extendOccupation ι m i)) ↔ ∀ j, Integrable (R (ι j)) (m j) := by
  constructor
  · intro h j
    simpa only [extendOccupation, zeroExtend_apply] using h (ι j)
  · intro h i
    by_cases hi : i ∈ range ι
    · obtain ⟨j, rfl⟩ := hi
      simpa only [extendOccupation, zeroExtend_apply] using h j
    · rw [show extendOccupation ι m i = 0 from zeroExtend_eq_zero ι m hi]
      simp

theorem objective_restrict (ι : Small ↪ Label) {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hs : Supported ι m n)
    (R : Label → ℝ → ℝ) (cost : ℝ) :
    OccupationGap.objective (restrictOccupation ι m) (restrictSwitching ι n) (fun i => R (ι i)) cost =
      OccupationGap.objective m n R cost := by
  rw [← objective_extend ι, extend_restrict_occupation hs, extend_restrict_switching hs]

/-- A full feasible vector lies on the submenu face exactly when it is the
zero extension of a reduced feasible vector. -/
theorem feasible_supported_iff (ι : Small ↪ Label) (F : ℝ)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ) :
    (BalancedOccupation.Feasible F m n ∧ Supported ι m n) ↔
      ∃ (m' : Small → Measure ℝ) (n' : OccupationGap.Edge Small → Measure ℝ),
        BalancedOccupation.Feasible F m' n' ∧ extendOccupation ι m' = m ∧ extendSwitching ι n' = n := by
  constructor
  · rintro ⟨hf, hs⟩
    exact ⟨restrictOccupation ι m, restrictSwitching ι n, feasible_restrict ι hf hs,
      extend_restrict_occupation hs, extend_restrict_switching hs⟩
  · rintro ⟨m', n', hf, rfl, rfl⟩
    exact ⟨feasible_extend ι hf, supported_extend ι m' n'⟩

/-- The canonical inclusion of the actual labels retained by a finite submenu. -/
def submenuInclusion (S : Finset Label) : {i : Label // i ∈ S} ↪ Label :=
  Function.Embedding.subtype (fun i => i ∈ S)

omit [Fintype Label] [DecidableEq Label] in
theorem submenu_supported_iff (S : Finset Label) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ) :
    Supported (submenuInclusion S) m n ↔
      (∀ i, i ∉ S → m i = 0) ∧ (∀ e, e.val.1 ∉ S ∨ e.val.2 ∉ S → n e = 0) := by
  have hr : range (submenuInclusion S) = (S : Set Label) := by
    ext i
    simp [submenuInclusion]
  simp only [Supported, hr, Finset.mem_coe]

theorem submenu_feasible_supported_iff (S : Finset Label) (F : ℝ)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ) :
    (BalancedOccupation.Feasible F m n ∧
      ((∀ i, i ∉ S → m i = 0) ∧ (∀ e, e.val.1 ∉ S ∨ e.val.2 ∉ S → n e = 0))) ↔
      ∃ (m' : {i : Label // i ∈ S} → Measure ℝ)
        (n' : OccupationGap.Edge {i : Label // i ∈ S} → Measure ℝ),
        BalancedOccupation.Feasible F m' n' ∧ extendOccupation (submenuInclusion S) m' = m ∧
          extendSwitching (submenuInclusion S) n' = n := by
  rw [← submenu_supported_iff]
  exact feasible_supported_iff (submenuInclusion S) F m n

/-- Normalization rules out a feasible vector supported on the empty submenu. -/
theorem submenu_nonempty_of_feasible {S : Finset Label} {F : ℝ}
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) (hs : Supported (submenuInclusion S) m n) :
    S.Nonempty := by
  by_contra hS
  have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
  have hm : m = fun _ => 0 := by
    funext i
    exact ((submenu_supported_iff S m n).1 hs).1 i (by simp [hS0])
  have hmass := hf.mass_one
  simp [hm] at hmass

end Switching.OccupationRestriction
end
