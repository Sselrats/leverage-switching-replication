import Switching.PairArea
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Set.Card

/-!
# Finite critical-point test for the contact inequalities

This analytic adapter assumes the continuous contact functions and their
stated piecewise derivative formulas. It does not construct the canonical
majorant or identify deletion with these inequalities. When the left endpoint
is zero, continuity includes the supplied entrance extension at zero.

The finite candidate set uses the actual Gamma-normalized pair curves. Its
cardinality bound comes from their proved strict unimodality, not an assumed
root-count estimate.
-/

noncomputable section
namespace ItoPort.FiniteContactTest
open Set Switching
open scoped Topology

/-- Roots on the nonnegative state half-line. -/
def nonnegativeRoots (f : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | 0 ≤ x ∧ f x = c}

/-- A function strictly increasing before one peak and strictly decreasing
after it has at most two nonnegative roots at any level. -/
theorem roots_finite_card_le_two {f : ℝ → ℝ} {p c : ℝ}
    (hup : StrictMonoOn f (Icc 0 p)) (hdown : StrictAntiOn f (Ici p)) :
    (nonnegativeRoots f c).Finite ∧ (nonnegativeRoots f c).ncard ≤ 2 := by
  let L : Set ℝ := {x | 0 ≤ x ∧ x ≤ p ∧ f x = c}
  let R : Set ℝ := {x | 0 ≤ x ∧ p ≤ x ∧ f x = c}
  have hL : L.Subsingleton := by
    intro x hx y hy
    exact hup.injOn ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ (hx.2.2.trans hy.2.2.symm)
  have hR : R.Subsingleton := by
    intro x hx y hy
    exact hdown.injOn hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)
  have heq : nonnegativeRoots f c = L ∪ R := by
    ext x
    constructor
    · intro hx
      rcases le_total x p with h | h
      · exact Or.inl ⟨hx.1, h, hx.2⟩
      · exact Or.inr ⟨hx.1, h, hx.2⟩
    · rintro (hx | hx)
      · exact ⟨hx.1, hx.2.2⟩
      · exact ⟨hx.1, hx.2.2⟩
  rw [heq]
  refine ⟨hL.finite.union hR.finite, ?_⟩
  have hl : L.ncard ≤ 1 := (Set.ncard_le_one hL.finite).mpr (fun _ hx _ hy => hL hx hy)
  have hr : R.ncard ≤ 1 := (Set.ncard_le_one hR.finite).mpr (fun _ hx _ hy => hR hx hy)
  exact (Set.ncard_union_le L R).trans (by omega)

/-- The actual pair-curve level equations have at most two nonnegative roots,
including the endpoint zero when it is a root. -/
theorem pair_curve_roots_finite_card_le_two {F eta i j c : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2) :
    (nonnegativeRoots (PairArea.curve F eta i j) c).Finite ∧
      (nonnegativeRoots (PairArea.curve F eta i j) c).ncard ≤ 2 :=
  roots_finite_card_le_two (PairArea.curve_strictMonoOn hF heta hij hm)
    (PairArea.curve_strictAntiOn hF heta hij hm)

/-- The paper's K curve, with its actual permanent-reward offset. -/
def K (F eta i j x : ℝ) : ℝ :=
  PairArea.curve F eta i j x - PairCost.meanReward eta i

/-- Subtracting the fixed reward offset leaves the actual two-root bound intact. -/
theorem K_roots_finite_card_le_two {F eta i j c : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hij : i < j) (hm : 0 < (i + j) / 2) :
    (nonnegativeRoots (K F eta i j) c).Finite ∧
      (nonnegativeRoots (K F eta i j) c).ncard ≤ 2 := by
  have heq : nonnegativeRoots (K F eta i j) c =
      nonnegativeRoots (PairArea.curve F eta i j) (c + PairCost.meanReward eta i) := by
    ext x
    simp only [nonnegativeRoots, mem_ofPred_eq, K, sub_eq_iff_eq_add]
  rw [heq]
  exact pair_curve_roots_finite_card_le_two hF heta hij hm

/-- Endpoints, formula-change points, and the two actual level equations,
restricted to the compact contact interval. -/
def candidates (F eta r i j gamma beta a bo g k : ℝ) : Set ℝ :=
  Icc gamma beta ∩
    ({gamma, beta, a, bo} ∪ nonnegativeRoots (K F eta i j) k ∪
      nonnegativeRoots (PairArea.curve F eta r i) (g - k))

/-- There are at most eight candidate states, with repetitions automatically removed. -/
theorem candidates_finite_card_le_eight {F eta r i j gamma beta a bo g k : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hri : r < i) (hij : i < j)
    (hmri : 0 < (r + i) / 2) (hmij : 0 < (i + j) / 2) :
    (candidates F eta r i j gamma beta a bo g k).Finite ∧
      (candidates F eta r i j gamma beta a bo g k).ncard ≤ 8 := by
  obtain ⟨hK, hnK⟩ := K_roots_finite_card_le_two (c := k) hF heta hij hmij
  obtain ⟨hG, hnG⟩ := pair_curve_roots_finite_card_le_two (c := g - k) hF heta hri hmri
  have hP : ({gamma, beta, a, bo} : Set ℝ).Finite := by simp
  have hnP : ({gamma, beta, a, bo} : Set ℝ).ncard ≤ 4 := by
    have h1 := Set.ncard_insert_le gamma ({beta, a, bo} : Set ℝ)
    have h2 := Set.ncard_insert_le beta ({a, bo} : Set ℝ)
    have h3 := Set.ncard_insert_le a ({bo} : Set ℝ)
    simp only [Set.ncard_singleton] at h3
    omega
  have hUnion := (hP.union hK).union hG
  refine ⟨hUnion.subset inter_subset_right, ?_⟩
  apply (Set.ncard_le_ncard (show candidates F eta r i j gamma beta a bo g k ⊆
    ({gamma, beta, a, bo} ∪ nonnegativeRoots (K F eta i j) k ∪
      nonnegativeRoots (PairArea.curve F eta r i) (g - k)) from inter_subset_right) hUnion).trans
  have hu1 := Set.ncard_union_le ({gamma, beta, a, bo} : Set ℝ)
    (nonnegativeRoots (K F eta i j) k)
  have hu2 := Set.ncard_union_le
    ({gamma, beta, a, bo} ∪ nonnegativeRoots (K F eta i j) k)
    (nonnegativeRoots (PairArea.curve F eta r i) (g - k))
  omega

/-- Every continuous contact function with the actual piecewise derivatives
attains its interval maximum at one of the stated candidate points. -/
theorem exists_maximum_in_candidates {F eta r i j gamma beta a bo g k : ℝ}
    {C : ℝ → ℝ} (hF : 1 < F) (hgamma : 0 ≤ gamma) (hgb : gamma ≤ beta)
    (hC : ContinuousOn C (Icc gamma beta))
    (hderiv : ∀ z ∈ Ioo gamma beta, z ≠ a → z ≠ bo →
      HasDerivAt C ((K F eta i j z - k) / GreenPoisson.flux F z) z ∨
      HasDerivAt C ((g - k - PairArea.curve F eta r i z) / GreenPoisson.flux F z) z) :
    ∃ z ∈ candidates F eta r i j gamma beta a bo g k,
      ∀ x ∈ Icc gamma beta, C x ≤ C z := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hgb) hC
  refine ⟨z, ⟨hz, ?_⟩, hmax⟩
  by_cases hzg : z = gamma
  · subst z
    simp
  by_cases hzb : z = beta
  · subst z
    simp
  by_cases hza : z = a
  · subst z
    simp
  by_cases hzo : z = bo
  · subst z
    simp
  have hzi : z ∈ Ioo gamma beta := ⟨lt_of_le_of_ne hz.1 (Ne.symm hzg),
    lt_of_le_of_ne hz.2 hzb⟩
  have hz0 : 0 < z := hgamma.trans_lt hzi.1
  have hloc := hmax.isLocalMax (Icc_mem_nhds hzi.1 hzi.2)
  have hq := (GreenPoisson.flux_pos hF hz0).ne'
  rcases hderiv z hzi hza hzo with hd | hd
  · have he : K F eta i j z = k := sub_eq_zero.mp
      ((div_eq_zero_iff.mp (hloc.hasDerivAt_eq_zero hd)).resolve_right hq)
    exact Or.inl (Or.inr ⟨hz0.le, he⟩)
  · have he : PairArea.curve F eta r i z = g - k :=
      (sub_eq_zero.mp ((div_eq_zero_iff.mp (hloc.hasDerivAt_eq_zero hd)).resolve_right hq)).symm
    exact Or.inr ⟨hz0.le, he⟩

/-- Checking the stated candidates is equivalent to checking the entire compact
interval. At gamma = 0 the continuity assumption supplies the entrance value. -/
theorem bound_iff_on_candidates {F eta r i j gamma beta a bo g k M : ℝ}
    {C : ℝ → ℝ} (hF : 1 < F) (hgamma : 0 ≤ gamma) (hgb : gamma ≤ beta)
    (hC : ContinuousOn C (Icc gamma beta))
    (hderiv : ∀ z ∈ Ioo gamma beta, z ≠ a → z ≠ bo →
      HasDerivAt C ((K F eta i j z - k) / GreenPoisson.flux F z) z ∨
      HasDerivAt C ((g - k - PairArea.curve F eta r i z) / GreenPoisson.flux F z) z) :
    (∀ z ∈ Icc gamma beta, C z ≤ M) ↔
      ∀ z ∈ candidates F eta r i j gamma beta a bo g k, C z ≤ M := by
  constructor
  · intro h z hz
    exact h z hz.1
  · intro h z hz
    obtain ⟨w, hw, hmax⟩ := exists_maximum_in_candidates hF hgamma hgb hC hderiv
    exact (hmax z hz).trans (h w hw)


/-- A literal finite test with at most eight states for any family of contact
functions, in particular the two functions indexed by the outer labels.
The actual contact functions and their entrance extension remain explicit inputs. -/
theorem finite_contact_test {ι : Type*} {F eta r i j gamma beta a bo g k lambda : ℝ}
    (C : ι → ℝ → ℝ) (hF : 1 < F) (heta : 0 < eta)
    (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hgamma : 0 ≤ gamma) (hgb : gamma ≤ beta)
    (hC : ∀ s, ContinuousOn (C s) (Icc gamma beta))
    (hderiv : ∀ s z, z ∈ Ioo gamma beta → z ≠ a → z ≠ bo →
      HasDerivAt (C s) ((K F eta i j z - k) / GreenPoisson.flux F z) z ∨
      HasDerivAt (C s) ((g - k - PairArea.curve F eta r i z) / GreenPoisson.flux F z) z) :
    ∃ P : Finset ℝ, P.card ≤ 8 ∧
      (∀ z, z ∈ P ↔ z ∈ candidates F eta r i j gamma beta a bo g k) ∧
      ((∀ s z, z ∈ Icc gamma beta → C s z ≤ 2 * lambda) ↔
        ∀ s z, z ∈ P → C s z ≤ 2 * lambda) := by
  classical
  obtain ⟨hfinite, hcard⟩ := candidates_finite_card_le_eight
    (gamma := gamma) (beta := beta) (a := a) (bo := bo) (g := g) (k := k)
    hF heta hri hij (by linarith) (by linarith)
  refine ⟨hfinite.toFinset, ?_, ?_, ?_⟩
  · simpa only [← Set.ncard_eq_toFinset_card _ hfinite] using hcard
  · intro z
    exact hfinite.mem_toFinset
  · simp only [Set.Finite.mem_toFinset]
    exact forall_congr' (fun s => bound_iff_on_candidates hF hgamma hgb (hC s) (hderiv s))

end ItoPort.FiniteContactTest
