import ItoPort.NestedHysteresis
import Switching.AdjacentBias
import Mathlib.Order.Interval.Finset.Fin

/-!
# The actual nested binary indicators encode one menu label

The label is the number of high indicators. Nesting identifies each bit with
a prefix inequality and makes every selected mode value telescope into its
adjacent differences. The last theorem applies this algebra to the actual
ordered-threshold processes, including overlapping bands.
-/

noncomputable section
namespace ItoPort.NestedHysteresisEncoding
open MeasureTheory Set
open scoped NNReal BigOperators

variable {N : ℕ}

def highIndices (Y : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun r => Y r = true)

def label (Y : Fin N → Bool) : Fin (N + 1) :=
  ⟨(highIndices Y).card, Nat.lt_succ_of_le
    ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N))⟩

theorem high_iff_lt_label {Y : Fin N → Bool}
    (hnest : ∀ r s, r < s → Y s = true → Y r = true) (r : Fin N) :
    Y r = true ↔ r.val < (label Y).val := by
  classical
  constructor
  · intro hr
    have hsub : Finset.Iic r ⊆ highIndices Y := by
      intro s hs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsr := Finset.mem_Iic.mp hs
      rcases lt_or_eq_of_le hsr with hlt | rfl
      · exact hnest s r hlt hr
      · exact hr
    have hh := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hh
    exact Nat.lt_of_succ_le hh
  · intro hr
    by_contra hy
    have hsub : highIndices Y ⊆ Finset.Iio r := by
      intro s hs
      have hys := (Finset.mem_filter.mp hs).2
      apply Finset.mem_Iio.mpr
      by_contra hsr
      rcases lt_or_eq_of_le (le_of_not_gt hsr) with hlt | rfl
      · exact hy (hnest r s hlt hys)
      · exact hy hys
    have hh := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hh
    exact (not_lt_of_ge hh) hr

/-- This holds for any mode value, so it simultaneously supplies the
leverage, running reward, and fee decomposition. -/
theorem selected_value {Y : Fin N → Bool}
    (hnest : ∀ r s, r < s → Y s = true → Y r = true)
    (v : Fin (N + 1) → ℝ) :
    v (label Y) = v 0 + ∑ r : Fin N, if Y r then v r.succ - v r.castSucc else 0 := by
  have h := Switching.AdjacentBias.sum_adjacent_differences v (label Y)
  simp_rw [← high_iff_lt_label hnest] at h
  linarith

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

def indicators (X : ℝ≥0 → Ω → ℝ) (u w : Fin N → ℝ)
    (t : ℝ≥0) (ω : Ω) (r : Fin N) : Bool :=
  HysteresisPolicy.process X (u r) (w r) true t ω

def process (X : ℝ≥0 → Ω → ℝ) (u w : Fin N → ℝ)
    (t : ℝ≥0) (ω : Ω) : Fin (N + 1) :=
  label (indicators X u w t ω)

theorem indicators_nested {u w : Fin N → ℝ}
    (hband : ∀ r, u r < w r)
    (hu : ∀ r s, r < s → u s < u r)
    (hw : ∀ r s, r < s → w s < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ∀ r, X 0 ω ≤ w r) (t : ℝ≥0) :
    ∀ r s, r < s → indicators X u w t ω s = true →
      indicators X u w t ω r = true := by
  intro r s hrs hs
  exact NestedHysteresis.high_implies_high (hband r) (hband s) (hu r s hrs) (hw r s hrs)
    hcont (hinit r) (hinit s) t hs

/-- Literal actual-path decomposition. Endpoint orders are strict, but the
bands themselves need not be disjoint. -/
theorem process_value {u w : Fin N → ℝ}
    (hband : ∀ r, u r < w r)
    (hu : ∀ r s, r < s → u s < u r)
    (hw : ∀ r s, r < s → w s < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ∀ r, X 0 ω ≤ w r) (t : ℝ≥0) (v : Fin (N + 1) → ℝ) :
    v (process X u w t ω) = v 0 + ∑ r : Fin N,
      if HysteresisPolicy.process X (u r) (w r) true t ω then
        v r.succ - v r.castSucc else 0 :=
  selected_value (indicators_nested hband hu hw hcont hinit t) v

end ItoPort.NestedHysteresisEncoding
