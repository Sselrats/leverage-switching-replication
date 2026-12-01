import ItoPort.FiniteChainHysteresis

/-! # Binary boundary coordinates of a separated adjacent chain -/

noncomputable section
namespace ItoPort.AdjacentBoundaryBits

variable {N : ℕ} {u w : Fin N → ℝ} {k k' : Fin (N + 1)} {x : ℝ}

/-- The chain lies on the high-label side of edge `r`. -/
def bit (k : Fin (N + 1)) (r : Fin N) : Bool := decide (r.val < k.val)

/-- Next target of the binary hysteresis process at this edge. -/
def boundary (u w : Fin N → ℝ) (k : Fin (N + 1)) (r : Fin N) : ℝ :=
  if bit k r then w r else u r

/-- Closed alignment of the chain aligns all individual binary coordinates. -/
theorem closed_alignment (hsep : ∀ r s, r < s → w s < u r)
    (hband : ∀ r, u r < w r) (hclosed : FiniteChainHysteresis.ContinuationClosed u w k x)
    (r : Fin N) : if bit k r then x ≤ w r else u r ≤ x := by
  by_cases hr : r.val < k.val
  · simp only [bit, decide_eq_true hr, ite_true]
    let s : Fin N := ⟨k.val - 1, by omega⟩
    have hs : k = s.succ := Fin.ext (by dsimp [s]; omega)
    have hx := hclosed.2 s hs
    rcases eq_or_lt_of_le (show r ≤ s from by change r.val ≤ k.val - 1; omega) with he | he
    · simpa only [he] using hx
    · exact hx.trans ((hsep r s he).le.trans (hband r).le)
  · simp only [bit, decide_eq_false hr, Bool.false_eq_true, ite_false]
    let s : Fin N := ⟨k.val, lt_of_le_of_lt (le_of_not_gt hr) r.isLt⟩
    have hs : k = s.castSucc := Fin.ext rfl
    have hx := hclosed.1 s hs
    rcases eq_or_lt_of_le (show s ≤ r from le_of_not_gt hr) with he | he
    · simpa only [he] using hx
    · exact (hband r).le.trans ((hsep s r he).le.trans hx)

/-- No individual binary target is reached during a chain holding interval. -/
theorem boundary_ne_of_open (hsep : ∀ r s, r < s → w s < u r)
    (hband : ∀ r, u r < w r) (hopen : FiniteChainHysteresis.ContinuationOpen u w k x)
    (r : Fin N) : x ≠ boundary u w k r := by
  by_cases hr : r.val < k.val
  · simp only [boundary, bit, decide_eq_true hr, ite_true]
    let s : Fin N := ⟨k.val - 1, by omega⟩
    have hs : k = s.succ := Fin.ext (by dsimp [s]; omega)
    have hx := hopen.2 s hs
    rcases eq_or_lt_of_le (show r ≤ s from by change r.val ≤ k.val - 1; omega) with he | he
    · simpa only [he] using hx.ne
    · exact (hx.trans ((hsep r s he).trans (hband r))).ne
  · simp only [boundary, bit, decide_eq_false hr, Bool.false_eq_true, ite_false]
    let s : Fin N := ⟨k.val, lt_of_le_of_lt (le_of_not_gt hr) r.isLt⟩
    have hs : k = s.castSucc := Fin.ext rfl
    have hx := hopen.1 s hs
    rcases eq_or_lt_of_le (show s ≤ r from le_of_not_gt hr) with he | he
    · simpa only [he] using hx.ne'
    · exact ((hband r).trans ((hsep s r he).trans hx)).ne'

/-- At an actual adjacent transition precisely its own binary coordinate flips,
and the switching state avoids all other pre-transition targets. -/
theorem switch_bits (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hswitch : (∃ r, k = r.castSucc ∧ x = u r ∧ k' = r.succ) ∨
      (∃ r, k = r.succ ∧ x = w r ∧ k' = r.castSucc)) :
    ∃ edge : Fin N, x = boundary u w k edge ∧ bit k' edge = !(bit k edge) ∧
      ∀ r, r ≠ edge → x ≠ boundary u w k r ∧ bit k' r = bit k r := by
  rcases hswitch with ⟨e, rfl, rfl, rfl⟩ | ⟨e, rfl, rfl, rfl⟩
  · refine ⟨e, by simp [boundary, bit], by simp [bit], ?_⟩
    intro r hr
    rcases lt_or_gt_of_ne hr with h | h
    · have h₁ : r.val < e.val := h
      have h₂ : r.val < e.val + 1 := by omega
      simp [boundary, bit, h₁, h₂, ((hband e).trans ((hsep r e h).trans (hband r))).ne]
    · have h₁ : ¬ r.val < e.val := not_lt.mpr h.le
      have h₂ : ¬ r.val < e.val + 1 := by change e.val < r.val at h; omega
      simp [boundary, bit, h₁, h₂, ((hband r).trans (hsep e r h)).ne']
  · refine ⟨e, by simp [boundary, bit], by simp [bit], ?_⟩
    intro r hr
    rcases lt_or_gt_of_ne hr with h | h
    · have h₁ : r.val < e.val := h
      have h₂ : r.val < e.val + 1 := by omega
      simp [boundary, bit, h₁, h₂, ((hsep r e h).trans (hband r)).ne]
    · have h₁ : ¬ r.val < e.val := not_lt.mpr h.le
      have h₂ : ¬ r.val < e.val + 1 := by change e.val < r.val at h; omega
      simp [boundary, bit, h₁, h₂, ((hband r).trans ((hsep e r h).trans (hband e))).ne']

end ItoPort.AdjacentBoundaryBits
