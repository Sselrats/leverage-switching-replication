import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert
import Lean.Elab.Tactic.Omega

/-!
# Increasing-path potentials and the common-strip certificate

This file formalizes the finite combinatorial part of the common-strip proof in
`paper_switching_frequency_v5.5.tex`, Theorem `thm:threshold`.

The edge cost `c a b` is an arbitrary real number. Nonnegativity, anchor
dominance, the anchored-path bound, and the analytic oscillation estimates are
explicit hypotheses. No CIR formula, stochastic verification theorem, or
regenerative-cycle argument is asserted here.
-/

namespace Switching.PathCertificate

/-- A path may start at any label. Each traversed edge contributes `c a b - L`. -/
inductive WeightedPath (c : ℕ → ℕ → ℝ) (L : ℝ) : ℕ → ℝ → Prop
  | zero (b : ℕ) : WeightedPath c L b 0
  | step {a b : ℕ} {w : ℝ} (hab : a < b) (previous : WeightedPath c L a w) :
      WeightedPath c L b (w + c a b - L)

/-- An anchored path starts at label zero. Its weight is the sum of edge costs
minus `L` for each edge. Thus its weight is at most `L` exactly when its cost
sum is at most `(number of edges + 1) * L`. -/
inductive AnchoredPath (c : ℕ → ℕ → ℝ) (L : ℝ) : ℕ → ℝ → Prop
  | zero : AnchoredPath c L 0 0
  | step {a b : ℕ} {w : ℝ} (hab : a < b) (previous : AnchoredPath c L a w) :
      AnchoredPath c L b (w + c a b - L)

/-- The same anchored increasing path records its number of edges and its
unpenalized sum of edge costs. -/
inductive CostPath (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ → Prop
  | zero : CostPath c 0 0 0
  | step {a b k : ℕ} {s : ℝ} (hab : a < b) (previous : CostPath c a k s) :
      CostPath c b (k + 1) (s + c a b)

theorem CostPath.length_le_end {c : ℕ → ℕ → ℝ} {b k : ℕ} {s : ℝ}
    (hp : CostPath c b k s) : k ≤ b := by
  induction hp with
  | zero => omega
  | step hab hp ih => omega

theorem CostPath.to_anchored {c : ℕ → ℕ → ℝ} {b k : ℕ} {s : ℝ}
    (hp : CostPath c b k s) (L : ℝ) : AnchoredPath c L b (s - (k : ℝ) * L) := by
  induction hp with
  | zero => simpa using AnchoredPath.zero (c := c) (L := L)
  | @step a b k s hab hp ih =>
      have hs := AnchoredPath.step hab ih
      convert hs using 1
      simp only [Nat.cast_add, Nat.cast_one]
      ring

theorem AnchoredPath.cost_representation {c : ℕ → ℕ → ℝ} {L : ℝ}
    {b : ℕ} {w : ℝ} (hp : AnchoredPath c L b w) :
    ∃ k s, CostPath c b k s ∧ w = s - (k : ℝ) * L := by
  induction hp with
  | zero => exact ⟨0, 0, CostPath.zero, by simp⟩
  | @step a b w hab hp ih =>
      rcases ih with ⟨k, s, hs, hw⟩
      refine ⟨k + 1, s + c a b, CostPath.step hab hs, ?_⟩
      rw [hw]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

/-- The path-weight assumption has exactly the manuscript's numerator and
intervention-count normalization: `2 * sum c ≤ (k + 1) * (2 * L)`. -/
theorem normalized_path_bound_iff {c : ℕ → ℕ → ℝ} {L : ℝ} {N : ℕ} :
    (∀ b k s, b ≤ N → CostPath c b k s →
      2 * s ≤ ((k : ℝ) + 1) * (2 * L)) ↔
      (∀ b w, b ≤ N → AnchoredPath c L b w → w ≤ L) := by
  constructor
  · intro h b w hb hp
    rcases hp.cost_representation with ⟨k, s, hs, hw⟩
    have ht := h b k s hb hs
    rw [hw]
    nlinarith
  · intro h b k s hb hp
    have ht := h b (s - (k : ℝ) * L) hb (hp.to_anchored L)
    nlinarith

/-- The dynamic program is defined from the costs; its desired inequalities
are not part of the definition or assumed as axioms. -/
noncomputable def potential (c : ℕ → ℕ → ℝ) (L : ℝ) : ℕ → ℝ
  | 0 => 0
  | b + 1 => max 0 ((Finset.univ : Finset (Fin (b + 1))).sup'
      Finset.univ_nonempty (fun a => potential c L a.val + c a.val (b + 1) - L))
termination_by b => b
decreasing_by exact a.isLt

@[simp] theorem potential_zero (c : ℕ → ℕ → ℝ) (L : ℝ) : potential c L 0 = 0 := by
  simp [potential]

theorem potential_nonneg (c : ℕ → ℕ → ℝ) (L : ℝ) (b : ℕ) :
    0 ≤ potential c L b := by
  cases b with
  | zero => simp
  | succ b =>
      rw [potential]
      exact le_max_left _ _

/-- Every incoming edge satisfies the lower difference constraint. -/
theorem edge_le_potential (c : ℕ → ℕ → ℝ) (L : ℝ) {a b : ℕ} (hab : a < b) :
    potential c L a + c a b - L ≤ potential c L b := by
  cases b with
  | zero => omega
  | succ b =>
      rw [potential]
      exact (Finset.le_sup' (s := (Finset.univ : Finset (Fin (b + 1))))
        (f := fun a => potential c L a.val + c a.val (b + 1) - L)
        (Finset.mem_univ (⟨a, hab⟩ : Fin (b + 1)))).trans (le_max_right _ _)

/-- A finite path attains the recursively constructed potential. -/
theorem potential_attained (c : ℕ → ℕ → ℝ) (L : ℝ) (b : ℕ) :
    WeightedPath c L b (potential c L b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
      cases b with
      | zero => simpa using WeightedPath.zero (c := c) (L := L) 0
      | succ b =>
          let f : Fin (b + 1) → ℝ := fun a => potential c L a.val + c a.val (b + 1) - L
          let m := (Finset.univ : Finset (Fin (b + 1))).sup' Finset.univ_nonempty f
          by_cases hm : m ≤ 0
          · have ht : potential c L (b + 1) = 0 := by
              rw [potential]
              exact max_eq_left hm
            rw [ht]
            exact WeightedPath.zero _
          · obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup'
              (s := (Finset.univ : Finset (Fin (b + 1)))) Finset.univ_nonempty f
            have ht : potential c L (b + 1) = f a := by
              rw [potential]
              change max 0 m = f a
              rw [max_eq_right (le_of_not_ge hm)]
              exact heq
            rw [ht]
            exact WeightedPath.step a.isLt (ih a.val a.isLt)

/-- Anchor dominance allows replacing the first edge of a nonzero path by an
edge from zero without decreasing the path weight. -/
theorem WeightedPath.zero_or_anchored {c : ℕ → ℕ → ℝ} {L : ℝ} {N b : ℕ} {w : ℝ}
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hp : WeightedPath c L b w) :
    b ≤ N → w ≤ 0 ∨ ∃ v, AnchoredPath c L b v ∧ w ≤ v := by
  induction hp with
  | zero b =>
      intro _
      exact Or.inl le_rfl
  | @step a b w hab hp ih =>
      intro hb
      rcases ih ((Nat.le_of_lt hab).trans hb) with hw | ⟨v, hv, hw⟩
      · right
        refine ⟨c 0 b - L, ?_, ?_⟩
        · simpa using AnchoredPath.step (c := c) (L := L)
            (Nat.zero_lt_of_lt hab) AnchoredPath.zero
        · have hd := hdom a b hab hb
          linarith
      · right
        exact ⟨v + c a b - L, AnchoredPath.step hab hv, by linarith⟩

/-- The anchored-path threshold bounds every dynamic-program potential. -/
theorem potential_le_of_anchored_bound {c : ℕ → ℕ → ℝ} {L : ℝ} {N : ℕ}
    (hL : 0 ≤ L)
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hpath : ∀ b w, b ≤ N → AnchoredPath c L b w → w ≤ L)
    {b : ℕ} (hb : b ≤ N) : potential c L b ≤ L := by
  rcases (potential_attained c L b).zero_or_anchored hdom hb with hw | ⟨v, hv, hw⟩
  · exact hw.trans hL
  · exact hw.trans (hpath b v hb hv)

/-- All four bounds used in the manuscript follow from the path threshold,
nonnegative anchored costs, and anchor dominance. -/
theorem potential_bounds {c : ℕ → ℕ → ℝ} {L : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hc0 : c 0 0 = 0)
    (hc : ∀ b, b ≤ N → 0 ≤ c 0 b)
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hpath : ∀ b w, b ≤ N → AnchoredPath c L b w → w ≤ L)
    {b : ℕ} (hb : b ≤ N) :
    0 ≤ potential c L b ∧ potential c L b ≤ L ∧
      c 0 b - L ≤ potential c L b ∧ potential c L b ≤ c 0 b := by
  have hupper : ∀ a, a ≤ N → potential c L a ≤ L :=
    fun a ha => potential_le_of_anchored_bound hL hdom hpath ha
  refine ⟨potential_nonneg c L b, hupper b hb, ?_, ?_⟩
  · cases b with
    | zero => simp only [potential_zero, hc0]; linarith
    | succ b => simpa using edge_le_potential c L (Nat.zero_lt_succ b)
  · cases b with
    | zero => simp [hc0]
    | succ b =>
        rw [potential]
        apply max_le (hc _ hb)
        apply Finset.sup'_le
        intro a _
        have ht := hupper a.val ((Nat.le_of_lt a.isLt).trans hb)
        have hd := hdom a.val (b + 1) a.isLt hb
        linarith

/-- A bound on all anchored paths is also necessary for a bound on the
potential: the recursion dominates the weight of every anchored path. -/
theorem AnchoredPath.le_potential {c : ℕ → ℕ → ℝ} {L : ℝ} {b : ℕ} {w : ℝ}
    (hp : AnchoredPath c L b w) : w ≤ potential c L b := by
  induction hp with
  | zero => simp
  | step hab hp ih =>
      have he := edge_le_potential c L hab
      linarith

/-- This is the finite combinatorial equivalence underlying the threshold.
The hypotheses do not assume the potential bounds or strip inequalities. -/
theorem anchored_bound_iff_potential_bound {c : ℕ → ℕ → ℝ} {L : ℝ} {N : ℕ}
    (hL : 0 ≤ L)
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b) :
    (∀ b w, b ≤ N → AnchoredPath c L b w → w ≤ L) ↔
      (∀ b, b ≤ N → potential c L b ≤ L) := by
  constructor
  · intro hp b hb
    exact potential_le_of_anchored_bound hL hdom hp hb
  · intro ht b w hb hp
    exact hp.le_potential.trans (ht b hb)

/-- The common strip follows pointwise from the two analytic oscillation
bounds. The arbitrary common baseline cancels out of bias differences. -/
theorem common_strip {X : Type*} {c : ℕ → ℕ → ℝ} {L : ℝ} {N : ℕ}
    (F : ℕ → X → ℝ) (baseline : X → ℝ)
    (hL : 0 ≤ L) (hc0 : c 0 0 = 0)
    (hc : ∀ b, b ≤ N → 0 ≤ c 0 b)
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hpath : ∀ b w, b ≤ N → AnchoredPath c L b w → w ≤ L)
    (hforward : ∀ a b x, a < b → b ≤ N →
      F b x - F a x ≤ 2 * max (c 0 a - c 0 b) 0)
    (hreverse : ∀ a b x, a < b → b ≤ N → F a x - F b x ≤ 2 * c a b)
    {a b : ℕ} (hab : a < b) (hb : b ≤ N) (x : X) :
    let U := fun b => baseline x + F b x + 2 * potential c L b
    U b - U a ≤ 2 * L ∧ U a - U b ≤ 2 * L := by
  dsimp only
  have ha := (Nat.le_of_lt hab).trans hb
  rcases potential_bounds hL hc0 hc hdom hpath ha with ⟨hta0, htaL, htaLo, htaC⟩
  rcases potential_bounds hL hc0 hc hdom hpath hb with ⟨htb0, htbL, htbLo, htbC⟩
  constructor
  · have hf := hforward a b x hab hb
    by_cases hcorder : c 0 a ≤ c 0 b
    · rw [max_eq_right (sub_nonpos.mpr hcorder)] at hf
      linarith
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hcorder))] at hf
      linarith
  · have hr := hreverse a b x hab hb
    have he := edge_le_potential c L hab
    linarith

/-- Every direct intervention, including either ordering and equal labels,
satisfies the common-strip constraint. -/
theorem all_direct_interventions {X : Type*} {c : ℕ → ℕ → ℝ} {L : ℝ} {N : ℕ}
    (F : ℕ → X → ℝ) (baseline : X → ℝ)
    (hL : 0 ≤ L) (hc0 : c 0 0 = 0)
    (hc : ∀ b, b ≤ N → 0 ≤ c 0 b)
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hpath : ∀ b w, b ≤ N → AnchoredPath c L b w → w ≤ L)
    (hforward : ∀ a b x, a < b → b ≤ N →
      F b x - F a x ≤ 2 * max (c 0 a - c 0 b) 0)
    (hreverse : ∀ a b x, a < b → b ≤ N → F a x - F b x ≤ 2 * c a b)
    {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (x : X) :
    (baseline x + F b x + 2 * potential c L b) -
      (baseline x + F a x + 2 * potential c L a) ≤ 2 * L := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (common_strip F baseline hL hc0 hc hdom hpath hforward hreverse hab hb x).1
  · subst b
    linarith
  · exact (common_strip F baseline hL hc0 hc hdom hpath hforward hreverse hba ha x).2

end Switching.PathCertificate
