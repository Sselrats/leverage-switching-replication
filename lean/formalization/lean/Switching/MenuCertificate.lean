import Switching.PathCertificate
import Switching.SizeBound

/-!
# Connecting the size bound to the common-strip certificate

This module connects the two path representations. The hypotheses are on the
actual indexed edge costs: first edges satisfy `c 0 b ≤ C`, and later edges
satisfy `2 * c a b ≤ W`. It constructs the weighted-list representation and
uses the proved size bound to discharge the path-bound premise of the
common-strip theorem. CIR generator verification and the analytic origin of
the edge/oscillation estimates remain outside this module.
-/

namespace Switching.MenuCertificate

open PathCertificate

/-- Every nonempty indexed path has the weighted-list representation used in
the size bound. The empty path is kept explicit. -/
theorem costPath_representation {c : ℕ → ℕ → ℝ} {N : ℕ} {C W : ℝ}
    (hfirst : ∀ b, 0 < b → b ≤ N → c 0 b ≤ C)
    (hlater : ∀ a b, 0 < a → a < b → b ≤ N → 2 * c a b ≤ W)
    {b k : ℕ} {s : ℝ} (hp : CostPath c b k s) :
    b ≤ N → (b = 0 ∧ k = 0 ∧ s = 0) ∨
      ∃ p : SizeBound.WeightedPath,
        p.edgeCount = k ∧ p.first + p.later.sum = 2 * s ∧
        p.first ≤ 2 * C ∧ ∀ x ∈ p.later, x ≤ W := by
  induction hp with
  | zero => exact fun _ => Or.inl ⟨rfl, rfl, rfl⟩
  | @step a b k s hab hp ih =>
      intro hb
      rcases ih ((Nat.le_of_lt hab).trans hb) with ⟨ha, hk, hs⟩ | ⟨p, hk, hs, hf, ht⟩
      · subst a
        subst k
        subst s
        right
        refine ⟨⟨2 * c 0 b, []⟩, ?_, ?_, ?_, ?_⟩
        · rfl
        · simp
        · exact mul_le_mul_of_nonneg_left (hfirst b hab hb) (by norm_num)
        · simp
      · right
        let q : SizeBound.WeightedPath := ⟨p.first, p.later ++ [2 * c a b]⟩
        have ha : 0 < a := by
          have hpos := SizeBound.edgeCount_pos p
          have hlen := hp.length_le_end
          omega
        refine ⟨q, ?_, ?_, hf, ?_⟩
        · dsimp [q, SizeBound.WeightedPath.edgeCount] at hk ⊢
          simp only [List.length_append, List.length_singleton]
          omega
        · dsimp [q]
          simp only [List.sum_append, List.sum_singleton]
          linarith
        · intro x hx
          change x ∈ p.later ++ [2 * c a b] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact ht x hx
          · have heq : x = 2 * c a b := by simpa using hx
            rw [heq]
            exact hlater a b ha hab hb

/-- The numerical size bound controls every indexed increasing path. -/
theorem normalized_bound_of_sizeBound {c : ℕ → ℕ → ℝ} {N : ℕ} {C W L : ℝ}
    (hL : 0 ≤ L)
    (hfirst : ∀ b, 0 < b → b ≤ N → c 0 b ≤ C)
    (hlater : ∀ a b, 0 < a → a < b → b ≤ N → 2 * c a b ≤ W)
    (hcost : SizeBound.sizeBound N C W ≤ 2 * L) :
    ∀ b k s, b ≤ N → CostPath c b k s →
      2 * s ≤ ((k : ℝ) + 1) * (2 * L) := by
  intro b k s hb hp
  rcases costPath_representation hfirst hlater hp hb with ⟨_, hk, hs⟩ |
    ⟨p, hk, hs, hf, ht⟩
  · subst k
    subst s
    simp only [Nat.cast_zero, zero_add, mul_zero, one_mul]
    linarith
  · have hlen : p.edgeCount ≤ N := by
      rw [hk]
      exact hp.length_le_end.trans hb
    have hscore := (SizeBound.score_le_sizeBound p N C W hlen hf ht).trans hcost
    unfold SizeBound.WeightedPath.score at hscore
    rw [hk, hs] at hscore
    have hd : 0 < (k : ℝ) + 1 := by positivity
    have h := (div_le_iff₀ hd).mp hscore
    nlinarith

/-- The derived average-path bound supplies the anchored potential bound. -/
theorem anchored_bound_of_sizeBound {c : ℕ → ℕ → ℝ} {N : ℕ} {C W L : ℝ}
    (hL : 0 ≤ L)
    (hfirst : ∀ b, 0 < b → b ≤ N → c 0 b ≤ C)
    (hlater : ∀ a b, 0 < a → a < b → b ≤ N → 2 * c a b ≤ W)
    (hcost : SizeBound.sizeBound N C W ≤ 2 * L) :
    ∀ b w, b ≤ N → AnchoredPath c L b w → w ≤ L :=
  normalized_path_bound_iff.mp (normalized_bound_of_sizeBound hL hfirst hlater hcost)

/-- A concrete sufficient cost for the common strip, with the path-bound
premise discharged by the size-bound theorem. This is still an algebraic
certificate, not the stochastic-control verification theorem. -/
theorem all_direct_interventions_of_sizeBound
    {X : Type*} {c : ℕ → ℕ → ℝ} {N : ℕ} {C W L : ℝ}
    (F : ℕ → X → ℝ) (baseline : X → ℝ)
    (hL : 0 ≤ L) (hc0 : c 0 0 = 0)
    (hc : ∀ b, b ≤ N → 0 ≤ c 0 b)
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hfirst : ∀ b, 0 < b → b ≤ N → c 0 b ≤ C)
    (hlater : ∀ a b, 0 < a → a < b → b ≤ N → 2 * c a b ≤ W)
    (hcost : SizeBound.sizeBound N C W ≤ 2 * L)
    (hforward : ∀ a b x, a < b → b ≤ N →
      F b x - F a x ≤ 2 * max (c 0 a - c 0 b) 0)
    (hreverse : ∀ a b x, a < b → b ≤ N → F a x - F b x ≤ 2 * c a b)
    {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (x : X) :
    (baseline x + F b x + 2 * potential c L b) -
      (baseline x + F a x + 2 * potential c L a) ≤ 2 * L := by
  exact all_direct_interventions F baseline hL hc0 hc hdom
    (anchored_bound_of_sizeBound hL hfirst hlater hcost) hforward hreverse ha hb x

end Switching.MenuCertificate
