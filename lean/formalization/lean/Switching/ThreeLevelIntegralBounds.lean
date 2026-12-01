import Switching.PathCycle
import Switching.ThreeLevelExample
import Switching.ThetaTaylor
import Switching.SigmaQuadrature

/-!
# The actual three-level menu and its finite-path expression

This module connects the three-level path expression to the actual finite
enumeration of Gamma pair costs. Numerical bounds added here are proved
from integrals rather than supplied by `ThreeLevelExample.CostEnclosures`.
The interpretation as stochastic policy gains remains a separate question.
-/

noncomputable section

namespace Switching.ThreeLevelIntegralBounds

open PathCertificate FiniteMenuThreshold

/-- Rational polynomial data give bounds on the actual shape-two pair integral. -/
theorem gammaCost_bounds_from_polynomial {N : ℕ} {eta i j a b : ℝ}
    (hij : i < j) (hm : eta < (i + j) / 2) (ha : 0 ≤ a) (hab : a ≤ b)
    (hratio : 2 * a / ((N : ℝ) + 1) ≤ 1 / 2)
    (hleft : ThetaPolynomial.poly N a + 2 * ThetaPolynomial.term N a ≤
      ((i + j) / 2) / ((i + j) / 2 - eta))
    (hright : ((i + j) / 2) / ((i + j) / 2 - eta) ≤ ThetaPolynomial.poly N b) :
    (j - i) * (((i + j) / 2) * a - ((i + j) / 2 - eta) *
      (ThetaPolynomial.primitive N a + 2 * ThetaPolynomial.primitiveTerm N a)) ≤
        2 * PairCost.gammaCost 2 eta i j ∧
    2 * PairCost.gammaCost 2 eta i j ≤ (j - i) *
      (((i + j) / 2) * a - ((i + j) / 2 - eta) * ThetaPolynomial.primitive N a +
        ((i + j) / 2 - ((i + j) / 2 - eta) * ThetaPolynomial.poly N a) * (b - a)) :=
  SigmaQuadrature.twice_gammaCost_bounds (by norm_num) hij hm ha hab
    ((ThetaTaylor.theta_le_poly_add N ha hratio).trans hleft)
    (hright.trans (ThetaTaylor.theta_poly_le N (ha.trans hab)))
    (ThetaTaylor.primitive_le_integral_theta N ha)
    (ThetaTaylor.integral_theta_le_primitive_add N ha hratio)
    (ThetaTaylor.theta_poly_le N ha)

private theorem path_cases {c : ℕ → ℕ → ℝ} {b k : ℕ} {s : ℝ}
    (hp : CostPath c b k s) : b ≤ 2 →
      (b = 0 ∧ k = 0 ∧ s = 0) ∨
      (b = 1 ∧ k = 1 ∧ s = c 0 1) ∨
      (b = 2 ∧ k = 1 ∧ s = c 0 2) ∨
      (b = 2 ∧ k = 2 ∧ s = c 0 1 + c 1 2) := by
  induction hp with
  | zero => exact fun _ => Or.inl ⟨rfl, rfl, rfl⟩
  | @step a b k s hab hp ih =>
    intro hb
    rcases ih (by omega) with ⟨ha, hk, hs⟩ | ⟨ha, hk, hs⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
    · subst a
      subst k
      subst s
      have hb' : b = 1 ∨ b = 2 := by omega
      rcases hb' with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl, by simp⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp⟩))
    · subst a
      subst k
      subst s
      have hb' : b = 2 := by omega
      subst b
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · omega
    · omega

/-- The four genuine path records are the empty path and the three displayed expressions. -/
theorem threshold_three (c : ℕ → ℕ → ℝ) (hc01 : 0 ≤ c 0 1) :
    threshold c 2 = ThreeLevelExample.threshold (c 0 1) (c 0 2) (c 1 2) := by
  have h01 : CostPath c 1 1 (c 0 1) := by
    simpa using CostPath.step (c := c) (by omega : 0 < 1) CostPath.zero
  have h02 : CostPath c 2 1 (c 0 2) := by
    simpa using CostPath.step (c := c) (by omega : 0 < 2) CostPath.zero
  have h012 : CostPath c 2 2 (c 0 1 + c 1 2) := CostPath.step (by omega) h01
  have h01le : c 0 1 ≤ threshold c 2 := by
    have h := score_le_threshold (by omega : 1 ≤ 2) h01
    norm_num at h
    linarith
  have h02le : c 0 2 ≤ threshold c 2 := by
    have h := score_le_threshold (by omega : 2 ≤ 2) h02
    norm_num at h
    linarith
  have h012le : (2 / 3 : ℝ) * (c 0 1 + c 1 2) ≤ threshold c 2 := by
    have h := score_le_threshold (by omega : 2 ≤ 2) h012
    norm_num at h
    linarith
  apply le_antisymm _ (max_le (max_le h01le h02le) h012le)
  apply threshold_le_iff.mpr
  intro b k s hb hp
  have ha : c 0 1 ≤ ThreeLevelExample.threshold (c 0 1) (c 0 2) (c 1 2) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hb' : c 0 2 ≤ ThreeLevelExample.threshold (c 0 1) (c 0 2) (c 1 2) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hc : (2 / 3 : ℝ) * (c 0 1 + c 1 2) ≤
      ThreeLevelExample.threshold (c 0 1) (c 0 2) (c 1 2) := le_max_right _ _
  dsimp [ThreeLevelExample.threshold] at ha hb' hc
  rcases path_cases hp hb with ⟨_, hk, hs⟩ | ⟨_, hk, hs⟩ | ⟨_, hk, hs⟩ | ⟨_, hk, hs⟩ <;>
    rw [hk, hs] <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_add, one_mul] <;>
    linarith only [hc01, ha, hb', hc]

def level : ℕ → ℝ
  | 0 => 1
  | 1 => 3 / 2
  | _ + 2 => 3

def c01 : ℝ := PairCost.gammaCost 2 (61 / 50) 1 (3 / 2)
def c02 : ℝ := PairCost.gammaCost 2 (61 / 50) 1 3
def c12 : ℝ := PairCost.gammaCost 2 (61 / 50) (3 / 2) 3

theorem level_order : ∀ a b, a < b → b ≤ 2 → level a < level b := by
  intro a b hab hb
  interval_cases b <;> interval_cases a <;> norm_num [level] at *

theorem premium_condition : (61 / 50 : ℝ) < (level 0 + level 1) / 2 := by
  norm_num [level]

/-- The abstract three-expression maximum is exactly the actual menu's path threshold. -/
theorem gammaThreshold_eq : gammaThreshold 2 (61 / 50) level 2 =
    ThreeLevelExample.threshold c01 c02 c12 := by
  apply threshold_three
  exact (PairCost.cost_pos (CIRRatio.gammaNormalization_pos (by norm_num : (0 : ℝ) < 2))
    (by norm_num) (by norm_num : (0 : ℝ) < 61 / 50)
    (by norm_num [level] : level 0 < level 1) premium_condition).le

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Coarse rational bounds proved from the actual integral, with 13 Taylor terms. -/
theorem c01_bounds : (84 / 100 : ℝ) < c01 ∧ c01 < 85 / 100 := by
  have h := gammaCost_bounds_from_polynomial (N := 13) (eta := 61 / 50)
    (i := 1) (j := 3 / 2) (a := 17 / 5) (b := 7 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial] at h
  unfold c01
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Five terms suffice for a coarse enclosure of the outer pair integral. -/
theorem c02_bounds : (85 / 100 : ℝ) < c02 ∧ c02 < 88 / 100 := by
  have h := gammaCost_bounds_from_polynomial (N := 5) (eta := 61 / 50)
    (i := 1) (j := 3) (a := 11 / 10) (b := 6 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial] at h
  unfold c02
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Six terms suffice for the remaining pair integral. -/
theorem c12_bounds : (53 / 100 : ℝ) < c12 ∧ c12 < 54 / 100 := by
  have h := gammaCost_bounds_from_polynomial (N := 6) (eta := 61 / 50)
    (i := 3 / 2) (j := 3) (a := 19 / 20) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [ThetaPolynomial.poly, ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial])
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm, ThetaPolynomial.poly,
    ThetaPolynomial.term, Finset.sum_range_succ, Nat.factorial] at h
  unfold c12
  constructor <;> linarith [h.1, h.2]

/-- The numerical separation no longer assumes externally computed cost boxes. -/
theorem actual_pair_path_separation :
    max (max c01 c02) c12 < (89 / 100 : ℝ) ∧
      (89 / 100 : ℝ) < gammaThreshold 2 (61 / 50) level 2 := by
  constructor
  · apply max_lt (max_lt ?_ ?_) ?_
    · linarith [c01_bounds.2]
    · linarith [c02_bounds.2]
    · linarith [c12_bounds.2]
  · rw [gammaThreshold_eq]
    have hl : (89 / 100 : ℝ) < (2 / 3 : ℝ) * (c01 + c12) := by
      linarith [c01_bounds.1, c12_bounds.1]
    exact hl.trans_le (le_max_right _ _)

theorem gammaThreshold_eq_full_path :
    gammaThreshold 2 (61 / 50) level 2 = (2 / 3 : ℝ) * (c01 + c12) := by
  rw [gammaThreshold_eq]
  apply max_eq_right
  apply max_le
  · linarith [c01_bounds.2, c01_bounds.1, c12_bounds.1]
  · linarith [c02_bounds.2, c01_bounds.1, c12_bounds.1]

end Switching.ThreeLevelIntegralBounds
