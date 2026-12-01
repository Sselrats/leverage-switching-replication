import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact arithmetic behind the three-level example

The input intervals below correspond to v5.5 Example `ex:cycle` and its
Supplement S6.2 record. Their derivation from CIR integrals is NOT formalized here.
We prove the consequence for every triple of real numbers in those intervals;
there is no floating-point calculation in this proof.

The identification of `threshold` with the stochastic-control inactivity
threshold is likewise outside this module.
-/

namespace Switching.ThreeLevelExample

noncomputable section

/-- The three-level path expression, for the ordered levels 1, 3/2, 3. -/
def threshold (c01 c02 c12 : ℝ) : ℝ :=
  max (max c01 c02) ((2 / 3 : ℝ) * (c01 + c12))

/-- Explicit external numerical premises, written as exact rational bounds. -/
structure CostEnclosures (c01 c02 c12 : ℝ) : Prop where
  lower01 : (8432391963 / 10000000000 : ℝ) ≤ c01
  upper01 : c01 ≤ (8432391964 / 10000000000 : ℝ)
  lower02 : (8631674206 / 10000000000 : ℝ) ≤ c02
  upper02 : c02 ≤ (8631674207 / 10000000000 : ℝ)
  lower12 : (5370017684 / 10000000000 : ℝ) ≤ c12
  upper12 : c12 ≤ (5370017685 / 10000000000 : ℝ)

/-- The interval premises are jointly satisfiable, independently of any CIR claim. -/
theorem enclosures_nonempty :
    ∃ c01 c02 c12 : ℝ, CostEnclosures c01 c02 c12 := by
  refine ⟨8432391963 / 10000000000, 8631674206 / 10000000000,
    5370017684 / 10000000000, ?_⟩
  constructor <;> norm_num

/-- Every enclosed pair threshold is below the proposed cost 0.89. -/
theorem pairs_below_cost {c01 c02 c12 : ℝ} (h : CostEnclosures c01 c02 c12) :
    c01 < (89 / 100 : ℝ) ∧ c02 < (89 / 100 : ℝ) ∧ c12 < (89 / 100 : ℝ) := by
  constructor
  · linarith [h.upper01]
  constructor
  · linarith [h.upper02]
  · linarith [h.upper12]

/-- The full increasing path lies strictly above that cost. -/
theorem cost_below_full_path {c01 c02 c12 : ℝ} (h : CostEnclosures c01 c02 c12) :
    (89 / 100 : ℝ) < (2 / 3 : ℝ) * (c01 + c12) := by
  linarith [h.lower01, h.lower12]

/-- The non-pair path, rather than either anchor edge, attains this maximum. -/
theorem threshold_eq_full_path {c01 c02 c12 : ℝ} (h : CostEnclosures c01 c02 c12) :
    threshold c01 c02 c12 = (2 / 3 : ℝ) * (c01 + c12) := by
  apply max_eq_right
  apply max_le
  · exact le_of_lt (lt_trans (pairs_below_cost h).1 (cost_below_full_path h))
  · exact le_of_lt (lt_trans (pairs_below_cost h).2.1 (cost_below_full_path h))

/-- Exact outward enclosure for the path expression, conditional on input bounds. -/
theorem threshold_enclosure {c01 c02 c12 : ℝ} (h : CostEnclosures c01 c02 c12) :
    (9201606431 / 10000000000 : ℝ) ≤ threshold c01 c02 c12 ∧
    threshold c01 c02 c12 ≤ (9201606433 / 10000000000 : ℝ) := by
  rw [threshold_eq_full_path h]
  constructor
  · linarith [h.lower01, h.lower12]
  · linarith [h.upper01, h.upper12]

/-- A robust separation of all pair costs from the full-menu path expression. -/
theorem pair_menu_separation {c01 c02 c12 : ℝ} (h : CostEnclosures c01 c02 c12) :
    max (max c01 c02) c12 < (89 / 100 : ℝ) ∧
    (89 / 100 : ℝ) < threshold c01 c02 c12 := by
  constructor
  · exact max_lt (max_lt (pairs_below_cost h).1 (pairs_below_cost h).2.1)
      (pairs_below_cost h).2.2
  · rw [threshold_eq_full_path h]
    exact cost_below_full_path h

end

end Switching.ThreeLevelExample
