import ItoPort.FourLevelPairCosts
import ItoPort.FourLevelPathBounds

/-!
# The exact four-level counterexample to restricting path length to two

For the actual menu {1,5/4,11,111}, F=2 and eta=44973/40000, all six
Gamma pair integrals are certified independently. The maximum over every
anchored path of at most two edges is attained by 0→1→3. The full three-edge
path exceeds it by the manuscript's exact rational interval.
-/

noncomputable section
namespace ItoPort.FourLevelLengthCounterexample
open Switching PathCertificate Set FourLevelPathBounds FourLevelPairCosts

def level : ℕ → ℝ
  | 0 => 1
  | 1 => 5 / 4
  | 2 => 11
  | _ + 3 => 111

def costs (a b : ℕ) : ℝ := PairCost.gammaCost 2 (44973 / 40000) (level a) (level b)
def fullScore : ℝ := (costs 0 1 + costs 1 2 + costs 2 3) / 2
def shortScore : ℝ := (2 / 3 : ℝ) * (costs 0 1 + costs 1 3)

theorem short_bounds : 0 ≤ shortScore ∧
    (∀ a b : ℕ, a < b → b ≤ 3 → costs a b ≤ shortScore) ∧
    (∀ a b d : ℕ, a < b → b < d → d ≤ 3 →
      (2 / 3 : ℝ) * (costs a b + costs b d) ≤ shortScore) := by
  have h01 := c01_bounds
  have h02 := c02_bounds
  have h03 := c03_bounds
  have h12 := c12_bounds
  have h13 := c13_bounds
  have h23 := c23_bounds
  refine ⟨?_, ?_, ?_⟩
  · norm_num [shortScore, costs, level]
    linarith
  · intro a b hab hb
    have ha : a ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> norm_num at hab hb ⊢ <;>
      norm_num [shortScore, costs, level] <;> linarith
  · intro a b d hab hbd hd
    have ha : a ≤ 1 := by omega
    have hb : b ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases d <;>
      norm_num at hab hbd hd ⊢ <;> norm_num [shortScore, costs, level] <;> linarith

theorem shortThreshold_eq : shortThreshold costs = shortScore :=
  le_antisymm (shortThreshold_le short_bounds.1 short_bounds.2.1 short_bounds.2.2)
    (score013_le_shortThreshold costs)

/-- Both decimal endpoints are exact rationals, not floating-point approximations. -/
theorem full_minus_short_bounds :
    (6310522904274 / 100000000000000 : ℝ) ≤ fullScore - shortThreshold costs ∧
      fullScore - shortThreshold costs ≤ 6310522904275 / 100000000000000 := by
  rw [shortThreshold_eq]
  have h01 := c01_bounds
  have h12 := c12_bounds
  have h13 := c13_bounds
  have h23 := c23_bounds
  norm_num [fullScore, shortScore, costs, level]
  constructor <;> linarith

theorem full_gt_every_short : shortThreshold costs < fullScore := by
  linarith [full_minus_short_bounds.1]

/-- The three-edge path is an actual maximizer of the full finite-menu threshold. -/
theorem threshold_eq_fullScore : FiniteMenuThreshold.threshold costs 3 = fullScore := by
  apply le_antisymm _ (full_score_le_threshold costs)
  have hs : shortScore ≤ fullScore := by rw [← shortThreshold_eq]; exact full_gt_every_short.le
  exact FourLevelPathBounds.threshold_le (short_bounds.1.trans hs)
    (fun a b hab hb => (short_bounds.2.1 a b hab hb).trans hs)
    (fun a b d hab hbd hd => (short_bounds.2.2 a b d hab hbd hd).trans hs) le_rfl

/-- No anchored path with at most two edges attains the actual threshold. -/
theorem shorter_path_strictly_suboptimal {b k : ℕ} {s : ℝ}
    (hp : CostPath costs b k s) (hb : b ≤ 3) (hk : k ≤ 2) :
    2 * s / ((k : ℝ) + 1) < FiniteMenuThreshold.threshold costs 3 := by
  rw [threshold_eq_fullScore]
  have h := restricted_short_score_le short_bounds.1 short_bounds.2.1 short_bounds.2.2
    (SubmenuThreshold.costPath_restricted_full hp hb) hb hk
  exact h.trans_lt (by rw [← shortThreshold_eq]; exact full_gt_every_short)

end ItoPort.FourLevelLengthCounterexample
