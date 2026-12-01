import Switching.PathCycleReward
import Switching.ThreeLevelDuration

/-!
# A certified explicit three-level occupation-flow vector

The exact rational states and rewards from `ThreeLevelCycle` are inserted
into the actual normalized Green occupation and atomic switching vector.
The turning states are candidate thresholds, not assumed exact roots.
The resulting feasibility and objective statements concern the deterministic
measure-flow problem, with no stochastic realization or gain identification.
-/

noncomputable section
namespace Switching.ThreeLevelOccupation

open MeasureTheory Set
open scoped BigOperators

/-- The actual three holding levels in the manuscript's example. -/
def level : Fin 3 → ℝ := ![1, 3 / 2, 3]

def occupation : Fin 3 → Measure ℝ :=
  PathCycleOccupation.occupation 2 ThreeLevelCycle.entry ThreeLevelCycle.top

def switching : OccupationGap.Edge (Fin 3) → Measure ℝ :=
  PathCycleOccupation.switching (by decide : 0 < 2) 2 ThreeLevelCycle.entry ThreeLevelCycle.top

def reward : Fin 3 → ℝ → ℝ := fun i => GeneratorIdentity.reward (61 / 50) (level i)

def objective : ℝ := OccupationGap.objective occupation switching reward (89 / 100)

theorem entry_lt_top (i : Fin 2) : ThreeLevelCycle.entry < ThreeLevelCycle.top i := by
  fin_cases i
  · exact ThreeLevelCycle.state_order.2.1.trans ThreeLevelCycle.state_order.2.2
  · exact ThreeLevelCycle.state_order.2.1

theorem top_descending (i j : Fin 2) (hnext : i.val + 1 = j.val) :
    ThreeLevelCycle.top j < ThreeLevelCycle.top i := by
  have hi : i = 0 := Fin.ext (by have := j.isLt; omega)
  have hj : j = 1 := Fin.ext (by have := j.isLt; omega)
  subst i
  subst j
  exact ThreeLevelCycle.state_order.2.2

/-- The actual vector belongs to the normalized finite compact-balanced class. -/
theorem feasible : BalancedOccupation.Feasible 2 occupation switching :=
  PathCycleOccupation.feasible (by decide) ThreeLevelCycle.top (by norm_num)
    ThreeLevelCycle.state_order.1 entry_lt_top top_descending

theorem gammaFeasible : StationaryAnchor.GammaFeasible 2 occupation switching :=
  PathCycleOccupation.gammaFeasible (by decide) ThreeLevelCycle.top (by norm_num)
    ThreeLevelCycle.state_order.1 entry_lt_top top_descending

theorem occupation_sum : (∑ i, occupation i) = GammaMeasure.law 2 :=
  PathCycleOccupation.occupation_sum (by decide) ThreeLevelCycle.top (by norm_num)
    ThreeLevelCycle.state_order.1 entry_lt_top top_descending

theorem duration_eq :
    PathCycleOccupation.duration 2 ThreeLevelCycle.entry ThreeLevelCycle.top =
      ThreeLevelCycle.cycleDuration := by
  rw [PathCycleOccupation.duration_eq (by decide)]
  rfl

theorem occupation_zero : occupation 0 =
    (ENNReal.ofReal ThreeLevelCycle.cycleDuration)⁻¹ •
      GreenOccupationKernel.downwardMeasure 2 ThreeLevelCycle.entry ThreeLevelCycle.firstTop := by
  change (ENNReal.ofReal (PathCycleOccupation.duration 2 ThreeLevelCycle.entry ThreeLevelCycle.top))⁻¹ •
    GreenOccupationKernel.downwardMeasure 2 ThreeLevelCycle.entry ThreeLevelCycle.firstTop = _
  rw [duration_eq]

theorem occupation_one : occupation 1 =
    (ENNReal.ofReal ThreeLevelCycle.cycleDuration)⁻¹ •
      GreenOccupationKernel.upwardMeasure 2 ThreeLevelCycle.secondTop ThreeLevelCycle.firstTop := by
  change (ENNReal.ofReal (PathCycleOccupation.duration 2 ThreeLevelCycle.entry ThreeLevelCycle.top))⁻¹ •
    GreenOccupationKernel.upwardMeasure 2 ThreeLevelCycle.secondTop ThreeLevelCycle.firstTop = _
  rw [duration_eq]

theorem occupation_two : occupation 2 =
    (ENNReal.ofReal ThreeLevelCycle.cycleDuration)⁻¹ •
      GreenOccupationKernel.upwardMeasure 2 ThreeLevelCycle.entry ThreeLevelCycle.secondTop := by
  change (ENNReal.ofReal (PathCycleOccupation.duration 2 ThreeLevelCycle.entry ThreeLevelCycle.top))⁻¹ •
    GreenOccupationKernel.upwardMeasure 2 ThreeLevelCycle.entry ThreeLevelCycle.secondTop = _
  rw [duration_eq]

theorem switching_mass : (∑ e, (switching e).real univ) = 3 / ThreeLevelCycle.cycleDuration := by
  have h := PathCycleOccupation.switching_mass (by decide) ThreeLevelCycle.top (by norm_num : (1 : ℝ) < 2)
    ThreeLevelCycle.state_order.1 entry_lt_top
  rw [duration_eq] at h
  norm_num at h
  exact h

theorem left_eq : (fun i : Fin 2 => level i.castSucc) = ThreeLevelCycle.left := by
  funext i
  fin_cases i <;> rfl

theorem right_eq : (fun i : Fin 2 => level i.succ) = ThreeLevelCycle.right := by
  funext i
  fin_cases i <;> rfl

theorem anchor_meanReward : PairCost.meanReward (61 / 50) (level 0) = 18 / 25 := by
  norm_num [PairCost.meanReward, level]

/-- The anchor is the best permanent holding among these three labels. -/
theorem meanReward_le_anchor (i : Fin 3) : PairCost.meanReward (61 / 50) (level i) ≤ 18 / 25 := by
  fin_cases i <;> norm_num [PairCost.meanReward, level]

/-- The original integral objective is identified with the already certified
ratio of actual analytic integrals. -/
theorem objective_eq : objective = 18 / 25 +
    ThreeLevelCycle.cycleNumerator / ThreeLevelCycle.cycleDuration := by
  have h := PathCycleReward.objective_eq (by decide) ThreeLevelCycle.top
    (by norm_num : (1 : ℝ) < 2) ThreeLevelCycle.state_order.1 entry_lt_top top_descending
    (61 / 50) (89 / 100) level
  change objective = _ at h
  rw [anchor_meanReward, left_eq, right_eq, duration_eq] at h
  exact h

theorem excess_eq_ratio : objective - 18 / 25 =
    ThreeLevelCycle.cycleNumerator / ThreeLevelCycle.cycleDuration := by
  rw [objective_eq]
  ring

/-- The numerical enclosure now bounds an actual feasible measure objective,
not only a standalone cycle expression. -/
theorem excess_enclosure :
    (1789780378448029607 / 10 ^ 23 : ℝ) ≤ objective - 18 / 25 ∧
      objective - 18 / 25 ≤ 1789780378448029608 / 10 ^ 23 := by
  rw [excess_eq_ratio]
  exact ThreeLevelDuration.ratio_enclosure

/-- The strict printed lower endpoint is also retained after the exact bridge. -/
theorem excess_gt_printed_lower :
    (1789780378448029607 / 10 ^ 23 : ℝ) < objective - 18 / 25 := by
  rw [excess_eq_ratio]
  exact ThreeLevelDuration.ratio_gt_printed_lower

theorem objective_enclosure :
    (18 / 25 + 1789780378448029607 / 10 ^ 23 : ℝ) < objective ∧
      objective ≤ 18 / 25 + 1789780378448029608 / 10 ^ 23 := by
  constructor
  · linarith [excess_gt_printed_lower]
  · linarith [excess_enclosure.2]

theorem strict_improvement : (18 / 25 : ℝ) < objective := by
  have h := ThreeLevelCycle.ratio_pos
  rw [objective_eq]
  linarith

/-- The same explicit feasible vector strictly exceeds each of the three
permanent-holding Gamma mean rewards. -/
theorem objective_gt_permanent (i : Fin 3) :
    PairCost.meanReward (61 / 50) (level i) < objective :=
  (meanReward_le_anchor i).trans_lt strict_improvement

end Switching.ThreeLevelOccupation
end
