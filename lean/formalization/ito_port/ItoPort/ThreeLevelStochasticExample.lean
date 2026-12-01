import ItoPort.PathCycleControl
import ItoPort.ActualCIRControl
import ItoPort.PairControl
import ItoPort.ActualSubmenuIndispensable
import Switching.ThreeLevelOccupation
import Switching.ThreeLevelCertifiedNumerics

/-!
# The three-level counterexample as actual stochastic control

For F=2, eta=61/50 and cost=89/100, the explicit rational entry and turning
states define an actual admissible threshold cycle. Its expected finite-time
payoff divided by deterministic time converges to the certified integral
objective. The turning states are candidates, not assumed exact crossings.
Every prescribed initial label is handled by a charged time-zero transfer.

All three pairs are inactive, whereas this actual cycle improves on every
permanent holding. The four actual control menus containing level one then
violate the submodular inequality. No renewal, mean-cycle, gain-identification,
or finite-expected-count assumption is supplied to these conclusions.
-/

noncomputable section
namespace ItoPort.ThreeLevelStochasticExample

open Switching MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx

/-- The actual aligned cycle on the repaired Brownian driver in the original filtration. -/
def alignedPolicy : CIRSwitchingControl.Policy (μ := μ) 𝓕
    (PathCyclePolicy.phase 2 (PathCyclePolicy.initialOffset ThreeLevelCycle.entry x)) :=
  PathCycleControl.actualPolicy (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    2 x (by norm_num) hx (by decide) ThreeLevelCycle.entry ThreeLevelCycle.top
    ThreeLevelOccupation.entry_lt_top ThreeLevelOccupation.top_descending

/-- Initialization includes its actual switching charge; the policy then uses the
fixed entry 1/10000 and fixed upper states 3455291/1000000 and 497477/500000. -/
def policy (initial : Fin 3) : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial :=
  PolicyInitializationGain.transfer (alignedPolicy hBF hcont hnull x hx) initial

/-- Actual switch counts have finite expectations, and the expected deterministic-time
payoff converges to the certified objective, for every initial label. -/
theorem policy_statistics (initial : Fin 3) :
    (∀ T : ℝ≥0, Integrable (fun ω =>
      (SwitchingCount.count (policy hBF hcont hnull x hx initial).times T ω : ℝ)) μ) ∧
    Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S ThreeLevelOccupation.level
      (fun _ => 0) (61 / 50) (89 / 100) (by norm_num)
      (policy hBF hcont hnull x hx initial) t.toNNReal / (t : EReal))
      atTop (𝓝 (ThreeLevelOccupation.objective : EReal)) ∧
    CIRSwitchingControl.gain S ThreeLevelOccupation.level (fun _ => 0)
      (61 / 50) (89 / 100) (by norm_num) (policy hBF hcont hnull x hx initial) =
        (ThreeLevelOccupation.objective : EReal) := by
  have h := PathCycleControl.count_integrable_and_gain
    (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    2 x (by norm_num) hx (by decide) ThreeLevelCycle.top ThreeLevelCycle.state_order.1
    ThreeLevelOccupation.entry_lt_top ThreeLevelOccupation.top_descending
    (61 / 50) (89 / 100) ThreeLevelOccupation.level (by norm_num)
  refine ⟨fun T => (PolicyInitializationGain.transfer_count_integrable_iff
    (alignedPolicy hBF hcont hnull x hx) initial T).2 (h.1 T), ?_, ?_⟩
  · exact PolicyInitializationGain.average_transfer_tendsto S ThreeLevelOccupation.level
      (fun _ => 0) (61 / 50) (89 / 100) (by norm_num)
      (alignedPolicy hBF hcont hnull x hx) initial h.2.1
  · exact (PolicyInitializationGain.gain_transfer S ThreeLevelOccupation.level
      (fun _ => 0) (61 / 50) (89 / 100) (by norm_num)
      (alignedPolicy hBF hcont hnull x hx) initial).trans h.2.2

/-- The actual stochastic gain equals the explicit ratio of certified analytic integrals. -/
theorem policy_gain (initial : Fin 3) :
    CIRSwitchingControl.gain S ThreeLevelOccupation.level (fun _ => 0)
      (61 / 50) (89 / 100) (by norm_num) (policy hBF hcont hnull x hx initial) =
        ((18 / 25 + ThreeLevelCycle.cycleNumerator / ThreeLevelCycle.cycleDuration : ℝ) : EReal) := by
  rw [(policy_statistics hBF hcont hnull x hx initial).2.2,
    ThreeLevelOccupation.objective_eq]

/-- Both printed endpoints enclose the actual policy gain. The lower endpoint is strict. -/
theorem policy_gain_enclosure (initial : Fin 3) :
    ((18 / 25 + 1789780378448029607 / 10 ^ 23 : ℝ) : EReal) <
      CIRSwitchingControl.gain S ThreeLevelOccupation.level (fun _ => 0)
        (61 / 50) (89 / 100) (by norm_num) (policy hBF hcont hnull x hx initial) ∧
    CIRSwitchingControl.gain S ThreeLevelOccupation.level (fun _ => 0)
        (61 / 50) (89 / 100) (by norm_num) (policy hBF hcont hnull x hx initial) ≤
      ((18 / 25 + 1789780378448029608 / 10 ^ 23 : ℝ) : EReal) := by
  rw [(policy_statistics hBF hcont hnull x hx initial).2.2]
  exact ⟨EReal.coe_lt_coe_iff.mpr ThreeLevelOccupation.objective_enclosure.1,
    EReal.coe_le_coe_iff.mpr ThreeLevelOccupation.objective_enclosure.2⟩

/-- The manuscript's shorter strict gain bound, now for the actual policy. -/
theorem policy_gain_gt_printed (initial : Fin 3) :
    ((18 / 25 + 17897 / 10 ^ 9 : ℝ) : EReal) <
      CIRSwitchingControl.gain S ThreeLevelOccupation.level (fun _ => 0)
        (61 / 50) (89 / 100) (by norm_num) (policy hBF hcont hnull x hx initial) := by
  apply lt_trans ?_ (policy_gain_enclosure hBF hcont hnull x hx initial).1
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- The full admissible-control value exceeds its best permanent holding. -/
theorem full_value_gt_anchor (initial : Fin 3) :
    ((18 / 25 : ℝ) : EReal) < CIRSwitchingControl.value S ThreeLevelOccupation.level
      (fun _ => 0) (61 / 50) (89 / 100) (by norm_num) 𝓕 initial := by
  have h := CIRSwitchingControl.gain_le_value S ThreeLevelOccupation.level
    (fun _ => 0) (61 / 50) (89 / 100) (by norm_num) (policy hBF hcont hnull x hx initial)
  rw [(policy_statistics hBF hcont hnull x hx initial).2.2] at h
  exact (EReal.coe_lt_coe_iff.mpr ThreeLevelOccupation.strict_improvement).trans_le h

/-- Actual pair inactivity follows from the three actual pair-cost thresholds. -/
theorem pairs_inactive_of_cost_ge {cost : ℝ} (hc : 0 < cost)
    (h01 : ThreeLevelIntegralBounds.c01 ≤ cost)
    (h02 : ThreeLevelIntegralBounds.c02 ≤ cost)
    (h12 : ThreeLevelIntegralBounds.c12 ≤ cost) (initial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels 1 (3 / 2)) (fun _ => 0)
      (61 / 50) cost hc.le 𝓕 initial = ((18 / 25 : ℝ) : EReal) ∧
    CIRSwitchingControl.value S (PairBandValue.levels 1 3) (fun _ => 0)
      (61 / 50) cost hc.le 𝓕 initial = ((18 / 25 : ℝ) : EReal) ∧
    CIRSwitchingControl.value S (PairBandValue.levels (3 / 2) 3) (fun _ => 0)
      (61 / 50) cost hc.le 𝓕 initial = ((141 / 200 : ℝ) : EReal) := by
  have hp (i j : ℝ) (hij : i < j) (hm : (61 / 50 : ℝ) < (i + j) / 2)
      (hpair : PairCost.gammaCost 2 (61 / 50) i j ≤ cost) :=
    PairControl.value_eq_bestHolding_of_inactive
      (ActualCIRControl.driver_filtered hBF hcont hnull)
      (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
      2 x (by norm_num) hx (by norm_num) hij hm hc hpair initial
  refine ⟨?_, ?_, ?_⟩
  · convert hp 1 (3 / 2) (by norm_num) (by norm_num) h01 using 1 <;>
      norm_num [PairCost.meanReward, ActualCIRControl.solution]
  · convert hp 1 3 (by norm_num) (by norm_num) h02 using 1 <;>
      norm_num [PairCost.meanReward, ActualCIRControl.solution]
  · convert hp (3 / 2) 3 (by norm_num) (by norm_num) h12 using 1 <;>
      norm_num [PairCost.meanReward, ActualCIRControl.solution]

/-- All three actual two-level control problems are inactive at cost 89/100,
including arbitrary prescribed initial labels. -/
theorem pairs_inactive (initial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels 1 (3 / 2)) (fun _ => 0)
      (61 / 50) (89 / 100) (by norm_num) 𝓕 initial = ((18 / 25 : ℝ) : EReal) ∧
    CIRSwitchingControl.value S (PairBandValue.levels 1 3) (fun _ => 0)
      (61 / 50) (89 / 100) (by norm_num) 𝓕 initial = ((18 / 25 : ℝ) : EReal) ∧
    CIRSwitchingControl.value S (PairBandValue.levels (3 / 2) 3) (fun _ => 0)
      (61 / 50) (89 / 100) (by norm_num) 𝓕 initial = ((141 / 200 : ℝ) : EReal) :=
  pairs_inactive_of_cost_ge hBF hcont hnull x hx (by norm_num)
    (by linarith [ThreeLevelCertifiedNumerics.c01_bounds_precise.2])
    (by linarith [ThreeLevelCertifiedNumerics.c02_bounds_precise.2])
    (by linarith [ThreeLevelCertifiedNumerics.c12_bounds_precise.2]) initial

/-- The full menu is active below its actual finite-path threshold. -/
theorem full_active_below_threshold {cost : ℝ} (hc : 0 < cost)
    (hbelow : cost < (2 / 3 : ℝ) *
      (ThreeLevelIntegralBounds.c01 + ThreeLevelIntegralBounds.c12)) (initial : Fin 3) :
    ((18 / 25 : ℝ) : EReal) < CIRSwitchingControl.value S ThreeLevelOccupation.level
      (fun _ => 0) (61 / 50) cost hc.le 𝓕 initial := by
  have hl : (fun i : Fin 3 => ThreeLevelIntegralBounds.level i) =
      ThreeLevelOccupation.level := by
    funext i
    fin_cases i <;> rfl
  have ht : cost < FiniteMenuThreshold.gammaThreshold 2 (61 / 50)
      ThreeLevelIntegralBounds.level 2 := by
    rwa [ThreeLevelIntegralBounds.gammaThreshold_eq_full_path]
  have h := ThresholdControlLower.anchor_lt_value_of_below
    (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    2 x (by norm_num) hx (by norm_num) ThreeLevelIntegralBounds.level_order
    ThreeLevelIntegralBounds.premium_condition hc ht initial
  change ((PairCost.meanReward (61 / 50) (ThreeLevelIntegralBounds.level 0) : ℝ) : EReal) <
    CIRSwitchingControl.value S (fun i : Fin 3 => ThreeLevelIntegralBounds.level i)
      (fun _ => 0) (61 / 50) cost hc.le 𝓕 initial at h
  rw [hl] at h
  simpa only [ThreeLevelIntegralBounds.level, PairCost.meanReward, show
    (61 / 50 * 1 - 1 ^ 2 / 2 : ℝ) = 18 / 25 by norm_num] using h

/-- The manuscript's entire actual-cost interval has inactive pairs and an
active three-level menu. The max and the threshold are actual Gamma integrals. -/
theorem all_pairs_inactive_full_active {cost : ℝ}
    (hlo : max (max ThreeLevelIntegralBounds.c01 ThreeLevelIntegralBounds.c02)
      ThreeLevelIntegralBounds.c12 ≤ cost)
    (hhi : cost < (2 / 3 : ℝ) *
      (ThreeLevelIntegralBounds.c01 + ThreeLevelIntegralBounds.c12)) :
    ∃ hc : 0 < cost,
      (∀ initial : Fin 2,
        CIRSwitchingControl.value S (PairBandValue.levels 1 (3 / 2)) (fun _ => 0)
          (61 / 50) cost hc.le 𝓕 initial = ((18 / 25 : ℝ) : EReal) ∧
        CIRSwitchingControl.value S (PairBandValue.levels 1 3) (fun _ => 0)
          (61 / 50) cost hc.le 𝓕 initial = ((18 / 25 : ℝ) : EReal) ∧
        CIRSwitchingControl.value S (PairBandValue.levels (3 / 2) 3) (fun _ => 0)
          (61 / 50) cost hc.le 𝓕 initial = ((141 / 200 : ℝ) : EReal)) ∧
      ∀ initial : Fin 3,
        ((18 / 25 : ℝ) : EReal) < CIRSwitchingControl.value S ThreeLevelOccupation.level
          (fun _ => 0) (61 / 50) cost hc.le 𝓕 initial := by
  have h01 : ThreeLevelIntegralBounds.c01 ≤ cost :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hlo)
  have h02 : ThreeLevelIntegralBounds.c02 ≤ cost :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlo)
  have h12 : ThreeLevelIntegralBounds.c12 ≤ cost := (le_max_right _ _).trans hlo
  have hc : 0 < cost := by linarith [ThreeLevelCertifiedNumerics.c01_bounds_precise.1]
  exact ⟨hc, pairs_inactive_of_cost_ge hBF hcont hnull x hx hc h01 h02 h12,
    full_active_below_threshold hBF hcont hnull x hx hc hhi⟩

/-- The actual menu value for each subset of the two optional levels, with
level one retained. Index 0 denotes 3/2, index 1 denotes 3; all four branches
are actual control suprema, including the singleton branch. -/
def anchoredValue (A : Finset (Fin 2)) : EReal :=
  if (0 : Fin 2) ∈ A then
    if (1 : Fin 2) ∈ A then
      CIRSwitchingControl.value S ThreeLevelOccupation.level (fun _ => 0)
        (61 / 50) (89 / 100) (by norm_num) 𝓕 0
    else CIRSwitchingControl.value S (PairBandValue.levels 1 (3 / 2)) (fun _ => 0)
        (61 / 50) (89 / 100) (by norm_num) 𝓕 0
  else if (1 : Fin 2) ∈ A then
    CIRSwitchingControl.value S (PairBandValue.levels 1 3) (fun _ => 0)
      (61 / 50) (89 / 100) (by norm_num) 𝓕 0
  else CIRSwitchingControl.value S (fun _ : Fin 1 => 1) (fun _ => 0)
      (61 / 50) (89 / 100) (by norm_num) 𝓕 0

theorem anchoredValue_empty : anchoredValue hBF hcont hnull x hx ∅ = ((18 / 25 : ℝ) : EReal) := by
  simp only [anchoredValue, Finset.notMem_empty, ↓reduceIte]
  rw [ActualSubmenuIndispensable.singleton_value]
  norm_num

theorem anchoredValue_singletons :
    anchoredValue hBF hcont hnull x hx {0} = ((18 / 25 : ℝ) : EReal) ∧
    anchoredValue hBF hcont hnull x hx {1} = ((18 / 25 : ℝ) : EReal) := by
  simpa [anchoredValue] using
    ⟨(pairs_inactive hBF hcont hnull x hx 0).1, (pairs_inactive hBF hcont hnull x hx 0).2.1⟩

/-- The literal submodular inequality fails for the two singleton optional sets. -/
theorem strict_submodular_violation :
    anchoredValue hBF hcont hnull x hx {0} + anchoredValue hBF hcont hnull x hx {1} <
      anchoredValue hBF hcont hnull x hx ({0} ∪ {1}) +
        anchoredValue hBF hcont hnull x hx ({0} ∩ {1}) := by
  have hempty : ({0} ∩ {1} : Finset (Fin 2)) = ∅ := by decide
  rw [hempty, anchoredValue_empty, (anchoredValue_singletons hBF hcont hnull x hx).1,
    (anchoredValue_singletons hBF hcont hnull x hx).2]
  have hlower : (ThreeLevelOccupation.objective : EReal) ≤
      anchoredValue hBF hcont hnull x hx ({0} ∪ {1}) := by
    simpa [anchoredValue, (policy_statistics hBF hcont hnull x hx 0).2.2] using
      CIRSwitchingControl.gain_le_value S ThreeLevelOccupation.level (fun _ => 0)
        (61 / 50) (89 / 100) (by norm_num) (policy hBF hcont hnull x hx 0)
  calc
    _ < (ThreeLevelOccupation.objective : EReal) + ((18 / 25 : ℝ) : EReal) := by
      simp only [← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith [ThreeLevelOccupation.strict_improvement]
    _ ≤ _ := add_le_add hlower le_rfl

/-- The actual menu-value set function is not submodular. -/
theorem not_submodular : ¬ ∀ A B : Finset (Fin 2),
    anchoredValue hBF hcont hnull x hx (A ∪ B) + anchoredValue hBF hcont hnull x hx (A ∩ B) ≤
      anchoredValue hBF hcont hnull x hx A + anchoredValue hBF hcont hnull x hx B := by
  intro h
  exact (strict_submodular_violation hBF hcont hnull x hx).not_ge (h {0} {1})

/-- The manuscript's normalized value V(A)=value({1}∪A)−B₁. -/
def increment (A : Finset (Fin 2)) : EReal :=
  anchoredValue hBF hcont hnull x hx A - ((18 / 25 : ℝ) : EReal)

/-- Neither optional level alone has value, but their combination has strictly positive value. -/
theorem increment_values :
    increment hBF hcont hnull x hx ∅ = 0 ∧
    increment hBF hcont hnull x hx {0} = 0 ∧
    increment hBF hcont hnull x hx {1} = 0 ∧
    0 < increment hBF hcont hnull x hx {0, 1} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [increment, anchoredValue_empty, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  · simp only [increment, (anchoredValue_singletons hBF hcont hnull x hx).1,
      ← EReal.coe_sub, sub_self, EReal.coe_zero]
  · simp only [increment, (anchoredValue_singletons hBF hcont hnull x hx).2,
      ← EReal.coe_sub, sub_self, EReal.coe_zero]
  · apply EReal.sub_pos.mpr
    simpa [anchoredValue] using full_value_gt_anchor hBF hcont hnull x hx 0

/-- The normalized actual value function also violates submodularity. -/
theorem increment_not_submodular : ¬ ∀ A B : Finset (Fin 2),
    increment hBF hcont hnull x hx (A ∪ B) + increment hBF hcont hnull x hx (A ∩ B) ≤
      increment hBF hcont hnull x hx A + increment hBF hcont hnull x hx B := by
  intro h
  have hp := increment_values hBF hcont hnull x hx
  have hu : ({0} ∪ {1} : Finset (Fin 2)) = {0, 1} := by decide
  have hi : ({0} ∩ {1} : Finset (Fin 2)) = ∅ := by decide
  have hh := h {0} {1}
  rw [hu, hi, hp.1, hp.2.1, hp.2.2.1, add_zero, add_zero] at hh
  exact hp.2.2.2.not_ge hh

end ItoPort.ThreeLevelStochasticExample
