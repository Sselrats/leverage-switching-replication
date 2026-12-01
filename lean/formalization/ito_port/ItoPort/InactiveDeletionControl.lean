import ItoPort.PairControl
import ItoPort.ControlMenuMonotonicity
import ItoPort.ActualCIRControl
import Switching.ThreeLevelIntegralBounds

/-!
# Deleting a middle label when the outer pair is inactive

The three-label threshold is evaluated using the existing finite path
classification. Actual stochastic-control values are then identified by the
finite-menu and pair verification theorems. No equality of values, menu
comparison, or optimizing policy is an assumption. All initial labels are
allowed, including the finite time-zero initialization already proved in
those control theorems.
-/

noncomputable section
namespace ItoPort.InactiveDeletionControl

open Switching MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- A padded natural-index level sequence for the genuine three-label menu. -/
def tripleLevel (r i j : ℝ) : ℕ → ℝ
  | 0 => r
  | 1 => i
  | _ + 2 => j

def tripleMenu (r i j : ℝ) (k : Fin 3) : ℝ := tripleLevel r i j k

@[simp] theorem tripleLevel_zero (r i j : ℝ) : tripleLevel r i j 0 = r := rfl
@[simp] theorem tripleLevel_one (r i j : ℝ) : tripleLevel r i j 1 = i := rfl
@[simp] theorem tripleLevel_two (r i j : ℝ) : tripleLevel r i j 2 = j := rfl

theorem tripleLevel_order {r i j : ℝ} (hri : r < i) (hij : i < j) :
    ∀ a b, a < b → b ≤ 2 → tripleLevel r i j a < tripleLevel r i j b := by
  intro a b hab hb
  have hrj := hri.trans hij
  interval_cases b <;> interval_cases a <;> simp_all [tripleLevel]

/-- This expression contains the two single-edge paths and the two-edge
path with its third, zero-weight return traversal. -/
def criticalMax (F eta r i j : ℝ) : ℝ :=
  max (max (PairCost.gammaCost F eta r i) (PairCost.gammaCost F eta r j))
    ((2 / 3 : ℝ) * (PairCost.gammaCost F eta r i + PairCost.gammaCost F eta i j))

theorem triple_threshold_eq {F eta r i j : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hri : r < i) (hm : eta < (r + i) / 2) :
    FiniteMenuThreshold.gammaThreshold F eta (tripleLevel r i j) 2 =
      criticalMax F eta r i j := by
  have hc : 0 ≤ FiniteMenuThreshold.costs F eta (tripleLevel r i j) 0 1 :=
    (PairMeasureThreshold.gammaCost_pos hF heta hri hm).le
  exact ThreeLevelIntegralBounds.threshold_three _ hc

/-- The extended critical cost is essential here: a finite inactive cost
forces the outer pair into the integrable, low-premium regime. -/
theorem inactive_outer_parameters {F eta cost r j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hr : 0 ≤ r) (hrj : r < j) (hc : 0 < cost)
    (houter : HighPremiumPair.extendedGammaCost F eta r j ≤ ENNReal.ofReal cost) :
    eta < (r + j) / 2 ∧ PairCost.gammaCost F eta r j ≤ cost := by
  have hm := (HighPremiumPair.extendedGammaCost_lt_top_iff hF heta hr hrj).mp
    (houter.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hm, ?_⟩
  rw [HighPremiumPair.extendedGammaCost_eq_ofReal hF heta hrj hm] at houter
  exact (ENNReal.ofReal_le_ofReal_iff hc.le).mp houter

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

include hnull

/-- Inactivity of the outer pair is an actual stochastic-value identity. -/
theorem outer_value_eq_anchor {eta cost r j : ℝ}
    (heta : 0 < eta) (hrj : r < j) (hm : eta < (r + j) / 2)
    (hc : 0 < cost) (houter : PairCost.gammaCost F eta r j ≤ cost) (initial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
      eta cost hc.le 𝓕 initial = (PairCost.meanReward eta r : EReal) := by
  simpa only [PairCost.max_meanReward_eq_left hrj hm] using
    PairControl.value_eq_bestHolding_of_inactive hBF hBmeas hBcont hnull F x hF hx
      heta hrj hm hc houter initial

/-- The precise low-premium deletion test in Section 5, for actual control
values and arbitrary initial labels of the triple and of the outer pair. -/
theorem lowPremium_inactive_iff {eta cost r i j : ℝ}
    (heta : 0 < eta) (hri : r < i) (hij : i < j) (hm : eta < (r + i) / 2)
    (hc : 0 < cost) (houter : PairCost.gammaCost F eta r j ≤ cost)
    (initial : Fin 3) (outerInitial : Fin 2) :
    CIRSwitchingControl.value S (tripleMenu r i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial =
        CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
          eta cost hc.le 𝓕 outerInitial ↔ criticalMax F eta r i j ≤ cost := by
  rw [outer_value_eq_anchor hBF hBmeas hBcont hnull F x hF hx heta (hri.trans hij)
    (by linarith) hc houter outerInitial]
  have ht := FiniteMenuControl.value_eq_anchor_iff_threshold_le hBF hBmeas hBcont hnull
    F x hF hx heta (tripleLevel_order hri hij) hm hc initial
  change (CIRSwitchingControl.value S (fun k : Fin 3 => tripleLevel r i j k) (fun _ => 0)
    eta cost hc.le 𝓕 initial = (PairCost.meanReward eta r : EReal)) ↔ _
  simpa only [tripleLevel_zero, triple_threshold_eq hF heta hri hm] using ht

/-- Strict improvement throughout the active pair region follows from the
actual optimal band's value above both holding rewards. -/
theorem bestHolding_lt_pair_value {eta cost r i : ℝ}
    (heta : 0 < eta) (hr : 0 ≤ r) (hri : r < i) (hc : 0 < cost)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta r i)
    (initial : Fin 2) :
    ((max (PairCost.meanReward eta r) (PairCost.meanReward eta i) : ℝ) : EReal) <
      CIRSwitchingControl.value S (PairBandValue.levels r i) (fun _ => 0)
        eta cost hc.le 𝓕 initial := by
  obtain ⟨g, u, w, hg, _, hvalue, _⟩ :=
    PairControl.exists_optimal_active hBF hBmeas hBcont hnull F x hF hx
      heta hr hri hc hactive initial
  rw [hvalue]
  exact EReal.coe_lt_coe_iff.mpr hg.1

/-- At and above the inner midpoint, every finite positive cost leaves the
inner pair strictly active. The infinite critical cost is proved analytically. -/
theorem inner_value_gt_higherHolding {eta cost r i : ℝ}
    (heta : 0 < eta) (hr : 0 ≤ r) (hri : r < i) (hm : (r + i) / 2 ≤ eta)
    (hc : 0 < cost) (initial : Fin 2) :
    (PairCost.meanReward eta i : EReal) <
      CIRSwitchingControl.value S (PairBandValue.levels r i) (fun _ => 0)
        eta cost hc.le 𝓕 initial := by
  have hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta r i := by
    rw [HighPremiumPair.extendedGammaCost_eq_top hF hri hm (by linarith)]
    exact ENNReal.ofReal_lt_top
  simpa only [HighPremiumArea.max_meanReward_eq_right hri hm] using
    bestHolding_lt_pair_value hBF hBmeas hBcont hnull F x hF hx
      heta hr hri hc hactive initial


omit [IsProbabilityMeasure μ] hnull in
theorem tripleMenu_eq_inclusionMenu (r i j : ℝ) :
    tripleMenu r i j = ControlMenuMonotonicity.tripleLevels r i j := by
  funext k
  fin_cases k <;> rfl

/-- In the middle premium range, the actual inner-pair policy embeds in the
triple and strictly beats the inactive outer pair, from every initial label. -/
theorem middlePremium_outer_lt_triple {eta cost r i j : ℝ}
    (heta : 0 < eta) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hmid : (r + i) / 2 ≤ eta) (houtermid : eta < (r + j) / 2)
    (hc : 0 < cost) (houter : PairCost.gammaCost F eta r j ≤ cost)
    (initial : Fin 3) (outerInitial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
      eta cost hc.le 𝓕 outerInitial <
        CIRSwitchingControl.value S (tripleMenu r i j) (fun _ => 0)
          eta cost hc.le 𝓕 initial := by
  rw [outer_value_eq_anchor hBF hBmeas hBcont hnull F x hF hx
    heta (hri.trans hij) houtermid hc houter outerInitial]
  have hholding : PairCost.meanReward eta r ≤ PairCost.meanReward eta i := by
    have h := le_max_left (PairCost.meanReward eta r) (PairCost.meanReward eta i)
    rwa [HighPremiumArea.max_meanReward_eq_right hri hmid] at h
  have hstrict := inner_value_gt_higherHolding hBF hBmeas hBcont hnull F x hF hx
    heta hr hri hmid hc (0 : Fin 2)
  have hinclusion := ControlMenuMonotonicity.left_pair_value_le_triple S 𝓕 eta cost r i j
    hc.le (0 : Fin 2) initial
  rw [← tripleMenu_eq_inclusionMenu] at hinclusion
  exact (EReal.coe_le_coe_iff.mpr hholding).trans_lt (hstrict.trans_le hinclusion)

/-- The entire inactive-outer-pair paragraph, using the extended critical
cost so that finiteness itself proves the needed outer-midpoint condition. -/
theorem inactive_outer_dichotomy {eta cost r i j : ℝ}
    (heta : 0 < eta) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hc : 0 < cost)
    (houter : HighPremiumPair.extendedGammaCost F eta r j ≤ ENNReal.ofReal cost)
    (initial : Fin 3) (outerInitial : Fin 2) :
    eta < (r + j) / 2 ∧
    CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
      eta cost hc.le 𝓕 outerInitial = (PairCost.meanReward eta r : EReal) ∧
    (eta < (r + i) / 2 →
      (CIRSwitchingControl.value S (tripleMenu r i j) (fun _ => 0)
        eta cost hc.le 𝓕 initial =
          CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
            eta cost hc.le 𝓕 outerInitial ↔ criticalMax F eta r i j ≤ cost)) ∧
    ((r + i) / 2 ≤ eta →
      CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
        eta cost hc.le 𝓕 outerInitial <
          CIRSwitchingControl.value S (tripleMenu r i j) (fun _ => 0)
            eta cost hc.le 𝓕 initial) := by
  obtain ⟨hm, hcost⟩ := inactive_outer_parameters hF heta hr (hri.trans hij) hc houter
  refine ⟨hm, outer_value_eq_anchor hBF hBmeas hBcont hnull F x hF hx
    heta (hri.trans hij) hm hc hcost outerInitial, ?_, ?_⟩
  · intro hlow
    exact lowPremium_inactive_iff hBF hBmeas hBcont hnull F x hF hx
      heta hri hij hlow hc hcost initial outerInitial
  · intro hmid
    exact middlePremium_outer_lt_triple hBF hBmeas hBcont hnull F x hF hx
      heta hr hri hij hmid hm hc hcost initial outerInitial

/-- The outer pair cannot be inactive at any finite cost when its midpoint
is at most the premium; its actual value is strictly above both holdings. -/
theorem outer_active_above_midpoint {eta cost r j : ℝ}
    (heta : 0 < eta) (hr : 0 ≤ r) (hrj : r < j) (hm : (r + j) / 2 ≤ eta)
    (hc : 0 < cost) (initial : Fin 2) :
    ((max (PairCost.meanReward eta r) (PairCost.meanReward eta j) : ℝ) : EReal) <
      CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
        eta cost hc.le 𝓕 initial := by
  apply bestHolding_lt_pair_value hBF hBmeas hBcont hnull F x hF hx heta hr hrj hc _ initial
  rw [HighPremiumPair.extendedGammaCost_eq_top hF hrj hm (by linarith)]
  exact ENNReal.ofReal_lt_top

/-- Public wrapper on the repaired driver: the original supplied Brownian
motion needs only almost-sure path continuity, in the same filtration. -/
theorem lowPremium_inactive_iff_ae_driver
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    {eta cost r i j : ℝ}
    (heta : 0 < eta) (hri : r < i) (hij : i < j) (hm : eta < (r + i) / 2)
    (hc : 0 < cost) (houter : PairCost.gammaCost F eta r j ≤ cost)
    (initial : Fin 3) (outerInitial : Fin 2) :
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
      (tripleMenu r i j) (fun _ => 0) eta cost hc.le 𝓕 initial =
        CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
          (PairBandValue.levels r j) (fun _ => 0) eta cost hc.le 𝓕 outerInitial ↔
      criticalMax F eta r i j ≤ cost :=
  lowPremium_inactive_iff (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    F x hF hx heta hri hij hm hc houter initial outerInitial


/-- The full deletion dichotomy on the same original Brownian filtration,
with only almost-sure continuity assumed for its original driver. -/
theorem inactive_outer_dichotomy_ae_driver
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    {eta cost r i j : ℝ}
    (heta : 0 < eta) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hc : 0 < cost)
    (houter : HighPremiumPair.extendedGammaCost F eta r j ≤ ENNReal.ofReal cost)
    (initial : Fin 3) (outerInitial : Fin 2) :
    eta < (r + j) / 2 ∧
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
      (PairBandValue.levels r j) (fun _ => 0) eta cost hc.le 𝓕 outerInitial =
        (PairCost.meanReward eta r : EReal) ∧
    (eta < (r + i) / 2 →
      (CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
        (tripleMenu r i j) (fun _ => 0) eta cost hc.le 𝓕 initial =
          CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
            (PairBandValue.levels r j) (fun _ => 0) eta cost hc.le 𝓕 outerInitial ↔
        criticalMax F eta r i j ≤ cost)) ∧
    ((r + i) / 2 ≤ eta →
      CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
        (PairBandValue.levels r j) (fun _ => 0) eta cost hc.le 𝓕 outerInitial <
          CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
            (tripleMenu r i j) (fun _ => 0) eta cost hc.le 𝓕 initial) :=
  inactive_outer_dichotomy (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    F x hF hx heta hr hri hij hc houter initial outerInitial

end ItoPort.InactiveDeletionControl
