import ItoPort.PathCyclePoisson
import Switching.PathCycle
import Switching.MeasureThreshold
import ItoPort.PathCycleControl
import ItoPort.PolicyEmbedding
import ItoPort.PolicyInitializationGain

/-!
# The improving-cycle side of the finite-menu switching threshold

A cost strictly below the finite path maximum supplies actual ordered path
vertices, positive crossing states and an interior entry state. The already
proved Green objective is strictly above the anchor's holding reward.
The constructed CIR cycle has that actual long-run gain. An injective path
embedding and finite time-zero initialization then produce an improving policy
on the full menu from every prescribed initial label. The conclusion concerns
the actual extended-real control value in the supplied Brownian filtration;
no expected cycle law, assumed gain identity or assumed count bound is used.
-/

noncomputable section
namespace ItoPort.ThresholdControlLower

open MeasureTheory ProbabilityTheory Filter Set Switching
open scoped NNReal ENNReal Topology

/-- The positive explicit cycle ratio is exactly a strict improvement of the
calibrated Poisson gain, using the same path levels and the actual duration. -/
theorem poisson_gain_gt_anchor {F eta cost entry : ℝ} {level : ℕ → ℝ} {k : ℕ}
    (hF : 1 < F) (hk : 0 < k) (v : ℕ → ℕ) (crossing : Fin k → ℝ)
    (hv0 : v 0 = 0) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (hratio : 0 < CycleNumerator.numerator F eta cost
      (fun i : Fin k => level (v i)) (fun i : Fin k => level (v (i.val + 1))) crossing entry /
        CycleNumerator.duration F entry (crossing ⟨0, hk⟩)) :
    PairCost.meanReward eta (level 0) <
      PathCyclePoisson.gain hk F eta cost entry crossing (fun i => level (v i)) := by
  rw [PathCyclePoisson.gain, PathCycleReward.objective_eq hk crossing hF he hentry hcross]
  simpa only [Fin.val_zero, hv0, Fin.val_castSucc, Fin.val_succ,
    PathCycleOccupation.duration_eq hk] using
    lt_add_of_pos_right (PairCost.meanReward eta (level 0)) hratio

/-- No stochastic cycle law is needed to obtain the actual path data and the
strict Poisson gain from the deterministic finite-menu threshold. -/
theorem below_threshold_has_improving_cycle
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : 0 ≤ cost) (hbelow : cost < FiniteMenuThreshold.gammaThreshold F eta level N) :
    ∃ (k : ℕ) (hk : 0 < k) (v : ℕ → ℕ) (crossing : Fin k → ℝ) (entry : ℝ),
      v 0 = 0 ∧ (∀ h, h ≤ k → v h ≤ N) ∧
      (∀ h, h < k → v h < v (h + 1)) ∧
      (∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) ∧
      0 < entry ∧ (∀ i, entry < crossing i) ∧
      PairCost.meanReward eta (level 0) <
        PathCyclePoisson.gain hk F eta cost entry crossing (fun i => level (v i)) := by
  obtain ⟨k, hk, v, crossing, entry, hv0, hbound, hstep, _, hcross, he, hentry, _, hratio⟩ :=
    PathCycle.below_threshold_has_positive_ratio hF heta horder hpremium hcost hbelow
  exact ⟨k, hk, v, crossing, entry, hv0, hbound, hstep, hcross, he, hentry,
    poisson_gain_gt_anchor hF hk v crossing hv0 he hentry hcross hratio⟩

section ActualControl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "A" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

include hnull

/-- The actual cycle construction and injective path embedding supply a
strictly improving full-menu policy at its naturally aligned initial label. -/
theorem exists_aligned_policy_gain_gt_anchor
    {N : ℕ} {eta cost : ℝ} {level : ℕ → ℝ}
    (heta : 0 < eta) (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2) (hcost : 0 < cost)
    (hbelow : cost < FiniteMenuThreshold.gammaThreshold F eta level N) :
    ∃ (initial : Fin (N + 1)) (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial),
      (PairCost.meanReward eta (level 0) : EReal) <
        CIRSwitchingControl.gain A (fun i : Fin (N + 1) => level i) (fun _ => 0)
          eta cost hcost.le p := by
  obtain ⟨k, hk, v, crossing, entry, _, hbound, hstep, hcross, he, hentry, hstrict⟩ :=
    below_threshold_has_improving_cycle hF heta horder hpremium hcost.le hbelow
  let p := PathCycleControl.actualPolicy hBF hBmeas hBcont hnull F x hF hx hk entry
    crossing hentry hcross
  let e := MeasureThreshold.pathInclusion v hstep hbound
  refine ⟨_, PolicyEmbedding.embed p e e.injective, ?_⟩
  rw [PolicyEmbedding.gain_embed]
  change (PairCost.meanReward eta (level 0) : EReal) <
    CIRSwitchingControl.gain A (fun i : Fin (k + 1) => level (v i)) (fun _ => 0) eta cost hcost.le p
  rw [PathCycleControl.gain_eq hBF hBmeas hBcont hnull F x hF hx hk crossing he
    hentry hcross eta cost (fun i : Fin (k + 1) => level (v i)) hcost]
  exact_mod_cast hstrict

/-- Below threshold, an actual policy on the full menu strictly improves on
the anchor from every prescribed initial label. The finite initialization
charge is retained in finite gain and proved to vanish in the long-run gain. -/
theorem exists_policy_gain_gt_anchor
    {N : ℕ} {eta cost : ℝ} {level : ℕ → ℝ}
    (heta : 0 < eta) (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2) (hcost : 0 < cost)
    (hbelow : cost < FiniteMenuThreshold.gammaThreshold F eta level N)
    (initial : Fin (N + 1)) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (PairCost.meanReward eta (level 0) : EReal) <
        CIRSwitchingControl.gain A (fun i : Fin (N + 1) => level i) (fun _ => 0)
          eta cost hcost.le p := by
  obtain ⟨j, p, hp⟩ := exists_aligned_policy_gain_gt_anchor hBF hBmeas hBcont hnull F x hF hx
    heta horder hpremium hcost hbelow
  refine ⟨PolicyInitializationGain.transfer p initial, ?_⟩
  simpa only [PolicyInitializationGain.gain_transfer] using hp

/-- The actual full-menu value is strictly above permanent anchor holding
whenever the positive switching cost is strictly below the finite path threshold. -/
theorem anchor_lt_value_of_below
    {N : ℕ} {eta cost : ℝ} {level : ℕ → ℝ}
    (heta : 0 < eta) (horder : ∀ i j, i < j → j ≤ N → level i < level j)
    (hpremium : eta < (level 0 + level 1) / 2) (hcost : 0 < cost)
    (hbelow : cost < FiniteMenuThreshold.gammaThreshold F eta level N)
    (initial : Fin (N + 1)) :
    (PairCost.meanReward eta (level 0) : EReal) <
      CIRSwitchingControl.value A (fun i : Fin (N + 1) => level i) (fun _ => 0)
        eta cost hcost.le 𝓕 initial := by
  obtain ⟨p, hp⟩ := exists_policy_gain_gt_anchor hBF hBmeas hBcont hnull F x hF hx
    heta horder hpremium hcost hbelow initial
  exact hp.trans_le (CIRSwitchingControl.gain_le_value _ _ _ _ _ _ p)

end ActualControl
end ItoPort.ThresholdControlLower
