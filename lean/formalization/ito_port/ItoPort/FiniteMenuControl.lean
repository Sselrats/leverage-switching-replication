import ItoPort.CIRHoldingGain
import ItoPort.PolicyInitializationGain
import ItoPort.ThresholdControlUpper
import ItoPort.ThresholdControlLower

/-!
# The finite-menu path threshold for actual CIR switching control

The value is the supremum over the actual admissible stopping-time policies
in the supplied Brownian filtration. Permanent holding after at most one
initial intervention supplies the baseline for every initial label.
The all-policy upper certificate and the actual improving-cycle policy give
the two implications. No control-value identification is assumed.
-/

noncomputable section
namespace ItoPort.FiniteMenuControl

open Switching MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

variable {N : ℕ} {eta cost : ℝ} {level : ℕ → ℝ}

omit hnull in
/-- The anchor's actual holding gain is available from every prescribed
initial label; the finite initialization cost vanishes in the actual liminf. -/
theorem anchor_le_value (hc : 0 ≤ cost) (initialLabel : Fin (N + 1)) :
    (PairCost.meanReward eta (level 0) : EReal) ≤
      CIRSwitchingControl.value S (fun i : Fin (N + 1) => level i)
        (fun _ => 0) eta cost hc 𝓕 initialLabel := by
  calc
    _ ≤ CIRSwitchingControl.value S (fun i : Fin (N + 1) => level i)
        (fun _ => 0) eta cost hc 𝓕 0 := by
      simpa only [PairCost.meanReward, sub_zero, Fin.val_zero, mul_comm] using
        CIRHoldingGain.holding_le_value S (fun i : Fin (N + 1) => level i)
          (fun _ => 0) eta cost hc 𝓕 0
    _ = _ := PolicyInitializationGain.value_initialLabel_eq S
      (fun i : Fin (N + 1) => level i) (fun _ => 0) eta cost hc 𝓕 0 initialLabel

include hnull in
/-- The actual value equals the anchor reward above the finite-path threshold. -/
theorem value_eq_anchor_of_threshold
    (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (hc : 0 < cost)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value S (fun i : Fin (N + 1) => level i)
      (fun _ => 0) eta cost hc.le 𝓕 initialLabel =
        (PairCost.meanReward eta (level 0) : EReal) :=
  le_antisymm
    (ThresholdControlUpper.value_le hBF hBmeas hBcont hnull F x hF hx
      heta horder hpremium hc hcost initialLabel)
    (anchor_le_value hBF hBmeas hBcont F x hF hx hc.le initialLabel)

include hnull in
/-- Manuscript v5.5 Theorem 3.1 for the actual constructed CIR process,
every positive initial state and every initial label. The supremum includes
the full admissible class, including infinite expected switch counts. -/
theorem value_eq_anchor_iff_threshold_le
    (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (hc : 0 < cost)
    (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value S (fun i : Fin (N + 1) => level i)
      (fun _ => 0) eta cost hc.le 𝓕 initialLabel =
        (PairCost.meanReward eta (level 0) : EReal) ↔
      FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost := by
  constructor
  · intro heq
    by_contra hnot
    have hlt := ThresholdControlLower.anchor_lt_value_of_below
      hBF hBmeas hBcont hnull F x hF hx heta horder hpremium hc
      (lt_of_not_ge hnot) initialLabel
    rw [heq] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact fun hcost => value_eq_anchor_of_threshold hBF hBmeas hBcont hnull F x hF hx
      heta horder hpremium hc hcost initialLabel

end ItoPort.FiniteMenuControl
