import ItoPort.CIRPathCycleRenewal

/-! # Actual expected switching frequency of finite-phase cycles

The original intervention count is the zero-running-reward specialization
of the proved renewal theorem, using coefficient minus one algebraically.
All counted interventions, including a possible time-zero entry, remain in
the objective. No expected count or count-limit premise is used.
-/

noncomputable section
namespace ItoPort.CIRPathCycleFrequency
open Switching MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal BigOperators Fin.NatCast Topology

def duration (F entry : ℝ) {k : ℕ} (crossing : Fin k → ℝ) (offset : ℕ) : ℝ :=
  ∑ i : Fin (k + 1), ActualCIRHittingMean.greenMean F
    (CIRPathCycleMarks.cycleLevels entry crossing offset i)
    (CIRPathCycleMarks.cycleLevels entry crossing offset
      (CIRPeriodicCycleMarks.slot (Nat.zero_lt_succ k) (i.val + 1)))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {k : ℕ} (entry : ℝ) (crossing : Fin k → ℝ)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "offset" => PathCyclePolicy.initialOffset entry x
local notation "tau" => PathCyclePolicy.timesOffset
  (CIRConstructedProcess.Solution.process (ActualCIRControl.solution hBF hcont hnull F x hF hx))
  entry crossing (PathCyclePolicy.initialOffset entry x)

theorem netReward_zero_rate (T : ℝ≥0) (ω : Ω) :
    CIRPathCycleRenewal.netReward hBF hcont hnull F x hF hx entry crossing 0 (fun _ => 0) (-1) T ω =
      (SwitchingCount.count tau T ω : ℝ) := by
  simp [CIRPathCycleRenewal.netReward, CIRPathCycleMarks.heldReward, GeneratorIdentity.reward]

/-- Finite expected counts and the actual switching frequency follow from
the genuine iid marked cycles and their actual unfinished-cycle bound. -/
theorem expected_count_tendsto (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count tau T ω : ℝ)) μ) ∧
      Tendsto (fun T : ℝ => (∫ ω, (SwitchingCount.count tau T.toNNReal ω : ℝ) ∂μ) / T) atTop
        (𝓝 (((k : ℝ) + 1) / duration F entry crossing offset)) := by
  have hi := (CIRPathCycleRenewal.expected_netReward_tendsto hBF hcont hnull F x hF hx
    entry crossing 0 (fun _ => 0) (-1) hk he hentry hcross).1
  have hl := CIRPathCycleRenewal.expected_netReward_green hBF hcont hnull F x hF hx
    entry crossing 0 (fun _ => 0) (-1) hk he hentry hcross
  refine ⟨fun T => ?_, ?_⟩
  · exact (hi T).congr (ae_of_all _ fun ω => netReward_zero_rate hBF hcont hnull F x hF hx entry crossing T ω)
  · simpa [netReward_zero_rate, duration, CIRPathCycleMarks.cycleSources,
      CIRIntegrableFirstHitMarks.greenReward, GeneratorIdentity.reward] using hl

/-- This is the count of the original named admissible policy, for its
prescribed initial rotation, rather than the count of an auxiliary clock. -/
theorem named_policy_expected_count (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    let p := PathCycleControl.policy hk S
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) entry crossing hentry hcross
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun T : ℝ => (∫ ω, (SwitchingCount.count p.times T.toNNReal ω : ℝ) ∂μ) / T) atTop
        (𝓝 (((k : ℝ) + 1) / duration F entry crossing offset)) :=
  expected_count_tendsto hBF hcont hnull F x hF hx entry crossing hk he hentry hcross

end ItoPort.CIRPathCycleFrequency
