import ItoPort.CIRCycleOccupation
import ItoPort.IIDDelayedRenewalReward

/-!
# Actual partial occupation bounds along regeneration times

Marks are defined by literal increments of the occupation primitive. Their
prefix sum telescopes exactly, and continuity and boundedness of the rate
control the entry and unfinished cycle. No partial-reward estimate or
renewal limit is assumed.
-/

noncomputable section
namespace ItoPort.RegenerativeOccupationBound
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

variable {Ω : Type*}

def marks (H : ℝ≥0 → Ω → ℝ) (R : ℕ → Ω → ℝ≥0) (C : ℝ) :
    ℕ → Ω → IIDDelayedRenewalReward.Mark
  | 0, ω => ((R 0 ω : ℝ), CIRCycleOccupation.primitive H (R 0 ω) ω, C * R 0 ω)
  | n + 1, ω =>
    ((R (n + 1) ω : ℝ) - R n ω,
      CIRCycleOccupation.primitive H (R (n + 1) ω) ω -
        CIRCycleOccupation.primitive H (R n ω) ω,
      C * ((R (n + 1) ω : ℝ) - R n ω))

theorem start_eq (H : ℝ≥0 → Ω → ℝ) (R : ℕ → Ω → ℝ≥0) (C : ℝ)
    (n : ℕ) (ω : Ω) :
    IIDDelayedRenewalReward.start (marks H R C) n ω = R n ω := by
  change (R 0 ω : ℝ) + (∑ k ∈ Finset.range n, ((R (k + 1) ω : ℝ) - R k ω)) = R n ω
  rw [Finset.sum_range_sub (fun k => (R k ω : ℝ)) n]
  ring

theorem reward_sum_eq (H : ℝ≥0 → Ω → ℝ) (R : ℕ → Ω → ℝ≥0) (C : ℝ)
    (n : ℕ) (ω : Ω) :
    (∑ j ∈ Finset.range n, IIDDelayedRenewalReward.reward (marks H R C) j ω) =
      CIRCycleOccupation.primitive H (R n ω) ω -
        CIRCycleOccupation.primitive H (R 0 ω) ω := by
  exact Finset.sum_range_sub (fun j => CIRCycleOccupation.primitive H (R j ω) ω) n

theorem primitive_bound {H : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hcont : ∀ ω, Continuous (fun t => H t ω))
    (hbound : ∀ t ω, |H t ω| ≤ C) (t : ℝ≥0) (ω : Ω) :
    |CIRCycleOccupation.primitive H t ω| ≤ C * t := by
  have h := CIRCycleOccupation.primitive_increment_bound hcont hbound (s := 0) (t := t) bot_le ω
  rw [CIRCycleOccupation.primitive_zero, sub_zero] at h
  simpa only [NNReal.coe_zero, sub_zero] using h

/-- The first start strictly after the horizon identifies its actual current
cycle, including repeated starts and zero-duration cycles. -/
theorem exists_current {R : ℕ → ℝ≥0} {T : ℝ≥0}
    (hentry : R 0 ≤ T) (hunbounded : ∃ n, T < R n) :
    ∃ n, R n ≤ T ∧ T < R (n + 1) := by
  classical
  have hz : Nat.find hunbounded ≠ 0 := by
    intro hz
    have hh := Nat.find_spec hunbounded
    rw [hz] at hh
    exact (not_lt_of_ge hentry) hh
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
  refine ⟨n, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hunbounded (by omega))
  · simpa only [hn] using Nat.find_spec hunbounded

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The literal completed-cycle marks satisfy the renewal theorem's entry
and partial-cycle model. Only the actual rate and the regeneration times
are inputs; there is no expectation or independence premise here. -/
theorem partialRewardBound {H : ℝ≥0 → Ω → ℝ} {R : ℕ → Ω → ℝ≥0} {C : ℝ}
    (hH : StronglyAdapted 𝓕 H)
    (hcont : ∀ ω, Continuous (fun t => H t ω)) (hC : 0 ≤ C)
    (hbound : ∀ t ω, |H t ω| ≤ C)
    (hunbounded : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, T < R n ω) :
    IIDDelayedRenewalReward.PartialRewardBound (marks H R C)
      (fun T ω => CIRCycleOccupation.primitive H T.toNNReal ω) μ := by
  constructor
  · intro T _
    exact ((CIRCycleOccupation.primitive_stronglyAdapted hH hcont T.toNNReal).mono
      (𝓕.le T.toNNReal)).aestronglyMeasurable
  · intro T hT
    filter_upwards [hunbounded] with ω hu
    have hreal : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT
    by_cases hbefore : T < (R 0 ω : ℝ)
    · left
      refine ⟨hbefore, ?_⟩
      change |CIRCycleOccupation.primitive H T.toNNReal ω| ≤ C * (R 0 ω : ℝ)
      apply (primitive_bound hcont hbound T.toNNReal ω).trans
      exact mul_le_mul_of_nonneg_left (by simpa only [hreal] using hbefore.le) hC
    · have hentry : R 0 ω ≤ T.toNNReal := by
        exact_mod_cast (show (R 0 ω : ℝ) ≤ (T.toNNReal : ℝ) by
          rw [hreal]; exact le_of_not_gt hbefore)
      obtain ⟨n, hn, hn1⟩ := exists_current hentry (hu T.toNNReal)
      right
      refine ⟨n, ?_, ?_, ?_⟩
      · rw [start_eq]
        have hh : (R n ω : ℝ) ≤ (T.toNNReal : ℝ) := by exact_mod_cast hn
        simpa only [hreal] using hh
      · rw [start_eq]
        have hh : (T.toNNReal : ℝ) < (R (n + 1) ω : ℝ) := by exact_mod_cast hn1
        simpa only [hreal] using hh
      · rw [reward_sum_eq]
        change |CIRCycleOccupation.primitive H T.toNNReal ω -
            (CIRCycleOccupation.primitive H (R n ω) ω -
              CIRCycleOccupation.primitive H (R 0 ω) ω)| ≤
          C * (R 0 ω : ℝ) + C * ((R (n + 1) ω : ℝ) - R n ω)
        have he : CIRCycleOccupation.primitive H T.toNNReal ω -
            (CIRCycleOccupation.primitive H (R n ω) ω -
              CIRCycleOccupation.primitive H (R 0 ω) ω) =
            (CIRCycleOccupation.primitive H T.toNNReal ω -
              CIRCycleOccupation.primitive H (R n ω) ω) +
                CIRCycleOccupation.primitive H (R 0 ω) ω := by ring
        rw [he]
        apply (abs_add_le _ _).trans
        have hpartial := CIRCycleOccupation.primitive_increment_bound hcont hbound hn ω
        have hentryBound := primitive_bound hcont hbound (R 0 ω) ω
        have htime : (T.toNNReal : ℝ) ≤ (R (n + 1) ω : ℝ) := by exact_mod_cast hn1.le
        have hmul := mul_le_mul_of_nonneg_left
          (sub_le_sub_right htime (R n ω : ℝ)) hC
        linarith

end ItoPort.RegenerativeOccupationBound
