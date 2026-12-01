import ItoPort.RegenerativeOccupationBound

/-! # Unfinished-cycle bounds from actual cumulative variation

The signed reward may be unbounded and may include jumps at time zero.
Only deterministic increment domination by a monotone cumulative variation
is used. No renewal estimate or desired partial-cycle inequality is assumed.
-/

noncomputable section
namespace ItoPort.RegenerativeVariationBound
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → IIDDelayedRenewalReward.Mark}
  {R : ℕ → Ω → ℝ≥0} {A V : ℝ≥0 → Ω → ℝ}

theorem partialRewardBound
    (hA : ∀ T : ℝ≥0, AEStronglyMeasurable (A T) μ)
    (hentry : ∀ᵐ ω ∂μ, (X 0 ω).1 = (R 0 ω : ℝ) ∧ (X 0 ω).2.2 = V (R 0 ω) ω)
    (hcycle : ∀ᵐ ω ∂μ, ∀ n,
      (X (n + 1) ω).1 = (R (n + 1) ω : ℝ) - R n ω ∧
      (X (n + 1) ω).2.1 = A (R (n + 1) ω) ω - A (R n ω) ω ∧
      (X (n + 1) ω).2.2 = V (R (n + 1) ω) ω - V (R n ω) ω)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun t => V t ω))
    (hbound : ∀ᵐ ω ∂μ, (∀ t, |A t ω| ≤ V t ω) ∧
      ∀ s t, s ≤ t → |A t ω - A s ω| ≤ V t ω - V s ω)
    (hunbounded : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, T < R n ω) :
    IIDDelayedRenewalReward.PartialRewardBound X (fun T ω => A T.toNNReal ω) μ := by
  constructor
  · intro T _
    exact hA T.toNNReal
  · intro T hT
    filter_upwards [hentry, hcycle, hmono, hbound, hunbounded] with ω he hc hm hb hu
    have hs (n : ℕ) : IIDDelayedRenewalReward.start X n ω = R n ω := by
      change (X 0 ω).1 + (∑ j ∈ Finset.range n, (X (j + 1) ω).1) = R n ω
      simp_rw [he.1, fun j => (hc j).1]
      rw [Finset.sum_range_sub (fun j => (R j ω : ℝ)) n]
      ring
    have hr (n : ℕ) : (∑ j ∈ Finset.range n, IIDDelayedRenewalReward.reward X j ω) =
        A (R n ω) ω - A (R 0 ω) ω := by
      change (∑ j ∈ Finset.range n, (X (j + 1) ω).2.1) = _
      simp_rw [fun j => (hc j).2.1]
      exact Finset.sum_range_sub (fun j => A (R j ω) ω) n
    have hreal : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT
    by_cases hbefore : T < (R 0 ω : ℝ)
    · left
      refine ⟨?_, ?_⟩
      · change T < (X 0 ω).1
        rwa [he.1]
      · change |A T.toNNReal ω| ≤ (X 0 ω).2.2
        rw [he.2]
        exact (hb.1 _).trans (hm (by exact_mod_cast (show (T.toNNReal : ℝ) ≤ (R 0 ω : ℝ) by
          rw [hreal]; exact hbefore.le)))
    · have hentryTime : R 0 ω ≤ T.toNNReal := by
        exact_mod_cast (show (R 0 ω : ℝ) ≤ (T.toNNReal : ℝ) by
          rw [hreal]; exact le_of_not_gt hbefore)
      obtain ⟨n, hn, hn1⟩ := RegenerativeOccupationBound.exists_current hentryTime (hu T.toNNReal)
      right
      refine ⟨n, ?_, ?_, ?_⟩
      · rw [hs]
        simpa only [hreal] using (show (R n ω : ℝ) ≤ (T.toNNReal : ℝ) by exact_mod_cast hn)
      · rw [hs]
        simpa only [hreal] using (show (T.toNNReal : ℝ) < (R (n + 1) ω : ℝ) by exact_mod_cast hn1)
      · rw [hr]
        change |A T.toNNReal ω - (A (R n ω) ω - A (R 0 ω) ω)| ≤
          (X 0 ω).2.2 + (X (n + 1) ω).2.2
        rw [he.2, (hc n).2.2,
          show A T.toNNReal ω - (A (R n ω) ω - A (R 0 ω) ω) =
            (A T.toNNReal ω - A (R n ω) ω) + A (R 0 ω) ω by ring]
        have hi := hb.2 (R n ω) T.toNNReal hn
        have hv := hm hn1.le
        exact (abs_add_le _ _).trans (by linarith [hb.1 (R 0 ω)])

end ItoPort.RegenerativeVariationBound
