import Mathlib.Probability.StrongLaw

/-!
# The cycle-index reward/time law from the actual strong law

For independent identically distributed integrable cycle pairs `(time,reward)`,
with positive expected cycle time, the cumulative time diverges and the ratio
of cumulative reward to cumulative time converges almost surely to the ratio
of expectations. Independence between time and reward *within* one cycle is
not required. The main results apply mathlib's proved strong law, rather than
assuming its convergence conclusions. The positive-time version also derives
positivity of the expectation and strict increase of cumulative time.

This is only a theorem at completed-cycle indices. It does not construct CIR
cycle laws, prove their independence or moments, control a renewal age or an
unfinished-cycle reward at arbitrary deterministic times, or justify exchanging
a limit and an expectation. In particular it does not yet identify the paper's
`liminf_T E[reward_T]/T` objective with this almost-sure cycle-endpoint limit.
-/

noncomputable section
namespace Switching.RenewalReward

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

variable {Ω : Type*}

/-- Sum over the first `n` completed cycles; the empty sum is zero. -/
def partialSum (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i ω

@[simp] theorem partialSum_zero (X : ℕ → Ω → ℝ) (ω : Ω) :
    partialSum X 0 ω = 0 := by simp [partialSum]

theorem partialSum_succ (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X (n + 1) ω = partialSum X n ω + X n ω := by
  exact Finset.sum_range_succ (fun i => X i ω) n

theorem partialSum_strictMono (X : ℕ → Ω → ℝ) {ω : Ω}
    (hpos : ∀ n, 0 < X n ω) : StrictMono (fun n => partialSum X n ω) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [partialSum_succ]
  exact lt_add_of_pos_right _ (hpos n)

/-- The ratio of two cumulative sums equals the ratio of their sample averages,
including the empty-sum convention at `n=0`. -/
theorem partialSum_ratio_eq (T R : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum R n ω / partialSum T n ω =
      (partialSum R n ω / (n : ℝ)) / (partialSum T n ω / (n : ℝ)) := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn) _ _).symm

/-- Positive-time growth is a consequence of a positive limiting sample mean. -/
theorem cumulative_time_tendsto_atTop (T : ℕ → Ω → ℝ) {ω : Ω} {m : ℝ}
    (hm : 0 < m)
    (hmean : Tendsto (fun n => partialSum T n ω / (n : ℝ)) atTop (𝓝 m)) :
    Tendsto (fun n => partialSum T n ω) atTop atTop := by
  have ht := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_mul_pos hm hmean
  have heq : (fun n : ℕ => (n : ℝ) * (partialSum T n ω / (n : ℝ))) =
      (fun n => partialSum T n ω) := by
    funext n
    by_cases hn : n = 0
    · simp [hn]
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
  rwa [heq] at ht

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- A pairwise-independent, identically distributed cycle-time/reward law.
The two coordinates may have any dependence on one another. -/
theorem ratio_ae_of_pairwise (T R : ℕ → Ω → ℝ)
    (hT : Integrable (T 0) μ) (hR : Integrable (R 0) μ)
    (hTind : Pairwise (fun i j => T i ⟂ᵢ[μ] T j))
    (hRind : Pairwise (fun i j => R i ⟂ᵢ[μ] R j))
    (hTid : ∀ n, IdentDistrib (T n) (T 0) μ μ)
    (hRid : ∀ n, IdentDistrib (R n) (R 0) μ μ)
    (hmean : 0 < ∫ ω, T 0 ω ∂μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => partialSum T n ω) atTop atTop ∧
      Tendsto (fun n => partialSum R n ω / partialSum T n ω) atTop
        (𝓝 ((∫ ω, R 0 ω ∂μ) / (∫ ω, T 0 ω ∂μ))) := by
  filter_upwards [strong_law_ae_real T hT hTind hTid,
    strong_law_ae_real R hR hRind hRid] with ω ht hr
  change Tendsto (fun n => partialSum T n ω / (n : ℝ)) atTop _ at ht
  change Tendsto (fun n => partialSum R n ω / (n : ℝ)) atTop _ at hr
  refine ⟨cumulative_time_tendsto_atTop T hmean ht, ?_⟩
  apply (hr.div ht hmean.ne').congr'
  exact Eventually.of_forall fun n => (partialSum_ratio_eq T R n ω).symm

/-- Independent cycle pairs suffice. No within-cycle independence is assumed. -/
theorem iid_cycle_ratio_ae (X : ℕ → Ω → ℝ × ℝ)
    (hT : Integrable (fun ω => (X 0 ω).1) μ)
    (hR : Integrable (fun ω => (X 0 ω).2) μ)
    (hind : iIndepFun X μ) (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : 0 < ∫ ω, (X 0 ω).1 ∂μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => partialSum (fun i ω => (X i ω).1) n ω) atTop atTop ∧
      Tendsto (fun n => partialSum (fun i ω => (X i ω).2) n ω /
        partialSum (fun i ω => (X i ω).1) n ω) atTop
        (𝓝 ((∫ ω, (X 0 ω).2 ∂μ) / (∫ ω, (X 0 ω).1 ∂μ))) := by
  apply ratio_ae_of_pairwise (fun i ω => (X i ω).1) (fun i ω => (X i ω).2) hT hR
  · intro i j hij
    exact (hind.indepFun hij).comp measurable_fst measurable_fst
  · intro i j hij
    exact (hind.indepFun hij).comp measurable_snd measurable_snd
  · intro n
    exact (hid n).comp measurable_fst
  · intro n
    exact (hid n).comp measurable_snd
  · exact hmean

/-- An integrable strictly positive random time has positive expectation. -/
theorem mean_pos_of_ae_pos [IsProbabilityMeasure μ] {T : Ω → ℝ}
    (hT : Integrable T μ) (hpos : ∀ᵐ ω ∂μ, 0 < T ω) : 0 < ∫ ω, T ω ∂μ := by
  have hnonneg : 0 ≤ᵐ[μ] T := hpos.mono fun _ h => h.le
  have hnonzero : (∫ ω, T ω ∂μ) ≠ 0 := by
    intro hz
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hT).mp hz
    have hfalse : ∀ᵐ ω ∂μ, False := by
      filter_upwards [hpos, hae] with ω hp hz
      exact (ne_of_gt hp) hz
    have hzμ : μ = 0 := by simpa using hfalse
    have hm := congrArg (fun ν : Measure Ω => ν Set.univ) hzμ
    simp at hm
  exact lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) hnonzero.symm

/-- Positive i.i.d. cycle times give strictly increasing, nonexplosive cycle
endpoints and the reward/time ratio law, with no assumed SLLN conclusion. -/
theorem iid_positive_cycle_ratio_ae [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ × ℝ)
    (hT : Integrable (fun ω => (X 0 ω).1) μ)
    (hR : Integrable (fun ω => (X 0 ω).2) μ)
    (hind : iIndepFun X μ) (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hpos : ∀ᵐ ω ∂μ, 0 < (X 0 ω).1) :
    ∀ᵐ ω ∂μ,
      StrictMono (fun n => partialSum (fun i ω => (X i ω).1) n ω) ∧
      Tendsto (fun n => partialSum (fun i ω => (X i ω).1) n ω) atTop atTop ∧
      Tendsto (fun n => partialSum (fun i ω => (X i ω).2) n ω /
        partialSum (fun i ω => (X i ω).1) n ω) atTop
        (𝓝 ((∫ ω, (X 0 ω).2 ∂μ) / (∫ ω, (X 0 ω).1 ∂μ))) := by
  have hall : ∀ᵐ ω ∂μ, ∀ n, 0 < (X n ω).1 := by
    rw [ae_all_iff]
    intro n
    exact ((hid n).comp measurable_fst).symm.ae_snd (p := fun t : ℝ => 0 < t)
      measurableSet_Ioi hpos
  filter_upwards [hall, iid_cycle_ratio_ae X hT hR hind hid (mean_pos_of_ae_pos hT hpos)] with ω hp hh
  exact ⟨partialSum_strictMono _ hp, hh⟩

end Switching.RenewalReward
end
