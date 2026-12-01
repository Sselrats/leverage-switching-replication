import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Process.Stopping
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

/-!
# Counts of locally finite indexed switching times

Switches are indexed by the positive natural numbers. Thus `τ 0` is ignored,
and every index with `τ n ≤ T` is charged, including indices at time zero and
several indices with the same switching time.

`count` is the natural cardinality of this actual index set. It is measurable
without a finiteness premise; on the exceptional paths where the set is
infinite it is assigned zero by `Set.ncard`. All pathwise cardinality,
monotonicity, and chronological-prefix conclusions use local finiteness.
The manuscript's separate almost-sure finiteness statements for each horizon
are upgraded to one common event by a countable integer-horizon argument.

This module constructs counts and indexed jump sums, not the state process,
the switching-label process, or an Itô verification formula. Index truncation
is deliberately distinguished from stopping at the time of the last retained
index: coincident later switches can occur at exactly that same time.
-/

noncomputable section

namespace ItoPort.SwitchingCount

open MeasureTheory Set
open scoped NNReal

variable {Ω : Type*}

/-- The actual positive indices of all interventions by the closed horizon. -/
def indices (τ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) : Set ℕ :=
  {n | 1 ≤ n ∧ τ n ω ≤ (T : WithTop ℝ≥0)}

/-- The finite-valued count, with zero assigned to infinite exceptional sets. -/
def count (τ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) : ℕ :=
  (indices τ T ω).ncard

/-- Eventually every positive switch index lies after each finite horizon.
No strict separation between successive times is imposed. -/
def NoAccumulation (τ : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) : Prop :=
  ∀ T : ℝ≥0, ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
    (T : WithTop ℝ≥0) < τ (m + 1) ω

theorem indices_mono (τ : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) :
    Monotone (fun T => indices τ T ω) := by
  intro S T hST n hn
  exact ⟨hn.1, hn.2.trans (WithTop.coe_le_coe.mpr hST)⟩

theorem finite_indices {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (h : NoAccumulation τ ω) (T : ℝ≥0) : (indices τ T ω).Finite := by
  obtain ⟨N, hN⟩ := h T
  apply (Set.finite_Iic N).subset
  intro n hn
  change n ≤ N
  by_contra hle
  have hm : N ≤ n - 1 := by omega
  have hn' : n - 1 + 1 = n := by have := hn.1; omega
  have hafter := hN (n - 1) hm
  rw [hn'] at hafter
  exact (not_lt_of_ge hn.2) hafter

theorem noAccumulation_iff_finite_indices
    (τ : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) :
    NoAccumulation τ ω ↔ ∀ T, (indices τ T ω).Finite := by
  constructor
  · exact fun h T => finite_indices h T
  · intro h T
    obtain ⟨N, hN⟩ := (h T).bddAbove
    refine ⟨N, fun m hm => ?_⟩
    apply lt_of_not_ge
    intro hle
    have : m + 1 ≤ N := hN ⟨by omega, hle⟩
    omega

/-- Count monotonicity needs no ordering of the indexed times, only local
finiteness. In particular it is valid on the common admissibility event. -/
theorem count_monotone {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (h : NoAccumulation τ ω) : Monotone (fun T => count τ T ω) := by
  intro S T hST
  exact Set.ncard_le_ncard (indices_mono τ ω hST) (finite_indices h T)

section Measurability

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Measurability uses only the closed-horizon events; this also works in the
time-`T` sigma algebra of any filtration. -/
theorem measurable_count_of_events (τ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (hτ : ∀ n, 1 ≤ n → MeasurableSet {ω | τ n ω ≤ (T : WithTop ℝ≥0)}) :
    Measurable (count τ T) := by
  apply measurable_ncard.comp
  apply measurable_set_iff.mpr
  intro n
  apply measurableSet_setOfPred.mp
  by_cases hn : 1 ≤ n
  · simpa only [indices, Set.mem_ofPred_eq, hn, true_and] using hτ n hn
  · simp [indices, hn]

theorem measurable_count (τ : ℕ → Ω → WithTop ℝ≥0)
    (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (T : ℝ≥0) :
    Measurable (count τ T) := by
  apply measurable_count_of_events τ T
  intro n hn
  exact measurableSet_le (hτ n hn) measurable_const

/-- A count built from stopping times is measurable at the horizon itself. -/
theorem measurable_count_at (τ : ℕ → Ω → WithTop ℝ≥0)
    (𝓕 : Filtration ℝ≥0 mΩ) (hτ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (τ n))
    (T : ℝ≥0) : @Measurable Ω ℕ (𝓕 T) _ (count τ T) :=
  measurable_count_of_events τ T (fun n hn => (hτ n hn).measurableSet_le T)

theorem measurable_count_of_stoppingTime (τ : ℕ → Ω → WithTop ℝ≥0)
    (𝓕 : Filtration ℝ≥0 mΩ) (hτ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (τ n))
    (T : ℝ≥0) : Measurable (count τ T) :=
  (measurable_count_at τ 𝓕 hτ T).mono (𝓕.le T) le_rfl

/-- The manuscript's one-null-set-per-horizon condition implies one common
event of local finiteness, using only the integer horizons. -/
theorem ae_noAccumulation_of_ae_finite_indices
    (τ : ℕ → Ω → WithTop ℝ≥0)
    (hfinite : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ, (indices τ T ω).Finite) :
    ∀ᵐ ω ∂μ, NoAccumulation τ ω := by
  have hn : ∀ᵐ ω ∂μ, ∀ k : ℕ, (indices τ (k : ℝ≥0) ω).Finite :=
    ae_all_iff.mpr (fun k => hfinite k)
  filter_upwards [hn] with ω hω
  apply (noAccumulation_iff_finite_indices τ ω).mpr
  intro T
  obtain ⟨k, hk⟩ := exists_nat_gt (T : ℝ)
  have hTk : T ≤ (k : ℝ≥0) := by exact_mod_cast hk.le
  exact (hω k).subset (indices_mono τ ω hTk)

theorem ae_count_monotone {τ : ℕ → Ω → WithTop ℝ≥0}
    (h : ∀ᵐ ω ∂μ, NoAccumulation τ ω) :
    ∀ᵐ ω ∂μ, Monotone (fun T => count τ T ω) :=
  h.mono (fun _ hω => count_monotone hω)

end Measurability

/-- The actual finite set of switched indices, empty only when the hit set is
infinite. On admissible paths it contains every switch, including repeats in
time and interventions at zero. -/
def events (τ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) : Finset ℕ := by
  classical
  exact if h : (indices τ T ω).Finite then h.toFinset else ∅

theorem mem_events {τ : ℕ → Ω → WithTop ℝ≥0} {T : ℝ≥0} {ω : Ω}
    (h : (indices τ T ω).Finite) (n : ℕ) :
    n ∈ events τ T ω ↔ 1 ≤ n ∧ τ n ω ≤ (T : WithTop ℝ≥0) := by
  simp only [events, dite_eq_left h, Set.Finite.mem_toFinset]
  rfl

theorem events_card (τ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    (events τ T ω).card = count τ T ω := by
  by_cases h : (indices τ T ω).Finite
  · simp [events, h, count, Set.ncard_eq_toFinset_card _ h]
  · simp [events, h, count, Set.Infinite.ncard h]

/-- Sum over the actual intervention indices, not over distinct switch times. -/
def jumpSum (τ : ℕ → Ω → WithTop ℝ≥0) (J : ℕ → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ n ∈ events τ T ω, J n ω

theorem jumpSum_const (τ : ℕ → Ω → WithTop ℝ≥0) (c : ℝ)
    (T : ℝ≥0) (ω : Ω) :
    jumpSum τ (fun _ _ => c) T ω = c * (count τ T ω : ℝ) := by
  simp [jumpSum, events_card, mul_comm]

theorem jumpSum_le_count_mul {τ : ℕ → Ω → WithTop ℝ≥0}
    {J : ℕ → Ω → ℝ} {T : ℝ≥0} {ω : Ω} {c : ℝ}
    (hfinite : (indices τ T ω).Finite)
    (hJ : ∀ n ∈ indices τ T ω, J n ω ≤ c) :
    jumpSum τ J T ω ≤ c * (count τ T ω : ℝ) := by
  rw [← jumpSum_const τ c T ω]
  exact Finset.sum_le_sum (fun n hn => hJ n ((mem_events hfinite n).mp hn))

/-- For a nondecreasing switching sequence the actual indices form a prefix.
The ordering is required only from `τ 1` onward, with no condition on `τ 0`. -/
theorem indices_eq_Ioc {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : NoAccumulation τ ω) (T : ℝ≥0) :
    indices τ T ω = Set.Ioc 0 (count τ T ω) := by
  classical
  obtain ⟨N, hN⟩ := hnoacc T
  have hex : ∃ m : ℕ, (T : WithTop ℝ≥0) < τ (m + 1) ω :=
    ⟨N, hN N le_rfl⟩
  have heq : indices τ T ω = Set.Ioc 0 (Nat.find hex) := by
    ext n
    constructor
    · intro hn
      refine ⟨by have := hn.1; omega, ?_⟩
      by_contra hnle
      have hmn : Nat.find hex ≤ n - 1 := by omega
      have heq' : n - 1 + 1 = n := by have := hn.1; omega
      have horder := hmono hmn
      change τ (Nat.find hex + 1) ω ≤ τ (n - 1 + 1) ω at horder
      rw [heq'] at horder
      exact (not_lt_of_ge hn.2) ((Nat.find_spec hex).trans_le horder)
    · intro hn
      have hpos : 1 ≤ n := by have := hn.1; omega
      have hlt : n - 1 < Nat.find hex := by have := hn.2; omega
      have hnot := Nat.find_min hex hlt
      have heq' : n - 1 + 1 = n := by omega
      rw [heq'] at hnot
      exact ⟨hpos, le_of_not_gt hnot⟩
  have hc : count τ T ω = Nat.find hex := by
    unfold count
    rw [heq, ← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero]
  simpa only [hc] using heq

theorem events_eq_Ioc {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : NoAccumulation τ ω) (T : ℝ≥0) :
    events τ T ω = Finset.Ioc 0 (count τ T ω) := by
  ext n
  rw [mem_events (finite_indices hnoacc T)]
  change n ∈ indices τ T ω ↔ _
  rw [indices_eq_Ioc hmono hnoacc T]
  simp

/-- This chronological sum retains each index even when adjacent times agree. -/
theorem jumpSum_eq_prefix {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : NoAccumulation τ ω) (J : ℕ → Ω → ℝ) (T : ℝ≥0) :
    jumpSum τ J T ω = ∑ n ∈ Finset.Ioc 0 (count τ T ω), J n ω := by
  rw [jumpSum, events_eq_Ioc hmono hnoacc T]

private theorem sum_Ioc_increment (V : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (V n - V (n - 1))) = V N - V 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih]
    simp

/-- Indexwise increments telescope across simultaneous and time-zero switches.
This is an algebraic label-sequence identity, not a time-stopped label rule. -/
theorem jumpSum_telescope {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : NoAccumulation τ ω) (V : ℕ → Ω → ℝ) (T : ℝ≥0) :
    jumpSum τ (fun n ω => V n ω - V (n - 1) ω) T ω =
      V (count τ T ω) ω - V 0 ω := by
  rw [jumpSum_eq_prefix hmono hnoacc]
  exact sum_Ioc_increment (fun n => V n ω) _

/-- The switches among the first `m` positive indices. This is an actual
finite-set construction, even on paths without local finiteness. -/
def truncatedEvents (τ : ℕ → Ω → WithTop ℝ≥0) (m : ℕ)
    (T : ℝ≥0) (ω : Ω) : Finset ℕ := by
  classical
  exact (Finset.Ioc 0 m).filter (fun n => τ n ω ≤ (T : WithTop ℝ≥0))

def truncatedCount (τ : ℕ → Ω → WithTop ℝ≥0) (m : ℕ)
    (T : ℝ≥0) (ω : Ω) : ℕ :=
  (truncatedEvents τ m T ω).card

theorem mem_truncatedEvents (τ : ℕ → Ω → WithTop ℝ≥0) (m : ℕ)
    (T : ℝ≥0) (ω : Ω) (n : ℕ) :
    n ∈ truncatedEvents τ m T ω ↔
      1 ≤ n ∧ n ≤ m ∧ τ n ω ≤ (T : WithTop ℝ≥0) := by
  simp only [truncatedEvents, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hn, hm⟩, ht⟩
    exact ⟨by omega, hm, ht⟩
  · rintro ⟨hn, hm, ht⟩
    exact ⟨⟨by omega, hm⟩, ht⟩

theorem truncatedEvents_eq_Ioc {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : NoAccumulation τ ω) (m : ℕ) (T : ℝ≥0) :
    truncatedEvents τ m T ω = Finset.Ioc 0 (min (count τ T ω) m) := by
  ext n
  rw [mem_truncatedEvents]
  have hh : (1 ≤ n ∧ τ n ω ≤ (T : WithTop ℝ≥0)) ↔
      0 < n ∧ n ≤ count τ T ω := by
    change n ∈ indices τ T ω ↔ n ∈ Set.Ioc 0 (count τ T ω)
    rw [indices_eq_Ioc hmono hnoacc T]
  simp only [Finset.mem_Ioc, le_min_iff]
  constructor
  · rintro ⟨hn, hm, ht⟩
    have hp := hh.mp ⟨hn, ht⟩
    exact ⟨hp.1, hp.2, hm⟩
  · rintro ⟨hn, hc, hm⟩
    have hp := hh.mpr ⟨hn, hc⟩
    exact ⟨hp.1, hm, hp.2⟩

/-- The first-`m`-index truncation has `min N_T m` switches. In particular this
does not assert that stopping the full policy at `τ m` retains only `m`
indices when several interventions occur simultaneously. -/
theorem truncatedCount_eq_min {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : NoAccumulation τ ω) (m : ℕ) (T : ℝ≥0) :
    truncatedCount τ m T ω = min (count τ T ω) m := by
  rw [truncatedCount, truncatedEvents_eq_Ioc hmono hnoacc, Nat.card_Ioc, Nat.sub_zero]

end ItoPort.SwitchingCount
