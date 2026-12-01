import ItoPort.SwitchingLabel
import MathFin.Foundations.ItoIntegralProcessLocalMartingaleGeneral

/-!
# Repairing almost surely admissible indexed switching policies

A single ambient-measurable null envelope contains failures of positive-index
monotonicity and local finiteness. On that envelope every positive intervention
time is set to infinity and every indexed label to the original initial label.
Index zero of the time sequence is left unchanged.

The explicit condition `nullsAlg mΩ μ ≤ 𝓕 0` preserves stopping times and
stopping-time-measurable labels in the same filtration. Right continuity of the
filtration and completeness of the ambient measure are not used. One common
event preserves every original index, including simultaneous interventions
and positive-index interventions at time zero.
-/

noncomputable section

namespace ItoPort.SwitchingPolicyRepair

open MeasureTheory Filter Set
open MathFin.ItoLocalMartingale
open scoped NNReal

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The good property concerns positive switch indices only. -/
def Good (τ : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) : Prop :=
  Monotone (fun n : ℕ => τ (n + 1) ω) ∧ SwitchingCount.NoAccumulation τ ω

/-- A measurable envelope avoids any assumption that pathwise admissibility
itself is an ambient-measurable predicate. -/
def badSet (τ : ℕ → Ω → WithTop ℝ≥0) : Set Ω :=
  toMeasurable μ {ω | ¬ Good τ ω}

theorem badSet_null (τ : ℕ → Ω → WithTop ℝ≥0)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω) :
    μ (badSet (μ := μ) τ) = 0 := by
  rw [badSet, measure_toMeasurable]
  exact ae_iff.mp (hmono.and hnoacc)

theorem badSet_measurable_nulls (τ : ℕ → Ω → WithTop ℝ≥0)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω) :
    MeasurableSet[nullsAlg mΩ μ] (badSet (μ := μ) τ) :=
  MeasurableSpace.measurableSet_generateFrom
    ⟨measurableSet_toMeasurable μ _, badSet_null τ hmono hnoacc⟩

theorem good_of_not_mem_badSet (τ : ℕ → Ω → WithTop ℝ≥0) {ω : Ω}
    (hω : ω ∉ badSet (μ := μ) τ) : Good τ ω := by
  by_contra hn
  exact hω (subset_toMeasurable μ _ hn)

/-- Only positive times are repaired; the unused time at index zero is preserved. -/
def repairTime (τ : ℕ → Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if n = 0 then τ 0 ω else if ω ∈ badSet (μ := μ) τ then ⊤ else τ n ω

/-- On exceptional paths every indexed label is the original pre-switch label. -/
def repairLabel (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (n : ℕ) (ω : Ω) : Label := by
  classical
  exact if ω ∈ badSet (μ := μ) τ then ι 0 ω else ι n ω

@[simp] theorem repairTime_zero (τ : ℕ → Ω → WithTop ℝ≥0) :
    repairTime (μ := μ) τ 0 = τ 0 := by
  funext ω
  simp only [repairTime, ite_true]

@[simp] theorem repairLabel_zero (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label) :
    repairLabel (μ := μ) τ ι 0 = ι 0 := by
  funext ω
  simp only [repairLabel, ite_self]

theorem repairTime_eq_of_not_mem (τ : ℕ → Ω → WithTop ℝ≥0) {ω : Ω}
    (hω : ω ∉ badSet (μ := μ) τ) (n : ℕ) :
    repairTime (μ := μ) τ n ω = τ n ω := by
  by_cases hn : n = 0 <;> simp [repairTime, hn, hω]

theorem repairTime_eq_top_of_mem (τ : ℕ → Ω → WithTop ℝ≥0) {ω : Ω}
    (hω : ω ∈ badSet (μ := μ) τ) {n : ℕ} (hn : 1 ≤ n) :
    repairTime (μ := μ) τ n ω = ⊤ := by
  simp [repairTime, hω, show n ≠ 0 by omega]

theorem time_le_repairTime (τ : ℕ → Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) :
    τ n ω ≤ repairTime (μ := μ) τ n ω := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  · by_cases hω : ω ∈ badSet (μ := μ) τ <;> simp [repairTime, hn, hω]

/-- Positive-index monotonicity holds on every repaired path. -/
theorem repairTime_monotone (τ : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) :
    Monotone (fun n : ℕ => repairTime (μ := μ) τ (n + 1) ω) := by
  by_cases hω : ω ∈ badSet (μ := μ) τ
  · intro n m _
    simp only [repairTime_eq_top_of_mem τ hω (by omega : 1 ≤ n + 1),
      repairTime_eq_top_of_mem τ hω (by omega : 1 ≤ m + 1), le_refl]
  · simpa only [repairTime_eq_of_not_mem τ hω] using (good_of_not_mem_badSet τ hω).1

/-- Local finiteness holds on every repaired path; nullity is needed only for
its equivalence to the original policy and its filtration properties. -/
theorem repairTime_noAccumulation (τ : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) :
    SwitchingCount.NoAccumulation (repairTime (μ := μ) τ) ω := by
  by_cases hω : ω ∈ badSet (μ := μ) τ
  · intro T
    refine ⟨0, fun m _ => ?_⟩
    rw [repairTime_eq_top_of_mem τ hω (by omega : 1 ≤ m + 1)]
    exact WithTop.coe_lt_top T
  · simpa only [SwitchingCount.NoAccumulation, repairTime_eq_of_not_mem τ hω] using
      (good_of_not_mem_badSet τ hω).2

/-- The original times and labels agree on one event for every index. -/
theorem repair_ae_eq (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      repairTime (μ := μ) τ n ω = τ n ω ∧ repairLabel (μ := μ) τ ι n ω = ι n ω := by
  have hgood : ∀ᵐ ω ∂μ, ω ∉ badSet (μ := μ) τ := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using badSet_null τ hmono hnoacc
  filter_upwards [hgood] with ω hω n
  exact ⟨repairTime_eq_of_not_mem τ hω n, by simp only [repairLabel, ite_eq_right hω]⟩

/-- Countably many adjacent almost-sure orderings give one event of
positive-index monotonicity. -/
theorem ae_monotone_of_ae_succ (τ : ℕ → Ω → WithTop ℝ≥0)
    (h : ∀ n : ℕ, ∀ᵐ ω ∂μ, τ (n + 1) ω ≤ τ (n + 2) ω) :
    ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω) := by
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact monotone_nat_of_le_succ hω

theorem badSet_measurable_at_zero (𝓕 : Filtration ℝ≥0 mΩ)
    (τ : ℕ → Ω → WithTop ℝ≥0)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) :
    MeasurableSet[𝓕 0] (badSet (μ := μ) τ) :=
  hnull _ (badSet_measurable_nulls τ hmono hnoacc)

/-- Every positive repaired time is a stopping time in the same filtration. -/
theorem repairTime_isStoppingTime (𝓕 : Filtration ℝ≥0 mΩ)
    (τ : ℕ → Ω → WithTop ℝ≥0)
    (hτ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (τ n))
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) :
    ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (repairTime (μ := μ) τ n) := by
  intro n hn t
  have heq : {ω | repairTime (μ := μ) τ n ω ≤ (t : WithTop ℝ≥0)} =
      (badSet (μ := μ) τ)ᶜ ∩ {ω | τ n ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    by_cases hω : ω ∈ badSet (μ := μ) τ
    · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
        repairTime_eq_top_of_mem τ hω hn, hω, not_true_eq_false, false_and, iff_false]
      exact not_le_of_gt (WithTop.coe_lt_top t)
    · simp [repairTime_eq_of_not_mem τ hω, hω]
  rw [heq]
  exact ((𝓕.mono bot_le) _ (badSet_measurable_at_zero 𝓕 τ hmono hnoacc hnull)).compl.inter
    ((hτ n hn).measurableSet_le t)

/-- One event preserves the entire time sequence, including its unused index zero. -/
theorem repairTime_ae_eq (τ : ℕ → Ω → WithTop ℝ≥0)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, repairTime (μ := μ) τ n ω = τ n ω :=
  (repair_ae_eq τ (fun _ _ => ()) hmono hnoacc).mono fun _ hω n => (hω n).1

/-- All intervention counts agree on a common event for every finite horizon. -/
theorem count_ae_eq (τ : ℕ → Ω → WithTop ℝ≥0)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      SwitchingCount.count (repairTime (μ := μ) τ) T ω = SwitchingCount.count τ T ω := by
  filter_upwards [repairTime_ae_eq τ hmono hnoacc] with ω hω T
  have hi : SwitchingCount.indices (repairTime (μ := μ) τ) T ω =
      SwitchingCount.indices τ T ω := by
    ext n
    simp only [SwitchingCount.indices, Set.mem_ofPred_eq, hω]
  exact congrArg Set.ncard hi

/-- The repaired policy has no actual interventions on the exceptional event. -/
theorem count_eq_zero_of_mem (τ : ℕ → Ω → WithTop ℝ≥0) {ω : Ω}
    (hω : ω ∈ badSet (μ := μ) τ) (T : ℝ≥0) :
    SwitchingCount.count (repairTime (μ := μ) τ) T ω = 0 := by
  have hi : SwitchingCount.indices (repairTime (μ := μ) τ) T ω = ∅ := by
    ext n
    change (1 ≤ n ∧ repairTime (μ := μ) τ n ω ≤ (T : WithTop ℝ≥0)) ↔ False
    constructor
    · rintro ⟨hn, ht⟩
      rw [repairTime_eq_top_of_mem τ hω hn] at ht
      exact (not_le_of_gt (WithTop.coe_lt_top T)) ht
    · exact False.elim
  simp only [SwitchingCount.count, hi, Set.ncard_empty]

/-- The actual label process agrees on one event for all real times. -/
theorem process_ae_eq (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      SwitchingLabel.process (repairTime (μ := μ) τ) (repairLabel (μ := μ) τ ι) t ω =
        SwitchingLabel.process τ ι t ω := by
  filter_upwards [repair_ae_eq τ ι hmono hnoacc, count_ae_eq τ hmono hnoacc] with ω hi hc t
  simp only [SwitchingLabel.process, hc]
  exact (hi _).2

/-- Exceptional paths keep the pre-switch initial label forever. -/
theorem process_eq_initial_of_mem (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    {ω : Ω} (hω : ω ∈ badSet (μ := μ) τ) (t : ℝ≥0) :
    SwitchingLabel.process (repairTime (μ := μ) τ) (repairLabel (μ := μ) τ ι) t ω =
      ι 0 ω := by
  simp only [SwitchingLabel.process, repairLabel, ite_eq_left hω]

section Labels

variable [MeasurableSpace Label]

/-- Initial-label measurability is preserved exactly, rather than merely almost surely. -/
theorem repairLabel_zero_measurable (𝓕 : Filtration ℝ≥0 mΩ)
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (hι0 : Measurable[𝓕 0] (ι 0)) :
    Measurable[𝓕 0] (repairLabel (μ := μ) τ ι 0) := by
  simpa only [repairLabel_zero] using hι0

/-- Delaying a time to infinity only enlarges its stopped sigma algebra.
Together with the initial null-set condition this proves label measurability. -/
theorem repairLabel_measurable (𝓕 : Filtration ℝ≥0 mΩ)
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (hτ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (τ n))
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (hι0 : Measurable[𝓕 0] (ι 0))
    (hι : ∀ n (hn : 1 ≤ n), Measurable[(hτ n hn).measurableSpace] (ι n))
    (n : ℕ) (hn : 1 ≤ n) :
    Measurable[(repairTime_isStoppingTime 𝓕 τ hτ hmono hnoacc hnull n hn).measurableSpace]
      (repairLabel (μ := μ) τ ι n) := by
  classical
  let hρ := repairTime_isStoppingTime 𝓕 τ hτ hmono hnoacc hnull n hn
  have h0 : 𝓕 0 ≤ hρ.measurableSpace :=
    hρ.le_measurableSpace_of_const_le (fun _ => bot_le)
  apply Measurable.ite (h0 _ (badSet_measurable_at_zero 𝓕 τ hmono hnoacc hnull))
  · exact hι0.mono h0 le_rfl
  · exact (hι n hn).mono
      ((hτ n hn).measurableSpace_mono hρ (time_le_repairTime τ n)) le_rfl

/-- The actual repaired post-switch label process is adapted to the original filtration. -/
theorem repaired_process_adapted (𝓕 : Filtration ℝ≥0 mΩ)
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (hτ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (τ n))
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (hι0 : Measurable[𝓕 0] (ι 0))
    (hι : ∀ n (hn : 1 ≤ n), Measurable[(hτ n hn).measurableSpace] (ι n)) :
    Adapted 𝓕 (SwitchingLabel.process (repairTime (μ := μ) τ) (repairLabel (μ := μ) τ ι)) :=
  SwitchingLabel.adapted_process _ _ 𝓕
    (repairTime_isStoppingTime 𝓕 τ hτ hmono hnoacc hnull)
    (repairLabel_zero_measurable 𝓕 τ ι hι0)
    (repairLabel_measurable 𝓕 τ ι hτ hmono hnoacc hnull hι0 hι)
    (repairTime_monotone τ) (repairTime_noAccumulation τ)

/-- Concrete bridge from almost-sure indexed admissibility to the all-path
premises of the existing counting, label and telescoping theorems. -/
theorem exists_repaired_policy (𝓕 : Filtration ℝ≥0 mΩ)
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (hτ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (τ n))
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ᵐ ω ∂μ, SwitchingCount.NoAccumulation τ ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (hι0 : Measurable[𝓕 0] (ι 0))
    (hι : ∀ n (hn : 1 ≤ n), Measurable[(hτ n hn).measurableSpace] (ι n)) :
    ∃ (ρ : ℕ → Ω → WithTop ℝ≥0) (κ : ℕ → Ω → Label)
      (hρ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (ρ n)),
      ρ 0 = τ 0 ∧ κ 0 = ι 0 ∧
      (∀ ω, Monotone (fun n : ℕ => ρ (n + 1) ω)) ∧
      (∀ ω, SwitchingCount.NoAccumulation ρ ω) ∧
      Measurable[𝓕 0] (κ 0) ∧
      (∀ n (hn : 1 ≤ n), Measurable[(hρ n hn).measurableSpace] (κ n)) ∧
      Adapted 𝓕 (SwitchingLabel.process ρ κ) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, ρ n ω = τ n ω ∧ κ n ω = ι n ω) ∧
      (∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
        SwitchingCount.count ρ T ω = SwitchingCount.count τ T ω ∧
        SwitchingLabel.process ρ κ T ω = SwitchingLabel.process τ ι T ω) := by
  refine ⟨repairTime (μ := μ) τ, repairLabel (μ := μ) τ ι,
    repairTime_isStoppingTime 𝓕 τ hτ hmono hnoacc hnull,
    repairTime_zero τ, repairLabel_zero τ ι, repairTime_monotone τ,
    repairTime_noAccumulation τ, repairLabel_zero_measurable 𝓕 τ ι hι0,
    repairLabel_measurable 𝓕 τ ι hτ hmono hnoacc hnull hι0 hι,
    repaired_process_adapted 𝓕 τ ι hτ hmono hnoacc hnull hι0 hι,
    repair_ae_eq τ ι hmono hnoacc, ?_⟩
  filter_upwards [count_ae_eq τ hmono hnoacc, process_ae_eq τ ι hmono hnoacc] with ω hc hp T
  exact ⟨hc T, hp T⟩

end Labels

end ItoPort.SwitchingPolicyRepair
