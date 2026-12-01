import ItoPort.SwitchingCount
import Mathlib.Topology.Order.Cadlag

/-!
# Actual labels selected by locally finite switching indices

The label after all interventions at time `t` is `ι (count τ t)`. In particular,
coincident interventions select the last index at that time, while the count
continues to charge every index. The label `ι 0` is the pre-intervention initial
label; it need not equal the post-intervention label at time zero.

Ordinary joint measurability is derived directly from the measurable indexed
times and labels. Adaptedness uses the actual stopping-time sigma algebras,
monotone positive-index times, and local finiteness on every path. The path
regularity statements prove local constancy to the right and existence of
left limits; no null-set repair or predictable left-label process is assumed.
-/

noncomputable section

namespace ItoPort.SwitchingLabel

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal Topology

variable {Ω Label : Type*}

/-- The actual label after every intervention indexed by the closed horizon. -/
def process (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (t : ℝ≥0) (ω : Ω) : Label :=
  ι (SwitchingCount.count τ t ω) ω

/-- First-`m`-index truncation, rather than stopping at the possibly coincident
time `τ m`. -/
def truncatedProcess (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (m : ℕ) (t : ℝ≥0) (ω : Ω) : Label :=
  ι (SwitchingCount.truncatedCount τ m t ω) ω

theorem truncatedProcess_eq_min {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (m : ℕ) (t : ℝ≥0) :
    truncatedProcess τ ι m t ω = ι (min (SwitchingCount.count τ t ω) m) ω := by
  rw [truncatedProcess, SwitchingCount.truncatedCount_eq_min hmono hnoacc]

section Measurability

variable {mΩ : MeasurableSpace Ω} [MeasurableSpace Label]

/-- Joint measurability of the actual count for ordinary time × sample space.
Finiteness is not needed for its globally defined `ncard` representative. -/
theorem measurable_uncurry_count (τ : ℕ → Ω → WithTop ℝ≥0)
    (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) :
    Measurable (Function.uncurry (SwitchingCount.count τ)) := by
  apply measurable_ncard.comp
  apply measurable_set_iff.mpr
  intro n
  apply measurableSet_setOfPred.mp
  by_cases hn : 1 ≤ n
  · have hm : Measurable (fun z : ℝ≥0 × Ω => (z.1 : WithTop ℝ≥0)) := by
      fun_prop
    simpa only [SwitchingCount.indices, Set.mem_ofPred_eq, hn, true_and,
      Function.comp_apply] using
      (measurableSet_le ((hτ n hn).comp measurable_snd) hm)
  · simp [SwitchingCount.indices, hn]

/-- Actual label selection is ordinarily jointly measurable. This theorem
does not substitute an assumed joint-measurability conclusion. -/
theorem measurable_uncurry_process (τ : ℕ → Ω → WithTop ℝ≥0)
    (ι : ℕ → Ω → Label) (hτ : ∀ n, 1 ≤ n → Measurable (τ n))
    (hι : ∀ n, Measurable (ι n)) :
    Measurable (Function.uncurry (process τ ι)) := by
  have hm : Measurable (fun z : ℕ × Ω => ι z.1 z.2) :=
    measurable_from_prod_countable_right hι
  exact hm.comp ((measurable_uncurry_count τ hτ).prodMk measurable_snd)

/-- Stopping-time-measurable labels and an initially measurable label supply
the ambient measurability required by the ordinary product theorem. -/
theorem measurable_uncurry_process_of_stoppingTime
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (𝓕 : Filtration ℝ≥0 mΩ) (hτ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (τ n))
    (hι0 : Measurable[𝓕 0] (ι 0))
    (hι : ∀ n (hn : 1 ≤ n), Measurable[(hτ n hn).measurableSpace] (ι n)) :
    Measurable (Function.uncurry (process τ ι)) := by
  apply measurable_uncurry_process τ ι
  · exact fun n hn => (hτ n hn).measurable'
  · intro n
    cases n with
    | zero => exact hι0.mono (𝓕.le 0) le_rfl
    | succ n =>
      exact (hι (n + 1) (by omega)).mono
        (hτ (n + 1) (by omega)).measurableSpace_le le_rfl

/-- The actual count partition localizes each stopping-time-measurable label
to the horizon's sigma algebra. No independence of policy and state is used. -/
theorem adapted_process
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (𝓕 : Filtration ℝ≥0 mΩ) (hτ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (τ n))
    (hι0 : Measurable[𝓕 0] (ι 0))
    (hι : ∀ n (hn : 1 ≤ n), Measurable[(hτ n hn).measurableSpace] (ι n))
    (hmono : ∀ ω, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ ω, SwitchingCount.NoAccumulation τ ω) :
    Adapted 𝓕 (process τ ι) := by
  intro t s hs
  have heq : (process τ ι t) ⁻¹' s =
      ⋃ n : ℕ, {ω | SwitchingCount.count τ t ω = n} ∩ (ι n ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, process, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨SwitchingCount.count τ t ω, rfl, h⟩
    · rintro ⟨n, hn, hιn⟩
      simpa only [hn] using hιn
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  have hcount : MeasurableSet[𝓕 t] {ω | SwitchingCount.count τ t ω = n} :=
    measurableSet_eq_fun (SwitchingCount.measurable_count_at τ 𝓕 hτ t) measurable_const
  cases n with
  | zero =>
    exact hcount.inter (((hι0.mono (𝓕.mono (zero_le : 0 ≤ t)) le_rfl)) hs)
  | succ n =>
    have hst : MeasurableSet[𝓕 t]
        ((ι (n + 1) ⁻¹' s) ∩ {ω | τ (n + 1) ω ≤ (t : WithTop ℝ≥0)}) :=
      ((hι (n + 1) (by omega)) hs).2 t
    have heq' : {ω | SwitchingCount.count τ t ω = n + 1} ∩ (ι (n + 1) ⁻¹' s) =
        {ω | SwitchingCount.count τ t ω = n + 1} ∩
          ((ι (n + 1) ⁻¹' s) ∩ {ω | τ (n + 1) ω ≤ (t : WithTop ℝ≥0)}) := by
      ext ω
      constructor
      · rintro ⟨hc, hi⟩
        have hn : n + 1 ∈ SwitchingCount.indices τ t ω := by
          rw [SwitchingCount.indices_eq_Ioc (hmono ω) (hnoacc ω) t, hc]
          exact ⟨by omega, le_rfl⟩
        exact ⟨hc, hi, hn.2⟩
      · rintro ⟨hc, hi, _⟩
        exact ⟨hc, hi⟩
    rw [heq']
    exact hcount.inter hst

theorem stronglyAdapted_process [TopologicalSpace Label] [OpensMeasurableSpace Label]
    [PseudoMetrizableSpace Label] [SecondCountableTopology Label]
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (𝓕 : Filtration ℝ≥0 mΩ) (hτ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (τ n))
    (hι0 : Measurable[𝓕 0] (ι 0))
    (hι : ∀ n (hn : 1 ≤ n), Measurable[(hτ n hn).measurableSpace] (ι n))
    (hmono : ∀ ω, Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : ∀ ω, SwitchingCount.NoAccumulation τ ω) :
    StronglyAdapted 𝓕 (process τ ι) :=
  (adapted_process τ ι 𝓕 hτ hι0 hι hmono hnoacc).stronglyAdapted

end Measurability

/-- The next uncounted positive index lies strictly after the current horizon,
even when several of the already-counted indices have the same time. -/
theorem next_time_gt {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < τ (SwitchingCount.count τ t ω + 1) ω := by
  apply lt_of_not_ge
  intro hle
  have hm : SwitchingCount.count τ t ω + 1 ∈ SwitchingCount.indices τ t ω :=
    ⟨by omega, hle⟩
  rw [SwitchingCount.indices_eq_Ioc hmono hnoacc t] at hm
  have := hm.2
  omega

/-- Actual local constancy of the count to the right, including at zero. -/
theorem count_locally_constant_right {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (t : ℝ≥0) :
    ∃ b : ℝ≥0, t < b ∧ ∀ s ∈ Set.Icc t b,
      SwitchingCount.count τ s ω = SwitchingCount.count τ t ω := by
  have hnext := next_time_gt hmono hnoacc t
  obtain ⟨b, htb, hbnext⟩ : ∃ b : ℝ≥0,
      t < b ∧ (b : WithTop ℝ≥0) < τ (SwitchingCount.count τ t ω + 1) ω := by
    cases he : τ (SwitchingCount.count τ t ω + 1) ω with
    | top => exact ⟨t + 1, by simp, WithTop.coe_lt_top (t + 1)⟩
    | coe r =>
      have htr : t < r := WithTop.coe_lt_coe.mp (he ▸ hnext)
      obtain ⟨b, htb, hbr⟩ := exists_between htr
      exact ⟨b, htb, WithTop.coe_lt_coe.mpr hbr⟩
  refine ⟨b, htb, fun s hs => le_antisymm ?_ (SwitchingCount.count_monotone hnoacc hs.1)⟩
  by_contra hle
  have hn : SwitchingCount.count τ t ω + 1 ∈ SwitchingCount.indices τ s ω := by
    rw [SwitchingCount.indices_eq_Ioc hmono hnoacc s]
    exact ⟨by omega, by omega⟩
  have hlt : (s : WithTop ℝ≥0) < τ (SwitchingCount.count τ t ω + 1) ω :=
    (WithTop.coe_le_coe.mpr hs.2).trans_lt hbnext
  exact (not_lt_of_ge hn.2) hlt

theorem process_locally_constant_right {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (t : ℝ≥0) :
    ∃ b : ℝ≥0, t < b ∧ ∀ s ∈ Set.Icc t b,
      process τ ι s ω = process τ ι t ω := by
  obtain ⟨b, hb, heq⟩ := count_locally_constant_right hmono hnoacc t
  exact ⟨b, hb, fun s hs => congrArg (fun n => ι n ω) (heq s hs)⟩

theorem process_rightContinuous [TopologicalSpace Label]
    {τ : ℕ → Ω → WithTop ℝ≥0} (ι : ℕ → Ω → Label) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) :
    IsRightContinuous (fun t => process τ ι t ω) := by
  intro t
  obtain ⟨b, hb, heq⟩ := process_locally_constant_right ι hmono hnoacc t
  apply (continuousWithinAt_const :
    ContinuousWithinAt (fun _ : ℝ≥0 => process τ ι t ω) (Ioi t) t).congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hb)] with s hs hsb
    exact heq s ⟨hs.le, hsb.le⟩
  · rfl

/-- Count monotonicity yields a genuine finite left limit; composing the
natural-valued limit with the indexed labels gives the actual label limit. -/
theorem process_has_left_limits [TopologicalSpace Label]
    {τ : ℕ → Ω → WithTop ℝ≥0} (ι : ℕ → Ω → Label) {ω : Ω}
    (hnoacc : SwitchingCount.NoAccumulation τ ω) :
    ∀ t : ℝ≥0, ∃ l : Label,
      Tendsto (fun s => process τ ι s ω) (𝓝[<] t) (𝓝 l) := by
  intro t
  have ht := (SwitchingCount.count_monotone hnoacc).tendsto_nhdsLT t
  exact ⟨_, (continuous_of_discreteTopology :
    Continuous (fun n : ℕ => ι n ω)).continuousAt.tendsto.comp ht⟩

theorem process_cadlag [TopologicalSpace Label]
    {τ : ℕ → Ω → WithTop ℝ≥0} (ι : ℕ → Ω → Label) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) :
    IsCadlag (fun t => process τ ι t ω) :=
  ⟨process_rightContinuous ι hmono hnoacc, process_has_left_limits ι hnoacc⟩

end ItoPort.SwitchingLabel
