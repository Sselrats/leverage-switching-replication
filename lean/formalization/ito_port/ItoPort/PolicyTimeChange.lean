import ItoPort.CIRSwitchingControl
import Mathlib.Order.Hom.WithTopBot

/-!
Deterministic increasing changes of clock preserve the full admissible class.
Infinite intervention times, simultaneous interventions, and charged time-zero
interventions are retained. No expected-count restriction is introduced.
-/

noncomputable section
namespace ItoPort.PolicyTimeChange
open MeasureTheory Set Filter
open scoped NNReal

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [MeasurableSpace Label]

def filtration (e : ℝ≥0 ≃o ℝ≥0) (𝓕 : Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 mΩ where
  seq t := 𝓕 (e t)
  mono' := fun _ _ h => 𝓕.mono (e.monotone h)
  le' t := 𝓕.le (e t)

def time (e : ℝ≥0 ≃o ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  e.withTopCongr.symm (τ ω)

@[simp] theorem time_le (e : ℝ≥0 ≃o ℝ≥0) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    time e τ ω ≤ (t : WithTop ℝ≥0) ↔ τ ω ≤ (e t : WithTop ℝ≥0) := by
  unfold time
  rw [e.withTopCongr.symm_apply_le]
  rfl

@[simp] theorem lt_time (e : ℝ≥0 ≃o ℝ≥0) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    (t : WithTop ℝ≥0) < time e τ ω ↔ (e t : WithTop ℝ≥0) < τ ω := by
  unfold time
  rw [e.withTopCongr.lt_symm_apply]
  rfl

variable (e : ℝ≥0 ≃o ℝ≥0) {𝓕 𝓖 : Filtration ℝ≥0 mΩ}
  (hclock : ∀ t, 𝓖 t = 𝓕 (e t))

include hclock

theorem stopping {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓖 (time e τ) := by
  intro t
  rw [hclock t]
  simpa only [time_le] using hτ (e t)

theorem stopping_measurableSpace {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    (stopping e hclock hτ).measurableSpace = hτ.measurableSpace := by
  have hsup : (⨆ t, 𝓖 t) = ⨆ t, 𝓕 t := by
    apply le_antisymm
    · apply iSup_le
      intro t
      rw [hclock]
      exact le_iSup _ (e t)
    · apply iSup_le
      intro t
      apply le_iSup_of_le (e.symm t)
      rw [hclock, e.apply_symm_apply]
  apply MeasurableSpace.ext
  intro s
  change (MeasurableSet[⨆ t, 𝓖 t] s ∧ ∀ t, MeasurableSet[𝓖 t]
      (s ∩ {ω | time e τ ω ≤ t})) ↔
    (MeasurableSet[⨆ t, 𝓕 t] s ∧ ∀ t, MeasurableSet[𝓕 t] (s ∩ {ω | τ ω ≤ t}))
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨hsup ▸ hs, fun t => ?_⟩
    have hh := ht (e.symm t)
    rw [hclock (e.symm t), e.apply_symm_apply] at hh
    simpa only [time_le, e.apply_symm_apply] using hh
  · rintro ⟨hs, ht⟩
    refine ⟨hsup.symm ▸ hs, fun t => ?_⟩
    rw [hclock t]
    simpa only [time_le] using ht (e t)

/-- The actual stopping-time/mark policy transport. -/
def transport {initial : Label} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) :
    CIRSwitchingControl.Policy (μ := μ) 𝓖 initial where
  times n := time e (p.times n)
  labels := p.labels
  initial_time ω := by
    simp only [time, p.initial_time]
    have hzero : e.withTopCongr.symm (0 : WithTop ℝ≥0) = 0 := by
      simpa using e.withTopCongr.symm.map_bot
    exact hzero
  initial_label := p.initial_label
  stopping n hn := stopping e hclock (p.stopping n hn)
  label_measurable n hn := by
    rw [stopping_measurableSpace e hclock]
    exact p.label_measurable n hn
  ordered := p.ordered.mono (fun _ hω => e.withTopCongr.symm.monotone.comp hω)
  no_accumulation := p.no_accumulation.mono (fun ω hω T => by
    obtain ⟨n, hn⟩ := hω (e T)
    exact ⟨n, fun m hm => (lt_time e _ T ω).mpr (hn m hm)⟩)
  changes_label := p.changes_label.mono (fun ω hω n hn => by
    apply hω n
    have hh := e.withTopCongr.strictMono hn
    simpa only [time, e.withTopCongr.apply_symm_apply, e.withTopCongr.map_top] using hh)

@[simp] theorem transport_times {initial : Label}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (n : ℕ) (ω : Ω) :
    (transport e hclock p).times n ω = time e (p.times n) ω := rfl

@[simp] theorem transport_labels {initial : Label}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (n : ℕ) (ω : Ω) :
    (transport e hclock p).labels n ω = p.labels n ω := rfl

theorem transport_indices {initial : Label}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (T : ℝ≥0) (ω : Ω) :
    SwitchingCount.indices (transport e hclock p).times T ω =
      SwitchingCount.indices p.times (e T) ω := by
  ext n
  simp only [SwitchingCount.indices, mem_ofPred_eq, transport_times, time_le]

theorem transport_count {initial : Label}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (T : ℝ≥0) (ω : Ω) :
    SwitchingCount.count (transport e hclock p).times T ω =
      SwitchingCount.count p.times (e T) ω := by
  unfold SwitchingCount.count
  rw [transport_indices]

theorem transport_process {initial : Label}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (T : ℝ≥0) (ω : Ω) :
    (transport e hclock p).process T ω = p.process (e T) ω := by
  unfold CIRSwitchingControl.Policy.process SwitchingLabel.process
  rw [transport_count]
  rfl

theorem inverse_clock (t : ℝ≥0) : 𝓕 t = 𝓖 (e.symm t) := by
  rw [hclock, e.apply_symm_apply]

omit hclock in
theorem policy_ext {initial : Label} {p q : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial}
    (ht : p.times = q.times) (hl : p.labels = q.labels) : p = q := by
  cases p
  cases q
  cases ht
  cases hl
  rfl

theorem transport_inverse {initial : Label}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) :
    transport e.symm (inverse_clock e hclock) (transport e hclock p) = p := by
  have ht : (transport e.symm (inverse_clock e hclock) (transport e hclock p)).times = p.times := by
    funext n ω
    simp only [transport_times, time, OrderIso.withTopCongr_symm,
      OrderIso.symm_symm, e.withTopCongr.apply_symm_apply]
  have hl : (transport e.symm (inverse_clock e hclock) (transport e hclock p)).labels = p.labels := rfl
  exact policy_ext ht hl

/-- A bijection of full admissible classes, including infinite expected counts. -/
def policyEquiv (initial : Label) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 initial ≃ CIRSwitchingControl.Policy (μ := μ) 𝓖 initial where
  toFun := transport e hclock
  invFun := transport e.symm (inverse_clock e hclock)
  left_inv := transport_inverse e hclock
  right_inv p := by
    have hh := transport_inverse e.symm (inverse_clock e hclock) p
    simpa only [OrderIso.symm_symm] using hh

end ItoPort.PolicyTimeChange
