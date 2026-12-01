import ItoPort.ConditionalSwitchingNoise

/-!
# Actual switching labels on capped holding intervals

A label known at `τ` need not be measurable at `min τ A`. We keep the
original label on the closed event `τ ≤ A` and use a fixed default elsewhere.
The resulting label is genuinely measurable at the capped starting time.

For ordered holding endpoints `τ ≤ σ`, replacing the label this way leaves
the actual increment from `min τ A` to `min σ A` unchanged: on the omitted
event both endpoints equal `A`. This includes equal stopping times and
switches at zero. Bounded optional sampling then proves integrability and
zero mean for the increment selected by the original stopping-time label.
-/

noncomputable section

namespace ItoPort.CappedSwitchingNoise

open MeasureTheory ProbabilityTheory Filter Set
open ConditionalSwitchingNoise
open scoped NNReal

variable {Ω Label : Type*}

/-- The original label is retained at and before the cap. -/
def cappedLabel (τ A : Ω → WithTop ℝ≥0) (J : Ω → Label) (default : Label)
    (ω : Ω) : Label :=
  if τ ω ≤ A ω then J ω else default

theorem cappedLabel_of_le {τ A : Ω → WithTop ℝ≥0} {J : Ω → Label}
    {default : Label} {ω : Ω} (h : τ ω ≤ A ω) :
    cappedLabel τ A J default ω = J ω := by
  simp only [cappedLabel, ite_eq_left h]

theorem cappedLabel_of_lt {τ A : Ω → WithTop ℝ≥0} {J : Ω → Label}
    {default : Label} {ω : Ω} (h : A ω < τ ω) :
    cappedLabel τ A J default ω = default := by
  simp only [cappedLabel, ite_eq_right (not_le.mpr h)]

section Measurability

variable {mΩ : MeasurableSpace Ω} [MeasurableSpace Label]
  {𝓕 : Filtration ℝ≥0 mΩ} {τ A : Ω → WithTop ℝ≥0}

/-- Restriction to the event on which the switch has occurred gives actual
measurability at the smaller stopping time. No inclusion `Fτ ≤ F(min τ A)`
is assumed. -/
theorem measurable_cappedLabel (hτ : IsStoppingTime 𝓕 τ)
    (hA : IsStoppingTime 𝓕 A) {J : Ω → Label}
    (hJ : Measurable[hτ.measurableSpace] J) (default : Label) :
    Measurable[(hτ.min hA).measurableSpace] (cappedLabel τ A J default) := by
  intro s hs
  have hleft : MeasurableSet[(hτ.min hA).measurableSpace]
      (J ⁻¹' s ∩ {ω | τ ω ≤ A ω}) :=
    hτ.measurableSet_inter_le hA (J ⁻¹' s) (hJ hs)
  have hevent : MeasurableSet[(hτ.min hA).measurableSpace] {ω | τ ω ≤ A ω} := by
    simpa only [univ_inter] using
      hτ.measurableSet_inter_le hA univ MeasurableSet.univ
  by_cases hd : default ∈ s
  · convert hleft.union hevent.compl using 1
    ext ω
    by_cases hω : τ ω ≤ A ω <;> simp [cappedLabel, hω, hd]
  · convert hleft using 1
    ext ω
    by_cases hω : τ ω ≤ A ω <;> simp [cappedLabel, hω, hd]

end Measurability

/-- If the cap is no later than the starting endpoint, both capped endpoints
coincide, so any selected martingale increment vanishes. -/
theorem selectedIncrement_eq_zero_of_cap_le_start {n : ℕ}
    (M : Fin n → ℝ≥0 → Ω → ℝ) (J : Ω → Fin n)
    {τ σ A : Ω → WithTop ℝ≥0} {ω : Ω}
    (hτσ : τ ω ≤ σ ω) (hAτ : A ω ≤ τ ω) :
    selectedIncrement M J (fun ω => min (τ ω) (A ω))
      (fun ω => min (σ ω) (A ω)) ω = 0 := by
  simp only [selectedIncrement, stoppedValue, min_eq_right hAτ,
    min_eq_right (hAτ.trans hτσ), sub_self]

/-- Changing the label only after the cap leaves the actual capped stopped
increment unchanged, pathwise, including at equality with the cap. -/
theorem selectedIncrement_cappedLabel_eq {n : ℕ}
    (M : Fin n → ℝ≥0 → Ω → ℝ) (J : Ω → Fin n) (default : Fin n)
    (τ σ A : Ω → WithTop ℝ≥0) (hτσ : ∀ ω, τ ω ≤ σ ω) :
    selectedIncrement M (cappedLabel τ A J default)
        (fun ω => min (τ ω) (A ω)) (fun ω => min (σ ω) (A ω)) =
      selectedIncrement M J
        (fun ω => min (τ ω) (A ω)) (fun ω => min (σ ω) (A ω)) := by
  funext ω
  by_cases hω : τ ω ≤ A ω
  · simp only [selectedIncrement, cappedLabel_of_le hω]
  · have hAτ : A ω ≤ τ ω := (not_le.mp hω).le
    rw [selectedIncrement_eq_zero_of_cap_le_start M
      (cappedLabel τ A J default) (hτσ ω) hAτ,
      selectedIncrement_eq_zero_of_cap_le_start M J (hτσ ω) hAτ]

section Centering

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ} {τ σ A : Ω → WithTop ℝ≥0} {T : ℝ≥0}

/-- The original `Fτ`-measurable label selects a genuinely integrable,
centered increment on the bounded capped interval. The smaller-time label
measurability is constructed, not added as a premise. -/
theorem selected_capped_stopped_increment {n : ℕ}
    (M : Fin n → ℝ≥0 → Ω → ℝ)
    (hM : ∀ i, Martingale (M i) 𝓕 μ)
    (hcont : ∀ i ω, Continuous (fun t => M i t ω))
    (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ)
    (hA : IsStoppingTime 𝓕 A)
    (hτσ : ∀ ω, τ ω ≤ σ ω) (hAT : ∀ ω, A ω ≤ T)
    (J : Ω → Fin n) (hJ : Measurable[hτ.measurableSpace] J) (default : Fin n) :
    Integrable (selectedIncrement M J
      (fun ω => min (τ ω) (A ω)) (fun ω => min (σ ω) (A ω))) μ ∧
      (∫ ω, selectedIncrement M J
        (fun ω => min (τ ω) (A ω)) (fun ω => min (σ ω) (A ω)) ω ∂μ) = 0 := by
  have h := selected_stopped_increment M hM hcont (hτ.min hA) (hσ.min hA)
    (fun ω => min_le_min_right (A ω) (hτσ ω))
    (fun ω => (min_le_right (σ ω) (A ω)).trans (hAT ω))
    (cappedLabel τ A J default) (measurable_cappedLabel hτ hA hJ default)
  rwa [selectedIncrement_cappedLabel_eq M J default τ σ A hτσ] at h

end Centering

end ItoPort.CappedSwitchingNoise
