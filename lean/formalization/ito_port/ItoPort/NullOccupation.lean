import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Transfer state-null exceptional sets to sample-path time integrals

Absolute continuity of the state law at almost every time implies absolute
continuity of the time-averaged occupation measure. Thus a state-space
almost-everywhere assertion holds for almost every time along almost every
sample path. Countably many labelwise assertions can be transferred together,
allowing the label to depend on both time and the sample point.

The state laws' absolute continuity is an explicit input. This file does not
prove a CIR transition density, nor infer a time-null statement from a
state-null statement without a probabilistic hypothesis.
-/

namespace ItoPort.NullOccupation

open MeasureTheory Filter

variable {Time Ω E : Type*}
  [MeasurableSpace Time] [MeasurableSpace Ω] [MeasurableSpace E]
  {τ : Measure Time} {P : Measure Ω} {ν : Measure E}
  [SFinite P] {X : Time × Ω → E}

/-- Tonelli transfers absolute continuity of almost every time marginal to
the occupation pushforward. No stationarity of the state is required. -/
theorem map_prod_absolutelyContinuous_of_marginals
    (hX : Measurable X)
    (hdom : ∀ᵐ t ∂τ, P.map (fun ω => X (t, ω)) ≪ ν) :
    (τ.prod P).map X ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hnull
  rw [Measure.map_apply hX hs]
  apply Measure.measure_prod_null_of_ae_null (hX hs)
  filter_upwards [hdom] with t ht
  have ht0 : P.map (fun ω => X (t, ω)) s = 0 := ht hnull
  have hXt : Measurable (fun ω => X (t, ω)) := hX.comp measurable_prodMk_left
  rw [Measure.map_apply hXt hs] at ht0
  exact ht0

/-- A state-space a.e. property holds a.e. in the product of time and probability. -/
theorem ae_state_property
    (hX : Measurable X)
    (hdom : ∀ᵐ t ∂τ, P.map (fun ω => X (t, ω)) ≪ ν)
    {p : E → Prop} (hp : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ z ∂τ.prod P, p (X z) :=
  ae_of_ae_map hX.aemeasurable
    ((map_prod_absolutelyContinuous_of_marginals hX hdom).ae_le hp)

/-- The order of the almost-everywhere quantifiers is the one needed for a
sample-path time integral, including at random switching labels. -/
theorem ae_path_state_property [SFinite τ]
    (hX : Measurable X)
    (hdom : ∀ᵐ t ∂τ, P.map (fun ω => X (t, ω)) ≪ ν)
    {p : E → Prop} (hp : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂τ, p (X (t, ω)) := by
  have h := ae_state_property hX hdom hp
  have hswap : ∀ᵐ z ∂P.prod τ, p (X (z.2, z.1)) := by
    apply ae_of_ae_map (μ := P.prod τ) (p := fun z : Time × Ω => p (X z))
      measurable_swap.aemeasurable
    simpa only [Measure.prod_swap] using h
  exact Measure.ae_ae_of_ae_prod hswap

/-- The exceptional set can be chosen simultaneously for countably many
labels, so no independence of the label and the state is needed. -/
theorem ae_path_label_property [SFinite τ] {Label : Type*} [Countable Label]
    (hX : Measurable X)
    (hdom : ∀ᵐ t ∂τ, P.map (fun ω => X (t, ω)) ≪ ν)
    {p : Label → E → Prop} (hp : ∀ i, ∀ᵐ x ∂ν, p i x)
    (A : Time → Ω → Label) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂τ, p (A t ω) (X (t, ω)) := by
  have h := ae_path_state_property hX hdom (ae_all_iff.mpr hp)
  filter_upwards [h] with ω hω
  filter_upwards [hω] with t ht
  exact ht (A t ω)

/-- A reference-null state set is occupied for zero time along almost every
sample path. The statement uses the actual time measure of its preimage. -/
theorem ae_time_occupation_null [SFinite τ]
    (hX : Measurable X)
    (hdom : ∀ᵐ t ∂τ, P.map (fun ω => X (t, ω)) ≪ ν)
    {s : Set E} (hs : ν s = 0) :
    ∀ᵐ ω ∂P, τ {t | X (t, ω) ∈ s} = 0 := by
  have hp : ∀ᵐ x ∂ν, x ∉ s := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hs
  filter_upwards [ae_path_state_property hX hdom hp] with ω hω
  simpa only [ae_iff, not_not] using hω

/-- Integrating labelwise generator inequalities along the state path gives
the drift-plus-running-reward bound needed by finite-horizon verification. -/
theorem ae_integral_generator_reward_le [SFinite τ] [IsFiniteMeasure τ]
    {Label : Type*} [Countable Label]
    (hX : Measurable X)
    (hdom : ∀ᵐ t ∂τ, P.map (fun ω => X (t, ω)) ≪ ν)
    {generator reward : Label → E → ℝ} {g : ℝ}
    (hbound : ∀ i, ∀ᵐ x ∂ν, generator i x + reward i x ≤ g)
    (A : Time → Ω → Label)
    (hg : ∀ᵐ ω ∂P, Integrable (fun t => generator (A t ω) (X (t, ω))) τ)
    (hr : ∀ᵐ ω ∂P, Integrable (fun t => reward (A t ω) (X (t, ω))) τ) :
    ∀ᵐ ω ∂P, (∫ t, generator (A t ω) (X (t, ω)) ∂τ) +
      (∫ t, reward (A t ω) (X (t, ω)) ∂τ) ≤ (τ.real Set.univ) * g := by
  filter_upwards [ae_path_label_property hX hdom hbound A, hg, hr] with ω hω hgω hrω
  rw [← integral_add hgω hrω]
  simpa only [Pi.add_apply, integral_const, smul_eq_mul] using
    integral_mono_ae (hgω.add hrω) (integrable_const g) hω

end ItoPort.NullOccupation
