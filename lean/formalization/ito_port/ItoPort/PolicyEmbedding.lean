import ItoPort.CIRSwitchingControl

/-!
# Embedding actual switching policies into a larger menu

An injective map of labels preserves the actual stopping times and sends each
indexed label to its image. Measurability follows from the countable source
label space, including every finite menu. Initial conditions, label changes,
all actual counts and the selected label process are preserved exactly.

Composing physical levels and fees with the label map gives the same actual
running payoff, finite-horizon extended gain and long-run extended gain. No
expected-count integrability is assumed: the infinite-expectation branch is
included. Consequently a genuine improving policy on a selected subpath is
also a genuine improving policy on the full menu, with its embedded initial
label. Changing an externally specified initial label remains separate.
-/

noncomputable section
namespace ItoPort.PolicyEmbedding

open MeasureTheory ProbabilityTheory Filter Set CIRSwitchingControl
open scoped NNReal ENNReal Topology

variable {Ω A C : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [MeasurableSpace A] [MeasurableSpace C]
  [Countable A] [MeasurableSingletonClass A]
  {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : A}

/-- The actual full-menu policy, with unchanged times and injectively mapped labels. -/
def embed (p : Policy (μ := μ) 𝓕 initialLabel) (e : A → C) (he : Function.Injective e) :
    Policy (μ := μ) 𝓕 (e initialLabel) where
  times := p.times
  labels := fun n ω => e (p.labels n ω)
  initial_time := p.initial_time
  initial_label := fun ω => congrArg e (p.initial_label ω)
  stopping := p.stopping
  label_measurable := fun n hn => (measurable_of_countable e).comp (p.label_measurable n hn)
  ordered := p.ordered
  no_accumulation := p.no_accumulation
  changes_label := by
    filter_upwards [p.changes_label] with ω hω
    intro n hn heq
    exact hω n hn (he heq)

@[simp] theorem embed_times (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) : (embed p e he).times = p.times := rfl

@[simp] theorem embed_labels (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) (n : ℕ) (ω : Ω) :
    (embed p e he).labels n ω = e (p.labels n ω) := rfl

@[simp] theorem embed_count (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) (T : ℝ≥0) (ω : Ω) :
    SwitchingCount.count (embed p e he).times T ω = SwitchingCount.count p.times T ω := rfl

@[simp] theorem embed_truncatedCount (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) (m : ℕ) (T : ℝ≥0) (ω : Ω) :
    SwitchingCount.truncatedCount (embed p e he).times m T ω =
      SwitchingCount.truncatedCount p.times m T ω := rfl

@[simp] theorem embed_process (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) (t : ℝ≥0) (ω : Ω) :
    (embed p e he).process t ω = e (p.process t ω) := rfl

@[simp] theorem embed_truncatedProcess (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) (m : ℕ) (t : ℝ≥0) (ω : Ω) :
    SwitchingLabel.truncatedProcess (embed p e he).times (embed p e he).labels m t ω =
      e (SwitchingLabel.truncatedProcess p.times p.labels m t ω) := rfl

/-- Injectivity preserves the actual label-change relation pointwise, not just
on the policy's admissibility event. -/
theorem embed_changes_label_iff (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) (n : ℕ) (ω : Ω) :
    (embed p e he).labels (n + 1) ω ≠ (embed p e he).labels n ω ↔
      p.labels (n + 1) ω ≠ p.labels n ω :=
  not_congr (he.eq_iff)

/-- The selected physical reward is literally unchanged after composition. -/
theorem rewardRate_embed (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) (level fee : C → ℝ) (eta : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    SwitchingRewardIntegrability.rewardRate level fee eta (embed p e he).process X t ω =
      SwitchingRewardIntegrability.rewardRate (level ∘ e) (fee ∘ e) eta p.process X t ω := rfl

theorem runningReward_embed (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) (level fee : C → ℝ) (eta : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    SwitchingRewardIntegrability.runningReward level fee eta (embed p e he).process X T ω =
      SwitchingRewardIntegrability.runningReward (level ∘ e) (fee ∘ e) eta p.process X T ω := rfl

/-- The real net payoff agrees sample by sample, before taking any expectation. -/
theorem payoff_embed (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) (level fee : C → ℝ) (eta cost : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ExtendedPayoff.payoff cost
        (SwitchingRewardIntegrability.runningReward level fee eta (embed p e he).process X T)
        (SwitchingCount.count (embed p e he).times T) ω =
      ExtendedPayoff.payoff cost
        (SwitchingRewardIntegrability.runningReward (level ∘ e) (fee ∘ e) eta p.process X T)
        (SwitchingCount.count p.times T) ω := rfl

section Gain

variable [IsProbabilityMeasure μ] [Fintype A] [Fintype C] [MeasurableSingletonClass C]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (level fee : C → ℝ) (eta cost : ℝ) (hcost : 0 ≤ cost)

/-- Equality of the genuine extended finite-horizon expectations, including
policies with infinite expected switch count. -/
theorem finiteGain_embed (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) (T : ℝ≥0) :
    finiteGain S level fee eta cost hcost (embed p e he) T =
      finiteGain S (level ∘ e) (fee ∘ e) eta cost hcost p T := rfl

/-- The deterministic-time extended liminf objective is preserved exactly. -/
theorem gain_embed (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) :
    gain S level fee eta cost hcost (embed p e he) =
      gain S (level ∘ e) (fee ∘ e) eta cost hcost p := rfl

/-- Optimizing over a sub-menu cannot exceed the value over the full menu
when physical levels, fees and the initial label are embedded consistently. -/
theorem value_le_value_embed (e : A → C) (he : Function.Injective e) :
    value S (level ∘ e) (fee ∘ e) eta cost hcost 𝓕 initialLabel ≤
      value S level fee eta cost hcost 𝓕 (e initialLabel) := by
  apply iSup_le
  intro p
  rw [← gain_embed S level fee eta cost hcost p e he]
  exact gain_le_value S level fee eta cost hcost (embed p e he)

/-- A genuine subpath improvement gives a genuine full-menu improving policy. -/
theorem exists_gain_gt_embed (e : A → C) (he : Function.Injective e) {g : EReal}
    (hp : ∃ p : Policy (μ := μ) 𝓕 initialLabel,
      g < gain S (level ∘ e) (fee ∘ e) eta cost hcost p) :
    ∃ q : Policy (μ := μ) 𝓕 (e initialLabel), g < gain S level fee eta cost hcost q := by
  obtain ⟨p, hp⟩ := hp
  exact ⟨embed p e he, by simpa only [gain_embed] using hp⟩

/-- The same witness strictly improves the actual full-menu supremum. -/
theorem lt_value_of_subpolicy (p : Policy (μ := μ) 𝓕 initialLabel)
    (e : A → C) (he : Function.Injective e) {g : EReal}
    (hp : g < gain S (level ∘ e) (fee ∘ e) eta cost hcost p) :
    g < value S level fee eta cost hcost 𝓕 (e initialLabel) := by
  rw [← gain_embed S level fee eta cost hcost p e he] at hp
  exact hp.trans_le (gain_le_value S level fee eta cost hcost (embed p e he))

end Gain
end ItoPort.PolicyEmbedding
