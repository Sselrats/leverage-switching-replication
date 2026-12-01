import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# One-event confidence transfer for adaptive certificate selection

This is the deterministic-to-statistical step in supplement C2. An actual
confidence-region coverage event supports every admissible certificate
choice at once, including a choice made after observing the same data.
The supremum must have a finite upper bound. No confidence region, CIR
estimator, or deterministic residual certificate is postulated as a new
axiom: their stated validity and coverage are inputs to this transfer.

Failure probabilities are outer-measure bounds and thus remain meaningful
without a measurability assumption on the possibly uncountable union of
bad choices. A separate measurable good-event form is also supplied.
-/

noncomputable section
namespace Switching.ConfidenceTransfer
open MeasureTheory Set
open scoped ENNReal

variable {Data Parameter Choice : Type*}

def parameterBounds (C : Data → Set Parameter)
    (bound : Data → Choice → Parameter → ℝ) (data : Data) (choice : Choice) : Set ℝ :=
  bound data choice '' C data

def worstBound (C : Data → Set Parameter)
    (bound : Data → Choice → Parameter → ℝ) (data : Data) (choice : Choice) : ℝ :=
  sSup (parameterBounds C bound data choice)

def coverageEvent (C : Data → Set Parameter) (truth : Parameter) : Set Data :=
  {data | truth ∈ C data}

def simultaneousEvent (C : Data → Set Parameter)
    (admissible : Data → Choice → Prop) (loss bound : Data → Choice → Parameter → ℝ)
    (truth : Parameter) : Set Data :=
  {data | ∀ choice, admissible data choice →
    loss data choice truth ≤ worstBound C bound data choice}

/-- Nonemptiness on the coverage event is witnessed by the true parameter;
an empty region can never manufacture a certified real supremum bound. -/
theorem parameterBounds_nonempty_of_covered
    (C : Data → Set Parameter) (bound : Data → Choice → Parameter → ℝ)
    {data : Data} {truth : Parameter} (htrue : truth ∈ C data) (choice : Choice) :
    (parameterBounds C bound data choice).Nonempty :=
  ⟨bound data choice truth, ⟨truth, htrue, rfl⟩⟩

theorem coverage_subset_simultaneous
    (C : Data → Set Parameter) (admissible : Data → Choice → Prop)
    (loss bound : Data → Choice → Parameter → ℝ) (truth : Parameter)
    (hvalid : ∀ data choice, admissible data choice →
      ∀ θ ∈ C data, loss data choice θ ≤ bound data choice θ)
    (hfinite : ∀ data choice, admissible data choice →
      BddAbove (parameterBounds C bound data choice)) :
    coverageEvent C truth ⊆ simultaneousEvent C admissible loss bound truth := by
  intro data htrue choice hchoice
  exact (hvalid data choice hchoice truth htrue).trans
    (le_csSup (hfinite data choice hchoice) ⟨truth, htrue, rfl⟩)

variable [MeasurableSpace Data]

/-- The original measurable coverage event itself witnesses a simultaneous
high-probability guarantee. The set of all successful choices need not be
measurable, and the choice type need not be finite or countable. -/
theorem exists_measurable_simultaneous_event (μ : Measure Data) [IsProbabilityMeasure μ]
    (C : Data → Set Parameter) (admissible : Data → Choice → Prop)
    (loss bound : Data → Choice → Parameter → ℝ) (truth : Parameter) (alpha : ℝ≥0∞)
    (hmeas : MeasurableSet (coverageEvent C truth))
    (hcoverage : 1 - alpha ≤ μ (coverageEvent C truth))
    (hvalid : ∀ data choice, admissible data choice →
      ∀ θ ∈ C data, loss data choice θ ≤ bound data choice θ)
    (hfinite : ∀ data choice, admissible data choice →
      BddAbove (parameterBounds C bound data choice)) :
    ∃ E : Set Data, MeasurableSet E ∧ 1 - alpha ≤ μ E ∧
      ∀ data ∈ E, ∀ choice, admissible data choice →
        loss data choice truth ≤ worstBound C bound data choice :=
  ⟨coverageEvent C truth, hmeas, hcoverage,
    coverage_subset_simultaneous C admissible loss bound truth hvalid hfinite⟩

/-- All admissible data-dependent choices share a single failure event.
No union bound over menus or certificate choices is used. -/
theorem simultaneous_failure_le (μ : Measure Data)
    (C : Data → Set Parameter) (admissible : Data → Choice → Prop)
    (loss bound : Data → Choice → Parameter → ℝ) (truth : Parameter) (alpha : ℝ≥0∞)
    (hcoverage : μ (coverageEvent C truth)ᶜ ≤ alpha)
    (hvalid : ∀ data choice, admissible data choice →
      ∀ θ ∈ C data, loss data choice θ ≤ bound data choice θ)
    (hfinite : ∀ data choice, admissible data choice →
      BddAbove (parameterBounds C bound data choice)) :
    μ (simultaneousEvent C admissible loss bound truth)ᶜ ≤ alpha := by
  exact (measure_mono (compl_subset_compl.mpr
    (coverage_subset_simultaneous C admissible loss bound truth hvalid hfinite))).trans hcoverage

theorem selected_failure_le (μ : Measure Data)
    (C : Data → Set Parameter) (admissible : Data → Choice → Prop)
    (loss bound : Data → Choice → Parameter → ℝ) (truth : Parameter) (alpha : ℝ≥0∞)
    (select : Data → Choice)
    (hcoverage : μ (coverageEvent C truth)ᶜ ≤ alpha)
    (hvalid : ∀ data choice, admissible data choice →
      ∀ θ ∈ C data, loss data choice θ ≤ bound data choice θ)
    (hfinite : ∀ data choice, admissible data choice →
      BddAbove (parameterBounds C bound data choice)) :
    μ {data | admissible data (select data) ∧
      worstBound C bound data (select data) < loss data (select data) truth} ≤ alpha := by
  apply le_trans (measure_mono ?_)
    (simultaneous_failure_le μ C admissible loss bound truth alpha hcoverage hvalid hfinite)
  intro data hbad hgood
  exact (not_lt_of_ge (hgood (select data) hbad.1)) hbad.2

/-- When the simultaneous event is measurable, its ordinary probability
is at least the confidence-region coverage probability. -/
theorem simultaneous_probability_ge (μ : Measure Data) [IsProbabilityMeasure μ]
    (C : Data → Set Parameter) (admissible : Data → Choice → Prop)
    (loss bound : Data → Choice → Parameter → ℝ) (truth : Parameter) (alpha : ℝ≥0∞)
    (hcoverage : 1 - alpha ≤ μ (coverageEvent C truth))
    (_hmeas : MeasurableSet (simultaneousEvent C admissible loss bound truth))
    (hvalid : ∀ data choice, admissible data choice →
      ∀ θ ∈ C data, loss data choice θ ≤ bound data choice θ)
    (hfinite : ∀ data choice, admissible data choice →
      BddAbove (parameterBounds C bound data choice)) :
    1 - alpha ≤ μ (simultaneousEvent C admissible loss bound truth) :=
  hcoverage.trans (measure_mono
    (coverage_subset_simultaneous C admissible loss bound truth hvalid hfinite))

end Switching.ConfidenceTransfer
end
