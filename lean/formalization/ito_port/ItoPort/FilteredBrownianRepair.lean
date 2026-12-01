import ItoPort.FilteredBrownianBridge

/-!
# Everywhere continuous Brownian drivers in the same complete filtration

An almost-everywhere continuous filtered Brownian driver is repaired to the zero
path on an ambient-measurable null envelope. That envelope includes the exceptional
initial values, so the repaired driver starts at zero for every outcome.

The transparent input `nullsAlg mΩ μ ≤ 𝓕 0` guarantees that the repair remains
adapted to the original filtration. Finite-dimensional Brownian laws and future
increment independence are transferred through actual almost-everywhere equality.
No right-continuity assumption is needed for this repair. Completeness of the
ambient measure alone would not imply containment of its null sets in `𝓕 0`.
-/

noncomputable section

namespace ItoPort.FilteredBrownianRepair

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Filtered Brownian laws transfer to a modification that is actually adapted
to the same filtration. Adaptedness is not inferred merely from timewise a.e. equality. -/
theorem isFilteredPreBrownian_congr (hB : IsFilteredPreBrownian B 𝓕 μ)
    {C : ℝ≥0 → Ω → ℝ} (hC : StronglyAdapted 𝓕 C)
    (heq : ∀ t, C t =ᵐ[μ] B t) : IsFilteredPreBrownian C 𝓕 μ where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.congr (fun t => (heq t).symm)
  stronglyAdapted := hC
  indep s t hst := by
    have hi : @IndepFun Ω ℝ Ω mΩ inferInstance (𝓕 s) (B t - B s) id μ := by
      simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hB.indep s t hst
    have hi' : @IndepFun Ω ℝ Ω mΩ inferInstance (𝓕 s) (C t - C s) id μ := by
      apply hi.congr _ Filter.EventuallyEq.rfl
      filter_upwards [heq t, heq s] with ω ht hs
      simp only [Pi.sub_apply, ht, hs]
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hi'

/-- The exceptional event includes both path discontinuity and nonzero initial value. -/
def badSet (B : ℝ≥0 → Ω → ℝ) : Set Ω :=
  toMeasurable μ {ω | ¬ (Continuous (fun t => B t ω) ∧ B 0 ω = 0)}

theorem badSet_null (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω) :
    μ (badSet (μ := μ) B) = 0 := by
  rw [badSet, measure_toMeasurable]
  apply ae_iff.mp
  filter_upwards [hcont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
  exact ⟨hc, hz⟩

theorem badSet_measurable_nulls (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω) :
    MeasurableSet[nullsAlg mΩ μ] (badSet (μ := μ) B) :=
  MeasurableSpace.measurableSet_generateFrom
    ⟨measurableSet_toMeasurable μ _, badSet_null hB hcont⟩

theorem good_of_not_mem_badSet {ω : Ω} (hω : ω ∉ badSet (μ := μ) B) :
    Continuous (fun t => B t ω) ∧ B 0 ω = 0 := by
  by_contra hn
  exact hω (subset_toMeasurable μ _ hn)

/-- The actual repaired driver, replacing every exceptional path by zero. -/
def repair (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ badSet (μ := μ) B then 0 else B t ω

theorem repair_continuous (ω : Ω) : Continuous fun t => repair (μ := μ) B t ω := by
  classical
  by_cases hω : ω ∈ badSet (μ := μ) B
  · simpa only [repair, ite_eq_left hω] using (continuous_const : Continuous fun _ : ℝ≥0 => (0 : ℝ))
  · simpa only [repair, ite_eq_right hω] using (good_of_not_mem_badSet hω).1

theorem repair_zero (ω : Ω) : repair (μ := μ) B 0 ω = 0 := by
  classical
  by_cases hω : ω ∈ badSet (μ := μ) B
  · simp only [repair, ite_eq_left hω]
  · simpa only [repair, ite_eq_right hω] using (good_of_not_mem_badSet hω).2

/-- Equality uses one common event for all times, not separate timewise null events. -/
theorem repair_ae_eq (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, repair (μ := μ) B t ω = B t ω := by
  have hgood : ∀ᵐ ω ∂μ, ω ∉ badSet (μ := μ) B := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using badSet_null hB hcont
  filter_upwards [hgood] with ω hω t
  simp only [repair, ite_eq_right hω]

theorem repair_ae_eq_at (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω) (t : ℝ≥0) :
    repair (μ := μ) B t =ᵐ[μ] B t :=
  (repair_ae_eq hB hcont).mono fun _ hω => hω t

/-- The repair is adapted to the original filtration via its initial null-set containment. -/
theorem repair_adapted (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) : StronglyAdapted 𝓕 (repair (μ := μ) B) := by
  classical
  intro t
  apply StronglyMeasurable.piecewise
    ((hnull.trans (𝓕.mono bot_le)) _ (badSet_measurable_nulls hB hcont))
  · exact stronglyMeasurable_const
  · exact hB.stronglyAdapted t

/-- Ordinary fixed-time measurability needed by the existing actual Itô constructions. -/
theorem repair_measurable (hB : IsFilteredPreBrownian B 𝓕 μ) (t : ℝ≥0) :
    Measurable (repair (μ := μ) B t) := by
  classical
  apply Measurable.ite (measurableSet_toMeasurable μ _)
  · exact measurable_const
  · exact FilteredBrownianBridge.measurable hB t

/-- Actual finite-dimensional Brownian laws survive the repair. -/
theorem repair_isPreBrownianReal (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω) :
    IsPreBrownianReal (repair (μ := μ) B) μ :=
  hB.toIsPreBrownianReal.congr (fun t => (repair_ae_eq_at hB hcont t).symm)

/-- The same original filtration retains actual future-increment independence. -/
theorem repair_isFilteredPreBrownian (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) :
    IsFilteredPreBrownian (repair (μ := μ) B) 𝓕 μ :=
  isFilteredPreBrownian_congr hB (repair_adapted hB hcont hnull) (repair_ae_eq_at hB hcont)

/-- The repaired driver is Brownian with everywhere continuous paths. -/
theorem repair_isBrownianReal (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω) :
    IsBrownianReal (repair (μ := μ) B) μ where
  toIsPreBrownianReal := repair_isPreBrownianReal hB hcont
  cont := ae_of_all μ repair_continuous

/-- The standard null-set condition in the usual filtration assumptions implies
the precise containment used by the repair. Right-continuity is not required. -/
theorem nullsAlg_le_of_complete_null_sets
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[𝓕 0] s) :
    nullsAlg mΩ μ ≤ 𝓕 0 :=
  FilteredBrownianBridge.nullsAlg_le_of_null_sets (fun s _ hs => hcomplete s hs)

/-- Concrete bridge from an a.e.-continuous filtered Brownian driver to the
all-path continuous driver required by the finite/global SDE constructions. -/
theorem exists_repaired_driver (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) :
    ∃ C : ℝ≥0 → Ω → ℝ,
      IsFilteredPreBrownian C 𝓕 μ ∧ IsBrownianReal C μ ∧
      (∀ t, Measurable (C t)) ∧ (∀ ω, Continuous fun t => C t ω) ∧
      (∀ ω, C 0 ω = 0) ∧ (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, C t ω = B t ω) :=
  ⟨repair (μ := μ) B, repair_isFilteredPreBrownian hB hcont hnull,
    repair_isBrownianReal hB hcont, repair_measurable hB,
    repair_continuous, repair_zero, repair_ae_eq hB hcont⟩

end ItoPort.FilteredBrownianRepair
