import ItoPort.BrownianStoppingRestart
import ItoPort.FilteredBrownianRepair

/-!
# Restart in the original filtration at almost-surely finite stopping times

The infinite-time event is repaired using the explicit initial null-set
containment. Almost-everywhere continuous drivers are repaired on one common
null event, then the actual original future is recovered almost everywhere.
-/

noncomputable section
namespace ItoPort.BrownianStoppingRestartAE
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Set the exceptional infinite time to zero; retain every finite time. -/
def finiteTime (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 := (τ ω).untopD 0

/-- Literal future of the original driver at the finite-time representative. -/
def future (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B (finiteTime τ ω + t) ω - B (finiteTime τ ω) ω

private theorem measurable_null {A : Set Ω} (hA : MeasurableSet A) (hzero : μ A = 0)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) (t : ℝ≥0) : MeasurableSet[𝓕 t] A :=
  (hnull.trans (𝓕.mono bot_le)) _ (MeasurableSpace.measurableSet_generateFrom ⟨hA, hzero⟩)

theorem infinite_event_null {τ : Ω → WithTop ℝ≥0}
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) : μ {ω | τ ω = ⊤} = 0 := by
  simpa only [not_not] using ae_iff.mp hfinite

private theorem finiteTime_le_event (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    {ω | (finiteTime τ ω : WithTop ℝ≥0) ≤ t} =
      {ω | τ ω ≤ t} ∪ {ω | τ ω = ⊤} := by
  ext ω
  cases h : τ ω with
  | top =>
    simp [finiteTime, h, WithTop.untopD_top]
    exact WithTop.coe_le_coe.mpr (bot_le : (0 : ℝ≥0) ≤ t)
  | coe s =>
    change (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔
      τ ω ≤ (t : WithTop ℝ≥0) ∨ τ ω = ⊤
    rw [h]
    change (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔
      (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∨ (s : WithTop ℝ≥0) = ⊤
    simp only [WithTop.coe_ne_top, or_false]

/-- The finite representative is a stopping time in the same supplied
filtration, using the actual null event at infinity. -/
theorem finiteTime_isStoppingTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) :
    IsStoppingTime 𝓕 (fun ω => (finiteTime τ ω : WithTop ℝ≥0)) := by
  intro t
  rw [finiteTime_le_event]
  exact (hτ t).union (measurable_null hτ.measurableSet_eq_top
    (infinite_event_null hfinite) hnull t)

/-- Every original stopped event remains measurable after the null-time repair. -/
theorem stoppedSpace_le_finiteTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) :
    hτ.measurableSpace ≤ (finiteTime_isStoppingTime hτ hfinite hnull).measurableSpace := by
  intro A hA
  refine ⟨hA.1, fun t => ?_⟩
  rw [finiteTime_le_event, inter_union_distrib_left]
  apply (hA.2 t).union
  apply measurable_null ((hτ.measurableSpace_le _ hA).inter hτ.measurableSet_eq_top) ?_ hnull t
  exact measure_mono_null inter_subset_right (infinite_event_null hfinite)

/-- On the finite event, the representative equals the actual finite stopping time. -/
theorem coe_finiteTime_ae {τ : Ω → WithTop ℝ≥0}
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    (fun ω => (finiteTime τ ω : WithTop ℝ≥0)) =ᵐ[μ] τ := by
  filter_upwards [hfinite] with ω hω
  cases h : τ ω with
  | top => exact False.elim (hω h)
  | coe s =>
    change (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = (s : WithTop ℝ≥0)
    rw [h]
    rfl

section Probability
variable [IsProbabilityMeasure μ]

/-- Whole future-path Brownian law for an a.e.-continuous supplied driver and
an a.s.-finite stopping time, without a desired restart-law hypothesis. -/
theorem future_hasLaw (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    HasLaw (fun ω t => future (B := B) τ t ω) gaussianLimit μ := by
  have hR := FilteredBrownianRepair.repair_isFilteredPreBrownian hB hcont hnull
  have hL := BrownianStoppingRestart.future_hasLaw hR
    FilteredBrownianRepair.repair_continuous (finiteTime_isStoppingTime hτ hfinite hnull)
  apply hL.congr
  filter_upwards [FilteredBrownianRepair.repair_ae_eq hB hcont] with ω hω
  funext t
  simp only [future, BrownianStoppingRestart.future, hω]

/-- The original whole future is independent of the original stopped
sigma-algebra, with no change of filtration. -/
theorem indep_future (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    Indep hτ.measurableSpace (MeasurableSpace.comap
      (fun ω t => future (B := B) τ t ω) inferInstance) μ := by
  have hR := FilteredBrownianRepair.repair_isFilteredPreBrownian hB hcont hnull
  have hI := indep_of_indep_of_le_left
    (BrownianStoppingRestart.indep_future hR FilteredBrownianRepair.repair_continuous
      (finiteTime_isStoppingTime hτ hfinite hnull)) (stoppedSpace_le_finiteTime hτ hfinite hnull)
  have hi : @IndepFun Ω Ω (ℝ≥0 → ℝ) mΩ hτ.measurableSpace inferInstance id
      (fun ω t => BrownianStoppingRestart.future (B := FilteredBrownianRepair.repair (μ := μ) B)
        (finiteTime τ) t ω) μ := by
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hI
  have he : (fun ω t => BrownianStoppingRestart.future
      (B := FilteredBrownianRepair.repair (μ := μ) B) (finiteTime τ) t ω) =ᵐ[μ]
      (fun ω t => future (B := B) τ t ω) := by
    filter_upwards [FilteredBrownianRepair.repair_ae_eq hB hcont] with ω hω
    funext t
    simp only [future, BrownianStoppingRestart.future, hω]
  simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using
    hi.congr EventuallyEq.rfl he

/-- Any measurable stopped-past observable is independent of the future path. -/
theorem indepFun_future {E : Type*} [MeasurableSpace E]
    (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    {Z : Ω → E} (hZ : Measurable[hτ.measurableSpace] Z) :
    IndepFun Z (fun ω t => future (B := B) τ t ω) μ := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_future hB hcont hnull hτ hfinite) hZ.comap_le

/-- Convenience form for finite nonnegative-real stopping times and an
almost-everywhere continuous original driver. -/
theorem future_hasLaw_finite (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) :
    HasLaw (fun ω t => B (τ ω + t) ω - B (τ ω) ω) gaussianLimit μ := by
  simpa only [future, finiteTime, WithTop.untopD_coe] using
    future_hasLaw hB hcont hnull hτ (ae_of_all μ fun _ => WithTop.coe_ne_top)

theorem indepFun_future_finite {E : Type*} [MeasurableSpace E]
    (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    {Z : Ω → E} (hZ : Measurable[hτ.measurableSpace] Z) :
    IndepFun Z (fun ω t => B (τ ω + t) ω - B (τ ω) ω) μ := by
  simpa only [future, finiteTime, WithTop.untopD_coe] using
    indepFun_future hB hcont hnull hτ (ae_of_all μ fun _ => WithTop.coe_ne_top) hZ

end Probability
end ItoPort.BrownianStoppingRestartAE
