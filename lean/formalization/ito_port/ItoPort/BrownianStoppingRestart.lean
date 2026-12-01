import ItoPort.FilteredBrownianFuture
import ItoPort.StoppingApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Brownian restart at finite stopping times

Countable-valued upper stopping approximants factor bounded continuous cylinder
tests against the stopped sigma-algebra. Path continuity then passes this
identity to the actual finite stopping time. The limiting future law and
independence are conclusions, on the original supplied filtration.
-/

noncomputable section
namespace ItoPort.BrownianStoppingRestart
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal BigOperators BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The literal future increments at a finite random time. -/
def future (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ := B (τ ω + t) ω - B (τ ω) ω

omit [IsProbabilityMeasure μ] in
/-- Finite stopping times are measurable as nonnegative-real random variables. -/
theorem measurable_time {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) : Measurable τ := by
  simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0

omit [IsProbabilityMeasure μ] in
theorem future_measurable (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ ω, Continuous (fun t => B t ω)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    Measurable (future (B := B) τ t) := by
  have hBm : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable hcont (FilteredBrownianBridge.measurable hB)
  exact (hBm.comp (((measurable_time hτ).add_const t).prodMk measurable_id)).sub
    (hBm.comp ((measurable_time hτ).prodMk measurable_id))

/-- At countably-valued stopping times, each past event is decomposed into
measurable fixed-time slices. All slice expectations have the same Brownian law. -/
theorem setIntegral_future_of_countable (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ ω, Continuous (fun t => B t ω)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    (hcount : (range τ).Countable) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (I : Finset ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    (∫ ω in A, f (fun i => future (B := B) τ i ω) ∂μ) =
      μ.real A * ∫ w, f (fun i => w i) ∂gaussianLimit := by
  classical
  let : Countable (range τ) := hcount.to_subtype
  let S : range τ → Set Ω := fun s => A ∩ {ω | τ ω = s}
  have hS : ∀ s : range τ, MeasurableSet[𝓕 (s : ℝ≥0)] (S s) := by
    intro s
    have h := (hτ.measurableSet_inter_eq_iff A s).mp
      (hA.inter (hτ.measurableSet_eq' s))
    simpa only [WithTop.coe_inj] using h
  have hSm : ∀ s, MeasurableSet (S s) := fun s => 𝓕.le s _ (hS s)
  have hdis : Pairwise (fun s t => Disjoint (S s) (S t)) := by
    intro s t hst
    rw [Set.disjoint_left]
    intro ω hs ht
    exact hst (Subtype.ext (hs.2.symm.trans ht.2))
  have hunion : (⋃ s, S s) = A := by
    ext ω
    constructor
    · intro hω
      obtain ⟨s, hs⟩ := mem_iUnion.mp hω
      exact hs.1
    · intro hω
      exact mem_iUnion.mpr ⟨⟨τ ω, ⟨ω, rfl⟩⟩, hω, rfl⟩
  let C : ℝ := ∫ w, f (fun i => w i) ∂gaussianLimit
  have hfi : Integrable (fun ω => f (fun i => future (B := B) τ i ω)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp
      (Measurable.of_eval fun i => future_measurable hB hcont hτ i)).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
  have hslice : ∀ s, (∫ ω in S s, f (fun i => future (B := B) τ i ω) ∂μ) =
      ∫ _ in S s, C ∂μ := by
    intro s
    calc
      _ = ∫ ω in S s, f (fun i => FilteredBrownianFuture.future (B := B) s i ω) ∂μ := by
        apply setIntegral_congr_fun (hSm s)
        intro ω hω
        dsimp only [future, FilteredBrownianFuture.future]
        rw [show τ ω = (s : ℝ≥0) from hω.2]
      _ = μ.real (S s) * C := FilteredBrownianFuture.setIntegral_future hB s (hS s) I f
      _ = ∫ _ in S s, C ∂μ := by simp [C, Measure.real_def]
  calc
    _ = ∑' s, ∫ ω in S s, f (fun i => future (B := B) τ i ω) ∂μ := by
      rw [← hunion]; exact integral_iUnion hSm hdis hfi.integrableOn
    _ = ∑' s, ∫ _ in S s, C ∂μ := tsum_congr hslice
    _ = ∫ _ in A, C ∂μ := by
      rw [← hunion]; exact (integral_iUnion hSm hdis (integrable_const C).integrableOn).symm
    _ = _ := by simp [C, Measure.real_def]

/-- The genuine stopping-time factorization follows by bounded dominated
convergence along countably-valued upper dyadic stopping approximants. -/
theorem setIntegral_future (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ ω, Continuous (fun t => B t ω)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (I : Finset ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    (∫ ω in A, f (fun i => future (B := B) τ i ω) ∂μ) =
      μ.real A * ∫ w, f (fun i => w i) ∂gaussianLimit := by
  let τn : ℕ → Ω → ℝ≥0 := fun n ω => StoppingApproximation.roundUp n (τ ω)
  have hn : ∀ n, IsStoppingTime 𝓕 (fun ω => (τn n ω : WithTop ℝ≥0)) := by
    intro n
    simpa only [τn, StoppingApproximation.coe_roundUp] using nnrealApproxSeq_isStoppingTime 𝓕 hτ n
  have hc : ∀ n, (range (τn n)).Countable := by
    intro n
    apply (countable_range (fun k : ℕ => (k : ℝ≥0) / 2 ^ n)).mono
    rintro _ ⟨ω, rfl⟩
    exact ⟨⌈τ ω * (2 : ℝ≥0) ^ n⌉₊, rfl⟩
  have hAn : ∀ n, MeasurableSet[(hn n).measurableSpace] A := by
    intro n
    apply hτ.measurableSpace_mono (hn n) ?_ _ hA
    intro ω
    exact WithTop.coe_le_coe.mpr (StoppingApproximation.le_roundUp n (τ ω))
  have htest : ∀ n, (∫ ω in A, f (fun i => future (B := B) (τn n) i ω) ∂μ) =
      μ.real A * ∫ w, f (fun i => w i) ∂gaussianLimit :=
    fun n => setIntegral_future_of_countable hB hcont (hn n) (hc n) (hAn n) I f
  have hlim : Tendsto (fun n => ∫ ω in A, f (fun i => future (B := B) (τn n) i ω) ∂μ)
      atTop (𝓝 (∫ ω in A, f (fun i => future (B := B) τ i ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · intro n
      exact (f.continuous.measurable.comp (Measurable.of_eval fun i =>
        future_measurable hB hcont (hn n) i)).aestronglyMeasurable
    · exact integrable_const ‖f‖
    · intro n; exact Eventually.of_forall fun ω => f.norm_coe_le_norm _
    · apply Eventually.of_forall
      intro ω
      apply f.continuous.continuousAt.tendsto.comp
      apply tendsto_pi_nhds.mpr
      intro i
      exact ((hcont ω).continuousAt.tendsto.comp
        ((StoppingApproximation.roundUp_tendsto (τ ω)).add_const (i : ℝ≥0))).sub
        ((hcont ω).continuousAt.tendsto.comp (StoppingApproximation.roundUp_tendsto (τ ω)))
  exact tendsto_nhds_unique hlim (by simpa only [htest] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
      μ.real A * ∫ w, f (fun i => w i) ∂gaussianLimit) atTop _))

/-- Future increments at an actual finite stopping time have the Brownian
finite-dimensional distributions; no conditional-law premise is assumed. -/
theorem future_isPreBrownian (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ ω, Continuous (fun t => B t ω)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) :
    IsPreBrownianReal (future (B := B) τ) μ := by
  constructor
  intro I
  have hm : Measurable (fun ω (i : I) => future (B := B) τ i ω) :=
    Measurable.of_eval fun i => future_measurable hB hcont hτ i
  refine ⟨hm.aemeasurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ z, f z ∂μ.map (fun ω (i : I) => future (B := B) τ i ω)) = _
  rw [integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have he := setIntegral_future hB hcont hτ (A := univ) MeasurableSet.univ I f
  simp only [Measure.restrict_univ, probReal_univ, one_mul] at he
  exact he.trans (hasLaw_restrict_gaussianLimit.integral_comp
    f.continuous.measurable.aestronglyMeasurable)

/-- Whole-function law on the canonical Brownian product space. -/
theorem future_hasLaw (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ ω, Continuous (fun t => B t ω)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) :
    HasLaw (fun ω t => future (B := B) τ t ω) gaussianLimit μ :=
  (future_isPreBrownian hB hcont hτ).hasLaw_gaussianLimit
    (Measurable.of_eval fun t => future_measurable hB hcont hτ t).aemeasurable

/-- The entire restarted Brownian path is independent of the stopped
sigma-algebra of the original supplied filtration. -/
theorem indep_future (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ ω, Continuous (fun t => B t ω)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) :
    Indep hτ.measurableSpace (MeasurableSpace.comap
      (fun ω t => future (B := B) τ t ω) inferInstance) μ := by
  apply indep_comap_process_of_bcf hτ.measurableSpace_le
    (fun t => (future_measurable hB hcont hτ t).aemeasurable)
  intro A hA I f
  rw [setIntegral_future hB hcont hτ hA I f]
  congr 1
  exact ((future_hasLaw hB hcont hτ).integral_comp
    (f := fun w => f (fun i => w i))
    (f.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (i : ℝ≥0))).aestronglyMeasurable).symm

end ItoPort.BrownianStoppingRestart
