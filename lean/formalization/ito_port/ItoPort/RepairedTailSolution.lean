import ItoPort.TailLocalSolution
import ItoPort.AugmentedPathRepair
import ItoPort.FiniteTimeMoments
import ItoPort.PastForcing

/-!
# A repaired tail solution constructed from an actual old path

The old path supplies all-path continuity, adaptation to the existing measurable-null
augmentation, and genuine uniform second moments on its old interval. Its frozen
past is the forcing of the actual tail Picard construction. Repairing that
constructed solution produces an all-path continuous process in the same augmented
filtration, with unchanged raw integrand classes and ordinary product coefficient
identities. The construction is frozen after the new finite horizon.

No equation, continuity, or moment property of the new process is an input. The
old path need not itself solve an equation; joining its equation and noise to the
tail equation is a separate step. This module only composes existing constructions.
-/

noncomputable section

namespace ItoPort.RepairedTailSolution

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (T a : ℝ≥0) (haT : a ≤ T)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
  (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ)
  (hXcont : ∀ ω, Continuous (fun t => X t ω))
  (hXadapt : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
  {C : ℝ} (hXslice : ∀ s : ℝ≥0, s ≤ a → MemLp (X s) 2 μ)
  (hXbound : ∀ s : ℝ≥0, s ≤ a → (∫ ω, (X s ω) ^ 2 ∂μ) ≤ C)
  (hc : ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ < 1)

/-- The raw tail process uses the actual frozen old path as its forcing. -/
def rawProcess : ℝ≥0 → Ω → ℝ :=
  TailLocalSolution.process hB T a haT hBmeas hBcont hb hσ (PastForcing.frozenPast a X)
    (PastForcing.frozenPast_stronglyPredictable a hXadapt hXcont)
    (PastForcing.frozenPast_memLp T a hXadapt hXcont hXslice hXbound) hc

/-- The actual tail drift class, unchanged by subsequent path repair. -/
def driftClass : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  TailLocalSolution.driftClass hB T a haT hBmeas hBcont hb hσ (PastForcing.frozenPast a X)
    (PastForcing.frozenPast_stronglyPredictable a hXadapt hXcont)
    (PastForcing.frozenPast_memLp T a hXadapt hXcont hXslice hXbound) hc

/-- The actual raw tail diffusion class, unchanged by subsequent path repair. -/
def diffusionClass : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  TailLocalSolution.diffusionClass hB T a haT hBmeas hBcont hb hσ (PastForcing.frozenPast a X)
    (PastForcing.frozenPast_stronglyPredictable a hXadapt hXcont)
    (PastForcing.frozenPast_memLp T a hXadapt hXcont hXslice hXbound) hc

theorem rawProcess_continuousOn : ∀ᵐ ω ∂μ, ContinuousOn
    (fun t => rawProcess hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc t ω)
    (Icc 0 T) := by
  apply TailLocalSolution.process_continuousOn
  exact ae_of_all _ fun ω => (PastForcing.frozenPast_continuous a hXcont ω).continuousOn

/-- Concrete all-path continuous repair of the constructed tail process. -/
def process : ℝ≥0 → Ω → ℝ :=
  CIRLocalModification.continuousModification T x₀
    (rawProcess hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc)
    (rawProcess_continuousOn hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc)

/-- Explicit updated uniform moment constant from the two constructed classes. -/
def secondMomentBound : ℝ :=
  3 * (C + ((T : ℝ) - a) *
    ‖driftClass hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc‖ ^ 2 +
    ‖diffusionClass hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc‖ ^ 2)

theorem secondMomentBound_nonneg :
    0 ≤ secondMomentBound hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc := by
  have hC : 0 ≤ C := (integral_nonneg fun ω => sq_nonneg (X 0 ω)).trans (hXbound 0 bot_le)
  have hd : 0 ≤ (T : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast haT)
  unfold secondMomentBound
  positivity

theorem process_continuous (ω : Ω) : Continuous
    (fun t => process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc t ω) :=
  CIRLocalModification.continuousModification_continuous T x₀ _ _ ω

theorem process_stronglyAdapted : StronglyAdapted (augFiltration (μ := μ) hBmeas)
    (process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc) := by
  apply AugmentedPathRepair.continuousModification_stronglyAdapted
  exact TailLocalSolution.process_stronglyAdapted _ _ _ _ _ _ _ _ _ _ _ _

theorem process_stronglyPredictable : IsStronglyPredictable (augFiltration (μ := μ) hBmeas)
    (process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc) := by
  apply AugmentedPathRepair.continuousModification_stronglyPredictable
  exact TailLocalSolution.process_stronglyAdapted _ _ _ _ _ _ _ _ _ _ _ _

@[simp] theorem process_zero (hXzero : ∀ ω, X 0 ω = x₀) (ω : Ω) :
    process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc 0 ω = x₀ := by
  apply CIRLocalModification.continuousModification_zero
  intro ω
  simpa only [rawProcess, TailLocalSolution.process_zero, PastForcing.frozenPast, min_eq_left (show (0 : ℝ≥0) ≤ a from bot_le)]
    using hXzero ω

theorem process_frozen {t : ℝ≥0} (ht : T ≤ t) (ω : Ω) :
    process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc t ω =
      process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc T ω :=
  CIRLocalModification.continuousModification_frozen T x₀ _ _ ht ω

/-- The new process agrees with the old path at every old time on one event. -/
theorem process_eq_old_before : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a →
    process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc t ω = X t ω := by
  have he := AugmentedPathRepair.continuousModification_eq_forcing_before T a haT x₀
    (rawProcess hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc)
    (PastForcing.frozenPast a X)
    (rawProcess_continuousOn hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc)
    (TailLocalSolution.process_eq_forcing_before _ _ _ _ _ _ _ _ _ _ _ _)
  filter_upwards [he] with ω hω t ht
  exact (hω t ht).trans (PastForcing.frozenPast_eq_before a ht ω)

/-- Genuine slice L² and the same finite energy bound hold for every time,
including times after the new horizon, where the process is frozen. -/
theorem process_slice_moments (t : ℝ≥0) :
    MemLp (process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc t) 2 μ ∧
    (∫ ω, (process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc t ω) ^ 2 ∂μ)
      ≤ secondMomentBound hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc := by
  apply AugmentedPathRepair.continuousModification_uniform_second_moment
  · intro s hs
    exact (FiniteTimeMoments.tail_process_slice_moments hB T a haT hBmeas hBcont hb hσ
      (PastForcing.frozenPast a X) _ _ hc
      (fun v _ => hXslice (min v a) (min_le_right v a))
      (fun v _ => hXbound (min v a) (min_le_right v a)) hs).1
  · intro s hs
    exact (FiniteTimeMoments.tail_process_slice_moments hB T a haT hBmeas hBcont hb hσ
      (PastForcing.frozenPast a X) _ _ hc
      (fun v _ => hXslice (min v a) (min_le_right v a))
      (fun v _ => hXbound (min v a) (min_le_right v a)) hs).2

/-- Ordinary product L² follows from the actual fixed point and the repair. -/
theorem process_memLp : MemLp
    (Function.uncurry (process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc))
    2 ((timeMeasure_T T).prod μ) := by
  apply AugmentedPathRepair.continuousModification_memLp_product
  exact TailLocalSolution.process_memLp _ _ _ _ _ _ _ _ _ _ _ _

/-- The original drift input class represents the masked coefficient of the
repaired state in ordinary product measure. -/
theorem driftClass_ae_product :
    ⇑(driftClass hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc)
      =ᵐ[(timeMeasure_T T).prod μ] fun z => if a < z.1 then
        b (process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc z.1 z.2)
        else 0 := by
  apply AugmentedPathRepair.coefficient_ae_product T x₀ _ _ (fun t x => if a < t then b x else 0)
  exact TailLocalSolution.driftClass_ae _ _ _ _ _ _ _ _ _ _ _ _

/-- The original raw Itô input is retained; its coefficient equality is only
asserted in ordinary product measure after repairing the state. -/
theorem diffusionClass_ae_product :
    ⇑(diffusionClass hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc)
      =ᵐ[(timeMeasure_T T).prod μ] fun z => if a < z.1 then
        σ (process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc z.1 z.2)
        else 0 := by
  apply AugmentedPathRepair.coefficient_ae_product T x₀ _ _ (fun t x => if a < t then σ x else 0)
  exact TailLocalSolution.diffusionClass_ae _ _ _ _ _ _ _ _ _ _ _ _

/-- The actual frozen tail equation holds simultaneously at all times. -/
theorem process_integral_equation : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
    process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc t ω =
      X (min t a) ω +
      (∫ s in Ioc (0 : ℝ≥0) (min t T), if a < s then
        b (process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc s ω)
        else 0 ∂timeMeasure) +
      itoContinuousMod T hBmeas
        (diffusionClass hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc)
        (min t T) ω := by
  have he := AugmentedPathRepair.continuousModification_tail_integral_equation T a x₀ hBmeas
    (rawProcess hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc)
    (PastForcing.frozenPast a X)
    (rawProcess_continuousOn hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc) b
    (diffusionClass hB T a haT hBmeas hBcont hb hσ X hXcont hXadapt hXslice hXbound hc)
    (TailLocalSolution.process_integral_equation _ _ _ _ _ _ _ _ _ _ _ _)
  simpa only [process, PastForcing.frozenPast, min_assoc, min_eq_right haT] using he

/-- Every repaired drift path is integrable, by its actual continuity on a
compact time interval. -/
theorem process_drift_integrable (ω : Ω) : Integrable
    (fun s => b (process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc s ω))
    (timeMeasure_T T) := by
  have hcont := hb.continuous.comp
    (process_continuous hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc ω)
  exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The actual masked drift in the displayed equation is integrable as well. -/
theorem process_masked_drift_integrable (ω : Ω) : Integrable
    (fun s => if a < s then
      b (process hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc s ω) else 0)
    (timeMeasure_T T) := by
  convert! (process_drift_integrable hB T a haT hBmeas hBcont hb hσ x₀ X hXcont hXadapt hXslice hXbound hc ω).indicator
    (show MeasurableSet (Ioi a) from measurableSet_Ioi) using 1

end ItoPort.RepairedTailSolution
