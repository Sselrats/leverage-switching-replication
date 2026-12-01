import ItoPort.CIRLyapunovFormula
import ItoPort.CIRConstructedMean
import ItoPort.FilteredBrownianRepair

/-!
# An actual positive CIR solution, with no Lyapunov premise

The stopped Lyapunov estimate is supplied by its proof in
`CIRLyapunovFormula`, rather than by a caller. The resulting solution is
defined at every nonnegative time. On every finite horizon its noise is
the genuine Itô integral of the literal square-root coefficient.

The construction also works in a supplied Brownian filtration containing
the ambient measurable null sets at time zero. The final existence theorem
repairs an a.e.-continuous driver on a single null event and preserves that
filtration. No assertion of optimal switching control is made here.
-/

noncomputable section
namespace ItoPort.CIRConstructedProcess

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- A solution records actual finite-horizon Itô classes and their coefficient
identification. The equation and first moments are properties to be proved,
not hypotheses required by `construct`. -/
structure Solution (hBmeas : ∀ t, Measurable (B t)) (F x : ℝ) where
  process : ℝ≥0 → Ω → ℝ
  continuous : ∀ ω, Continuous (fun t => process t ω)
  adapted : StronglyAdapted (augFiltration (μ := μ) hBmeas) process
  initial : ∀ ω, process 0 ω = x
  positive : ∀ t ω, 0 < process t ω
  measurable : Measurable (Function.uncurry process)
  integrable : ∀ t, Integrable (process t) μ
  integrable_prod : ∀ T, Integrable (Function.uncurry process) ((timeMeasure_T T).prod μ)
  diffusionClass : ∀ T, Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)
  diffusionClass_coe : ∀ T,
    ⇑(diffusionClass T) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => Real.sqrt (2 * process z.1 z.2 / F)
  equation : ∀ T, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
    process t ω = x + (∫ s, (1 - process s ω) ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas (diffusionClass T) t ω
  mean : ∀ t, (∫ ω, process t ω ∂μ) = 1 + (x - 1) * Real.exp (-(t : ℝ))
  uniform_abs_mean : ∀ t, (∫ ω, |process t ω| ∂μ) ≤ max 1 x

/-- Construct the solution from the Brownian driver and the paper's parameter
conditions. No SDE, moment formula, nonexplosion, or Lyapunov bound is assumed. -/
def construct (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x) : Solution (μ := μ) hBmeas F x where
  process := CIRUnclippedPath.process hB hBmeas hBcont F x hF hx
  continuous := CIRUnclippedPath.process_continuous hB hBmeas hBcont F x hF hx
  adapted := CIRUnclippedPath.process_adapted hB hBmeas hBcont F x hF hx
    (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx)
  initial := CIRUnclippedPath.process_zero hB hBmeas hBcont F x hF hx
  positive := CIRUnclippedPath.process_positive hB hBmeas hBcont F x hF hx
  measurable := CIRUnclippedMoments.process_measurable hB hBmeas hBcont F x hF hx
    (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx)
  integrable := fun t =>
    (CIRUnclippedMoments.process_integrable_and_mean_le hB hBmeas hBcont F x hF hx
      (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx) t).1
  integrable_prod := CIRUnclippedMoments.process_integrable_prod hB hBmeas hBcont F x hF hx
    (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx)
  diffusionClass := CIRUnclippedEquation.diffusionClass hB hBmeas hBcont F x hF hx
    (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx)
  diffusionClass_coe := CIRUnclippedEquation.diffusionClass_coe hB hBmeas hBcont F x hF hx
    (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx)
  equation := CIRUnclippedEquation.equation hB hBmeas hBcont F x hF hx
    (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx)
  mean := CIRConstructedMean.process_mean_eq hB hBmeas hBcont F x hF hx
    (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx)
  uniform_abs_mean := CIRConstructedMean.integral_abs_process_le hB hBmeas hBcont F x hF hx
    (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx)

/-- Nonexplosion is proved for the actual clipping exits, on one event for
all finite horizons. -/
theorem exits_unbounded_ae (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n,
      (T : WithTop ℝ≥0) <
        CIRGlobalClippingFamily.exit hB hBmeas hBcont F x hF hx n ω :=
  CIRUnclippedPath.exits_unbounded_ae hB hBmeas hBcont F x hF hx
    (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx)

/-- The integer-horizon noise representatives give the actual equation on
one probability-one event for every time, without an infinite-horizon L² assumption. -/
theorem equation_allTimes (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (construct hB hBmeas hBcont F x hF hx).process t ω =
        x + (∫ s, (1 - (construct hB hBmeas hBcont F x hF hx).process s ω)
          ∂timeMeasure_T t) +
        CIRUnclippedEquation.noise hB hBmeas hBcont F x hF hx
          (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx) t ω :=
  CIRUnclippedEquation.equation_allTimes hB hBmeas hBcont F x hF hx
    (CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx)

/-- The constructed state is adapted to any supplied Brownian filtration
containing the ambient measurable null sets at time zero. -/
theorem adapted_to_filtered {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    StronglyAdapted 𝓕 (construct hB.toIsPreBrownianReal hBmeas hBcont F x hF hx).process :=
  fun t => ((construct hB.toIsPreBrownianReal hBmeas hBcont F x hF hx).adapted t).mono
    (FilteredBrownianBridge.augmented_le hB hBmeas hnull t)

/-- Starting from an a.e.-continuous filtered Brownian motion, construct an
indistinguishable all-path continuous driver and an actual positive CIR solution
adapted to the original filtration. -/
theorem exists_filtered_solution {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hBcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    ∃ (C : ℝ≥0 → Ω → ℝ) (hCmeas : ∀ t, Measurable (C t))
      (S : Solution (μ := μ) hCmeas F x),
      IsFilteredPreBrownian C 𝓕 μ ∧
      (∀ ω, Continuous (fun t => C t ω)) ∧
      (∀ᵐ ω ∂μ, ∀ t, C t ω = B t ω) ∧ StronglyAdapted 𝓕 S.process := by
  let C := FilteredBrownianRepair.repair (μ := μ) B
  have hC := FilteredBrownianRepair.repair_isFilteredPreBrownian hB hBcont hnull
  have hCm := FilteredBrownianRepair.repair_measurable hB
  have hCc := FilteredBrownianRepair.repair_continuous (μ := μ) (B := B)
  refine ⟨C, hCm, construct hC.toIsPreBrownianReal hCm hCc F x hF hx,
    hC, hCc, FilteredBrownianRepair.repair_ae_eq hB hBcont, ?_⟩
  exact adapted_to_filtered hC hCm hCc hnull F x hF hx

end ItoPort.CIRConstructedProcess
