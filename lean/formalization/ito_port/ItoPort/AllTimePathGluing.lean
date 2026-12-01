import ItoPort.FiniteHorizonUniqueness

/-!
# Gluing compatible continuous paths on countably many finite horizons

The index chosen at each time is deterministic and exceeds that time. Compatibility
on a single common event identifies the patched path locally with one continuous
finite-horizon path. An ambient-measurable null envelope repairs the exceptional
paths to the constant initial state, within the existing measurable-null augmentation.
-/

noncomputable section

namespace ItoPort.AllTimePathGluing

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathFin.ItoIntegralL2 MathFin.ItoLocalMartingale
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- A deterministic integer horizon strictly larger than the requested time. -/
def horizonIndex (t : ℝ≥0) : ℕ := (exists_nat_gt t).choose

theorem lt_horizonIndex (t : ℝ≥0) : t < (horizonIndex t : ℝ≥0) :=
  (exists_nat_gt t).choose_spec

/-- Compatibility is simultaneous in all integer horizons and all shared times. -/
def Coherent (Y : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ m n : ℕ, ∀ t : ℝ≥0, t ≤ m → t ≤ n → Y m t ω = Y n t ω

/-- A measurable envelope of every incompatible outcome. -/
def badSet (Y : ℕ → ℝ≥0 → Ω → ℝ) : Set Ω :=
  toMeasurable μ {ω | ¬ Coherent Y ω}

theorem badSet_null (Y : ℕ → ℝ≥0 → Ω → ℝ)
    (hcompat : ∀ m n : ℕ, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      t ≤ m → t ≤ n → Y m t ω = Y n t ω) : μ (badSet (μ := μ) Y) = 0 := by
  rw [badSet, measure_toMeasurable]
  exact ae_iff.mp (ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => hcompat m n)

theorem badSet_measurable_nulls (Y : ℕ → ℝ≥0 → Ω → ℝ)
    (hcompat : ∀ m n : ℕ, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      t ≤ m → t ≤ n → Y m t ω = Y n t ω) :
    MeasurableSet[nullsAlg mΩ μ] (badSet (μ := μ) Y) :=
  MeasurableSpace.measurableSet_generateFrom
    ⟨measurableSet_toMeasurable μ _, badSet_null Y hcompat⟩

theorem coherent_of_not_mem_badSet (Y : ℕ → ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hω : ω ∉ badSet (μ := μ) Y) : Coherent Y ω := by
  by_contra h
  exact hω (subset_toMeasurable μ _ h)

def rawProcess (Y : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Y (horizonIndex t) t ω

theorem rawProcess_eq (Y : ℕ → ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hω : Coherent Y ω) (n : ℕ) {t : ℝ≥0} (ht : t ≤ n) :
    rawProcess Y t ω = Y n t ω :=
  hω (horizonIndex t) n t (lt_horizonIndex t).le ht

/-- Continuity follows locally from one compatible finite-horizon path. -/
theorem rawProcess_continuous (Y : ℕ → ℝ≥0 → Ω → ℝ)
    (hcont : ∀ n ω, Continuous fun t => Y n t ω) {ω : Ω} (hω : Coherent Y ω) :
    Continuous fun t => rawProcess Y t ω := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (hcont (horizonIndex t) ω).continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (lt_horizonIndex t)] with s hs
  exact rawProcess_eq Y hω (horizonIndex t) hs.le

/-- Exceptional paths are replaced by the initial constant path. -/
def process (Y : ℕ → ℝ≥0 → Ω → ℝ) (x₀ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ badSet (μ := μ) Y then x₀ else rawProcess Y t ω

theorem process_continuous (Y : ℕ → ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (hcont : ∀ n ω, Continuous fun t => Y n t ω) (ω : Ω) :
    Continuous fun t => process (μ := μ) Y x₀ t ω := by
  classical
  by_cases hω : ω ∈ badSet (μ := μ) Y
  · simpa only [process, ite_eq_left hω] using (continuous_const : Continuous fun _ : ℝ≥0 => x₀)
  · simpa only [process, ite_eq_right hω] using
      rawProcess_continuous Y hcont (coherent_of_not_mem_badSet Y hω)

theorem process_adapted (hBmeas : ∀ t, Measurable (B t))
    (Y : ℕ → ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (hadapt : ∀ n, StronglyAdapted (augFiltration (μ := μ) hBmeas) (Y n))
    (hcompat : ∀ m n : ℕ, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      t ≤ m → t ≤ n → Y m t ω = Y n t ω) :
    StronglyAdapted (augFiltration (μ := μ) hBmeas) (process (μ := μ) Y x₀) := by
  classical
  intro t
  apply StronglyMeasurable.piecewise
    ((le_sup_right : nullsAlg mΩ μ ≤ natFiltration hBmeas t ⊔ nullsAlg mΩ μ)
      _ (badSet_measurable_nulls Y hcompat))
  · exact stronglyMeasurable_const
  · exact hadapt (horizonIndex t) t

theorem process_zero (Y : ℕ → ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (hzero : ∀ n ω, Y n 0 ω = x₀) (ω : Ω) : process (μ := μ) Y x₀ 0 ω = x₀ := by
  simp only [process, rawProcess, hzero, ite_self]

/-- One event works for every integer horizon, including every endpoint. -/
theorem process_agrees (Y : ℕ → ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (hcompat : ∀ m n : ℕ, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      t ≤ m → t ≤ n → Y m t ω = Y n t ω) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ n → process (μ := μ) Y x₀ t ω = Y n t ω := by
  have hgood : ∀ᵐ ω ∂μ, ω ∉ badSet (μ := μ) Y := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using badSet_null Y hcompat
  filter_upwards [hgood] with ω hω n t ht
  rw [process, ite_eq_right hω]
  exact rawProcess_eq Y (coherent_of_not_mem_badSet Y hω) n ht

end ItoPort.AllTimePathGluing
