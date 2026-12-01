import ItoPort.CIRGlobalClippingFamily
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Conditional construction of a positive continuous localized CIR path

The family consists of the actual global clipped solutions. The explicitly named
`StoppedLyapunovBound` below is an unresolved input, not a theorem: its proof
requires the nonlinear stopped Itô formula. Conditional on that bound at integer
horizons, actual exit probabilities imply unbounded exits on one common event.

The pointwise limit of the clipped paths is eventually constant before each
localization time. A measurable-null repair gives an everywhere continuous,
positive process, adapted to the same measurable-null augmentation, with the
prescribed initial state and common-event agreement with every clipped path
through its own exit. This module does not construct an actual unclipped Itô
integrand or assert the unclipped SDE equation.
-/

noncomputable section

namespace ItoPort.CIRUnclippedPath

open MeasureTheory ProbabilityTheory Filter Set Topology
open CIRLocalization CIRExitTimes
open Switching.GammaLyapunov
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRGlobalClippingFamily.solution hB hBmeas hBcont F x hF hx
local notation "τ" => CIRGlobalClippingFamily.exit hB hBmeas hBcont F x hF hx

/-- The actual stopped state of the actual global clipped family. -/
def stopped (T : ℝ≥0) (n : ℕ) : Ω → ℝ :=
  stoppedState (lower x n) (upper x n) (S n).process T

/-- Explicit unresolved hypothesis. No result in this module proves this bound. -/
def StoppedLyapunovBound : Prop := ∀ m n : ℕ,
  (∫ ω, lyapunov (stopped hB hBmeas hBcont F x hF hx m n ω) ∂μ) ≤
    lyapunov x + 2 * (m : ℝ)

theorem stopped_pos (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    0 < stopped hB hBmeas hBcont F x hF hx T n ω :=
  CIRExitTimes.stoppedState_pos (lower_pos x n) (S n).continuous
    ⟨(CIRGlobalClippingFamily.initial_mem hB hBmeas hBcont F x hF hx n ω).1.le,
      (CIRGlobalClippingFamily.initial_mem hB hBmeas hBcont F x hF hx n ω).2.le⟩ T

theorem stopped_lyapunov_integrable (T : ℝ≥0) (n : ℕ) :
    Integrable (fun ω => lyapunov (stopped hB hBmeas hBcont F x hF hx T n ω)) μ :=
  CIRLocalization.stopped_lyapunov_integrable (lower_pos x n)
    (S n).adapted (S n).continuous
    (fun ω =>
      ⟨(CIRGlobalClippingFamily.initial_mem hB hBmeas hBcont F x hF hx n ω).1.le,
        (CIRGlobalClippingFamily.initial_mem hB hBmeas hBcont F x hF hx n ω).2.le⟩) T

theorem exit_boundary_coercive (T : ℝ≥0) (n : ℕ) (ω : Ω)
    (hτ : τ n ω ≤ (T : WithTop ℝ≥0)) :
    stopped hB hBmeas hBcont F x hF hx T n ω ≤ Real.exp (-((n : ℝ) + 1)) ∨
      2 * (((n : ℝ) + 1) - 1 + Real.log 2) ≤ stopped hB hBmeas hBcont F x hF hx T n ω := by
  rcases stoppedState_boundary_of_exit_le (S n).continuous
      (CIRGlobalClippingFamily.initial_mem hB hBmeas hBcont F x hF hx n ω) hτ with hl | hu
  · exact Or.inl (hl.le.trans (lower_le_base hx n))
  · exact Or.inr ((base_le_upper hx n).trans hu.ge)

/-- Conditional actual exit-probability decay at each integer horizon. -/
theorem exit_probabilities_tendsto_zero
    (hbound : StoppedLyapunovBound hB hBmeas hBcont F x hF hx) (m : ℕ) :
    Tendsto (fun n => μ.real {ω | τ n ω ≤ ((m : ℝ≥0) : WithTop ℝ≥0)}) atTop (𝓝 0) :=
  CIRExitBounds.exit_probabilities_tendsto_zero
    (fun n => ae_of_all μ (stopped_pos hB hBmeas hBcont F x hF hx m n))
    (stopped_lyapunov_integrable hB hBmeas hBcont F x hF hx m)
    (hbound m)
    (fun n => ae_of_all μ fun ω hω =>
      exit_boundary_coercive hB hBmeas hBcont F x hF hx m n ω hω)

/-- Conditional nonexplosion of the actual global-family exits, on one event for all times. -/
theorem exits_unbounded_ae
    (hbound : StoppedLyapunovBound hB hBmeas hBcont F x hF hx) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) < τ n ω :=
  CIRExitBounds.exit_times_unbounded_ae
    (exit_probabilities_tendsto_zero hB hBmeas hBcont F x hF hx hbound)

/-- Pointwise properties of the event used to construct the conditional path. -/
def Good (ω : Ω) : Prop :=
  Monotone (fun n => τ n ω) ∧
    (∀ n m : ℕ, n ≤ m → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω →
      (S n).process t ω = (S m).process t ω) ∧
    ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) < τ n ω

/-- The good event is conull only under the unresolved stopped expectation bound. -/
theorem good_ae (hbound : StoppedLyapunovBound hB hBmeas hBcont F x hF hx) :
    ∀ᵐ ω ∂μ, Good hB hBmeas hBcont F x hF hx ω := by
  filter_upwards [CIRGlobalClippingFamily.exit_mono hB hBmeas hBcont F x hF hx,
    CIRGlobalClippingFamily.compatible_ae hB hBmeas hBcont F x hF hx,
    exits_unbounded_ae hB hBmeas hBcont F x hF hx hbound] with ω hm hc hu
  exact ⟨hm, hc, hu⟩

/-- The actual pointwise limit; measurability holds even on nonconvergent outcomes. -/
def rawProcess (t : ℝ≥0) (ω : Ω) : ℝ := limUnder atTop (fun n : ℕ => (S n).process t ω)

theorem rawProcess_adapted : StronglyAdapted (augFiltration (μ := μ) hBmeas)
    (rawProcess hB hBmeas hBcont F x hF hx) := by
  intro t
  let : MeasurableSpace Ω := augFiltration (μ := μ) hBmeas t
  exact StronglyMeasurable.limUnder (fun n => (S n).adapted t)

/-- The limit is exactly the local path, including the actual exit endpoint. -/
theorem rawProcess_eq_on_good {ω : Ω} (hω : Good hB hBmeas hBcont F x hF hx ω)
    (n : ℕ) {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ τ n ω) :
    rawProcess hB hBmeas hBcont F x hF hx t ω = (S n).process t ω := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hω.2.1 n m hm t ht

theorem rawProcess_zero (ω : Ω) : rawProcess hB hBmeas hBcont F x hF hx 0 ω = x := by
  apply Tendsto.limUnder_eq
  convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)) using 1
  exact funext fun n => (S n).initial ω

/-- Local agreement with a path whose exit lies strictly in the future gives continuity. -/
theorem rawProcess_continuous_on_good {ω : Ω}
    (hω : Good hB hBmeas hBcont F x hF hx ω) :
    Continuous fun t => rawProcess hB hBmeas hBcont F x hF hx t ω := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨n, hn⟩ := hω.2.2 (t + 1)
  apply ((S n).continuous ω).continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (show t < t + 1 by simp)] with s hs
  exact rawProcess_eq_on_good hB hBmeas hBcont F x hF hx hω n
    ((WithTop.coe_le_coe.mpr hs.le).trans hn.le)

theorem rawProcess_positive_on_good {ω : Ω}
    (hω : Good hB hBmeas hBcont F x hF hx ω) (t : ℝ≥0) :
    0 < rawProcess hB hBmeas hBcont F x hF hx t ω := by
  obtain ⟨n, hn⟩ := hω.2.2 t
  rw [rawProcess_eq_on_good hB hBmeas hBcont F x hF hx hω n hn.le]
  exact (lower_pos x n).trans (inside_before_exit hn).1

/-- A measurable envelope, so the exceptional-path repair remains in the existing augmentation. -/
def badSet : Set Ω := toMeasurable μ {ω | ¬ Good hB hBmeas hBcont F x hF hx ω}

theorem badSet_null (hbound : StoppedLyapunovBound hB hBmeas hBcont F x hF hx) :
    μ (badSet hB hBmeas hBcont F x hF hx) = 0 := by
  rw [badSet, measure_toMeasurable]
  exact ae_iff.mp (good_ae hB hBmeas hBcont F x hF hx hbound)

theorem badSet_measurable_nulls
    (hbound : StoppedLyapunovBound hB hBmeas hBcont F x hF hx) :
    MeasurableSet[nullsAlg mΩ μ] (badSet hB hBmeas hBcont F x hF hx) :=
  MeasurableSpace.measurableSet_generateFrom
    ⟨measurableSet_toMeasurable μ _, badSet_null hB hBmeas hBcont F x hF hx hbound⟩

theorem good_of_not_mem_badSet {ω : Ω} (hω : ω ∉ badSet hB hBmeas hBcont F x hF hx) :
    Good hB hBmeas hBcont F x hF hx ω := by
  by_contra hn
  exact hω (subset_toMeasurable μ _ hn)

/-- Conditional localized path construction, with the initial constant path on the null exception. -/
def process (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ badSet hB hBmeas hBcont F x hF hx then x
    else rawProcess hB hBmeas hBcont F x hF hx t ω

theorem process_continuous (ω : Ω) :
    Continuous fun t => process hB hBmeas hBcont F x hF hx t ω := by
  classical
  by_cases hω : ω ∈ badSet hB hBmeas hBcont F x hF hx
  · simpa only [process, ite_eq_left hω] using (continuous_const : Continuous fun _ : ℝ≥0 => x)
  · simpa only [process, ite_eq_right hω] using
      rawProcess_continuous_on_good hB hBmeas hBcont F x hF hx
        (good_of_not_mem_badSet hB hBmeas hBcont F x hF hx hω)

theorem process_positive (t : ℝ≥0) (ω : Ω) : 0 < process hB hBmeas hBcont F x hF hx t ω := by
  classical
  by_cases hω : ω ∈ badSet hB hBmeas hBcont F x hF hx
  · simpa only [process, ite_eq_left hω] using hx
  · simpa only [process, ite_eq_right hω] using
      rawProcess_positive_on_good hB hBmeas hBcont F x hF hx
        (good_of_not_mem_badSet hB hBmeas hBcont F x hF hx hω) t

theorem process_zero (ω : Ω) : process hB hBmeas hBcont F x hF hx 0 ω = x := by
  simp only [process, rawProcess_zero, ite_self]

/-- Adaptedness of the repaired process uses the explicit unresolved expectation bound. -/
theorem process_adapted (hbound : StoppedLyapunovBound hB hBmeas hBcont F x hF hx) :
    StronglyAdapted (augFiltration (μ := μ) hBmeas) (process hB hBmeas hBcont F x hF hx) := by
  classical
  intro t
  apply StronglyMeasurable.piecewise
    ((le_sup_right : nullsAlg mΩ μ ≤ natFiltration hBmeas t ⊔ nullsAlg mΩ μ)
      _ (badSet_measurable_nulls hB hBmeas hBcont F x hF hx hbound))
  · exact stronglyMeasurable_const
  · exact rawProcess_adapted hB hBmeas hBcont F x hF hx t

/-- Conditional localization consistency holds on one event for every level and time. -/
theorem local_agreement_ae (hbound : StoppedLyapunovBound hB hBmeas hBcont F x hF hx) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω →
      process hB hBmeas hBcont F x hF hx t ω = (S n).process t ω := by
  have hgood : ∀ᵐ ω ∂μ, ω ∉ badSet hB hBmeas hBcont F x hF hx := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using badSet_null hB hBmeas hBcont F x hF hx hbound
  filter_upwards [hgood] with ω hω n t ht
  rw [process, ite_eq_right hω]
  exact rawProcess_eq_on_good hB hBmeas hBcont F x hF hx
    (good_of_not_mem_badSet hB hBmeas hBcont F x hF hx hω) n ht

/-- The localization times are the actual canonical first exits of the
constructed path, conditionally on the missing stopped expectation estimate. -/
theorem exit_eq_ae (hbound : StoppedLyapunovBound hB hBmeas hBcont F x hF hx) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      CIRExitTimes.exitTime (lower x n) (upper x n)
        (process hB hBmeas hBcont F x hF hx) ω = τ n ω := by
  filter_upwards [local_agreement_ae hB hBmeas hBcont F x hF hx hbound] with ω hω n
  apply CIRGlobalClippingFamily.withTop_eq_of_nat_caps
  intro k
  have he : StoppingApproximation.cap k
      (CIRExitTimes.exitTime (lower x n) (upper x n)
        (process hB hBmeas hBcont F x hF hx)) ω = StoppingApproximation.cap k (τ n) ω := by
    apply ExitTimeAgreement.cap_exitTime_eq_of_stopped_eq
      (process_continuous hB hBmeas hBcont F x hF hx) (S n).continuous k ω
    intro t _
    let ρ := ClippedCoefficientComparison.commonExit (lower x n) (upper x n)
      (process hB hBmeas hBcont F x hF hx) (S n).process
    have ht : (StoppingApproximation.cap t ρ ω : WithTop ℝ≥0) ≤ τ n ω := by
      rw [StoppingApproximation.coe_cap]
      exact (min_le_left _ _).trans (min_le_right _ _)
    have hh := hω n (StoppingApproximation.cap t ρ ω) ht
    simpa only [stoppedProcess, StoppingApproximation.cap,
      min_comm] using hh
  simpa only [StoppingApproximation.coe_cap] using
    congrArg (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) he

/-- All requested path properties are actually constructed, conditional on the
explicit missing stopped Lyapunov estimate. No unclipped SDE equation is asserted. -/
theorem exists_localized_path
    (hbound : StoppedLyapunovBound hB hBmeas hBcont F x hF hx) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous fun t => X t ω) ∧
      StronglyAdapted (augFiltration (μ := μ) hBmeas) X ∧
      (∀ ω, X 0 ω = x) ∧ (∀ t ω, 0 < X t ω) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω → X t ω = (S n).process t ω) :=
  ⟨process hB hBmeas hBcont F x hF hx,
    process_continuous hB hBmeas hBcont F x hF hx,
    process_adapted hB hBmeas hBcont F x hF hx hbound,
    process_zero hB hBmeas hBcont F x hF hx,
    process_positive hB hBmeas hBcont F x hF hx,
    local_agreement_ae hB hBmeas hBcont F x hF hx hbound⟩

end ItoPort.CIRUnclippedPath
