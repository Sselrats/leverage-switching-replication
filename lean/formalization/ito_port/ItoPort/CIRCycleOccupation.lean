import ItoPort.CIRLampertiFunctional
import ItoPort.DriftQuadraticVariation
import Mathlib.Probability.Process.Stopping

/-!
# Measurable stopped occupation primitives for actual cycle rewards

The reward process itself is continuous and adapted. Its actual time
primitive inherits both properties, hence evaluating it at a stopping time
is measurable in the stopped past. The exceptional infinite time is sent
to zero, matching the explicit finite-time representative used by restart.
-/

noncomputable section
namespace ItoPort.CIRCycleOccupation
open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal Topology

variable {Ω : Type*} {H : ℝ≥0 → Ω → ℝ}

def primitive (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s, H s ω ∂timeMeasure_T t

@[simp] theorem primitive_zero (H : ℝ≥0 → Ω → ℝ) (ω : Ω) : primitive H 0 ω = 0 := by
  simp [primitive, timeMeasure_T]

theorem primitive_continuous (hH : ∀ ω, Continuous (fun t => H t ω)) (ω : Ω) :
    Continuous (fun t => primitive H t ω) := by
  have hc : Continuous (fun s : ℝ => H s.toNNReal ω) := (hH ω).comp (by fun_prop)
  have hp := (intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable (μ := volume) a b) 0).comp NNReal.continuous_coe
  convert hp using 1
  funext t
  exact CIRLampertiFunctional.timeIntegral_eq_interval (fun s => H s ω) t

/-- Exact time translation of the actual occupation primitive. -/
theorem primitive_add (hH : ∀ ω, Continuous (fun t => H t ω))
    (s t : ℝ≥0) (ω : Ω) :
    primitive H (s + t) ω = primitive H s ω +
      ∫ r, H (s + r) ω ∂timeMeasure_T t :=
  CIRLampertiFunctional.timeIntegral_add (hH ω) s t

/-- A bounded reward gives an actual bound for every partial-cycle integral. -/
theorem primitive_increment_bound (hH : ∀ ω, Continuous (fun t => H t ω))
    {C : ℝ} (hbound : ∀ t ω, |H t ω| ≤ C) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    |primitive H t ω - primitive H s ω| ≤ C * ((t : ℝ) - s) :=
  DriftQuadraticVariation.abs_drift_sub_le hst le_rfl
    (hH ω).measurable.aestronglyMeasurable (ae_of_all _ fun r => hbound r ω)

section Filtration
variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Adaptedness is proved by clamping every integration time to its horizon,
then integrating a jointly measurable process in that fixed past. -/
theorem primitive_stronglyAdapted (hH : StronglyAdapted 𝓕 H)
    (hcont : ∀ ω, Continuous (fun t => H t ω)) : StronglyAdapted 𝓕 (primitive H) := by
  intro T
  let : MeasurableSpace Ω := 𝓕 T
  have hm (s : ℝ≥0) : Measurable (H (min s T)) :=
    ((hH (min s T)).mono (𝓕.mono (min_le_right s T))).measurable
  have hj : Measurable (Function.uncurry (fun s ω => H (min s T) ω)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (hcont ω).comp (continuous_id.min continuous_const)) hm
  have hi : StronglyMeasurable (fun ω => ∫ s, H (min s T) ω ∂timeMeasure_T T) :=
    hj.stronglyMeasurable.integral_prod_left
  convert hi using 1
  funext ω
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := timeMeasure) measurableSet_Ioc] with s hs
  rw [min_eq_left hs.2]

/-- The actual random-horizon integral; a never-finite horizon contributes zero. -/
def atStop (H : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if τ ω = ⊤ then 0 else stoppedValue (primitive H) τ ω

/-- The stopped definition equals the literal finite-representative integral everywhere. -/
theorem atStop_eq_integral (H : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    atStop H τ ω = ∫ t, H t ω ∂timeMeasure_T ((τ ω).untopD 0) := by
  classical
  by_cases ht : τ ω = ⊤
  · simp only [atStop, ht, ite_true, WithTop.untopD_top]
    exact (primitive_zero H ω).symm
  · simp only [atStop, ht, ite_false, stoppedValue]
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [← hs]
    rfl

/-- Completed occupation is measurable in the actual stopped sigma-algebra. -/
theorem atStop_measurable (hH : StronglyAdapted 𝓕 H)
    (hcont : ∀ ω, Continuous (fun t => H t ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : Measurable[hτ.measurableSpace] (atStop H τ) := by
  classical
  have ht : MeasurableSet[hτ.measurableSpace] {ω | τ ω = ⊤} :=
    (measurableSet_singleton ⊤).preimage hτ.measurable
  exact Measurable.ite ht measurable_const
    (measurable_stoppedValue ((primitive_stronglyAdapted hH hcont).isStronglyProgressive_of_continuous
      (primitive_continuous hcont)) hτ)

/-- The occupation earned between two ordered stopping times is measurable
in the later stopped past, as required for completed cycle marks. -/
theorem increment_measurable (hH : StronglyAdapted 𝓕 H)
    (hcont : ∀ ω, Continuous (fun t => H t ω))
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (hστ : σ ≤ τ) :
    Measurable[hτ.measurableSpace] (fun ω => atStop H τ ω - atStop H σ ω) :=
  (atStop_measurable hH hcont hτ).sub
    ((atStop_measurable hH hcont hσ).mono (hσ.measurableSpace_mono hτ hστ) le_rfl)

end Filtration
end ItoPort.CIRCycleOccupation
