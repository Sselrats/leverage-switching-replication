import ItoPort.CIRLampertiFunctional
import ItoPort.BrownianStoppingRestartAE
import ItoPort.ActualCIRControl
import Mathlib.Probability.Independence.Integration

/-!
Restart at a fixed state on a stopped-past event. This is needed when a
two-sided exit may hit either endpoint: no global fixed-hit-state assumption
is imposed. The future law, independence, and original-driver identification
are derived from the actual Brownian stopping theorem and Lamperti uniqueness.
-/

noncomputable section
namespace ItoPort.CIRStoppingRestartEvent
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
  (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "τf" => BrownianStoppingRestartAE.finiteTime τ
local notation "future" => BrownianStoppingRestartAE.future (B := B) τ

include hτ hfinite in
theorem path_identification_on_hit : ∀ᵐ ω ∂μ, (S).process (τf ω) ω = a →
    ∀ t, (S).process (τf ω + t) ω =
      CIRLampertiFunctional.pathMap F a hF ha (fun s => future s ω) t := by
  let R := ActualCIRControl.driver (μ := μ) B
  have hR := ActualCIRControl.driver_filtered hBF hcont hnull
  have hRc : ∀ ω, Continuous (fun t => R t ω) := ActualCIRControl.driver_continuous
  let W := fun ω t => R (τf ω + t) ω - R (τf ω) ω
  have hW : HasLaw W gaussianLimit μ :=
    BrownianStoppingRestartAE.future_hasLaw hR (ae_of_all _ hRc) hnull hτ hfinite
  have hWc : ∀ ω, Continuous (W ω) := fun ω =>
    ((hRc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hs := CIRLampertiFunctional.shifted_formula hR.toIsPreBrownianReal
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous F x hF hx
  have hp := CIRLampertiFunctional.pathMap_formula F a hF ha hW hWc
  filter_upwards [hs, hp, ActualCIRControl.driver_ae_eq hBF hcont]
    with ω hs hp hd hh
  have heq : ∀ t, Real.sqrt ((S).process (τf ω + t) ω) = Real.sqrt a +
      (∫ s, CIRLamperti.drift F (Real.sqrt ((S).process (τf ω + s) ω))
        ∂timeMeasure_T t) + CIRLamperti.noise F * (W ω t - W ω 0) := by
    intro t
    have ht := hs (τf ω) t
    change Real.sqrt ((S).process (τf ω + t) ω) =
      Real.sqrt ((S).process (τf ω) ω) +
      (∫ s, CIRLamperti.drift F (Real.sqrt ((S).process (τf ω + s) ω)) ∂timeMeasure_T t) +
      CIRLamperti.noise F * (R (τf ω + t) ω - R (τf ω) ω) at ht
    rw [hh] at ht
    simpa only [W, add_zero, sub_self, sub_zero] using ht
  have he := CIRLamperti.positive_path_unique (F := F) (by linarith)
    (Real.continuous_sqrt.comp (((S).continuous ω).comp (continuous_const.add continuous_id)))
    (Real.continuous_sqrt.comp ((CIRLampertiFunctional.canonical F a hF ha).continuous (W ω)))
    (fun t => Real.sqrt_pos.2 ((S).positive (τf ω + t) ω))
    (fun t => Real.sqrt_pos.2 ((CIRLampertiFunctional.canonical F a hF ha).positive t (W ω)))
    heq hp
  intro t
  have hv := (Real.sqrt_inj ((S).positive (τf ω + t) ω).le
    ((CIRLampertiFunctional.canonical F a hF ha).positive t (W ω)).le).mp (congrFun he t)
  change (S).process (τf ω + t) ω = CIRLampertiFunctional.pathMap F a hF ha (W ω) t at hv
  simpa only [W, R, hd, BrownianStoppingRestartAE.future] using hv

include hτ hfinite in
/-- Actual stopped-event restart for any integrable measurable path observable.
The observable's integrability is under the explicit canonical law, not an
assumed moment or independence of the actual restarted path. -/
theorem expected_functional_on_event {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A)
    (hhit : ∀ᵐ ω ∂μ, ω ∈ A → (S).process (τf ω) ω = a)
    {φ : (ℝ≥0 → ℝ) → ℝ}
    (hφ : Measurable (fun w => φ (CIRLampertiFunctional.pathMap F a hF ha w)))
    (hφi : Integrable (fun w => φ (CIRLampertiFunctional.pathMap F a hF ha w)) gaussianLimit) :
    Integrable (A.indicator (fun ω => φ (fun t => (S).process (τf ω + t) ω))) μ ∧
      (∫ ω, A.indicator (fun ω => φ (fun t => (S).process (τf ω + t) ω)) ω ∂μ) =
        μ.real A * ∫ w, φ (CIRLampertiFunctional.pathMap F a hF ha w) ∂gaussianLimit := by
  classical
  let P := fun ω => CIRLampertiFunctional.pathMap F a hF ha (fun t => future t ω)
  have hW := BrownianStoppingRestartAE.future_hasLaw hBF hcont hnull hτ hfinite
  have hPi : Integrable (fun ω => φ (P ω)) μ := hW.integrable_comp hφi
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
  have he : A.indicator (fun ω => φ (fun t => (S).process (τf ω + t) ω)) =ᵐ[μ]
      A.indicator (fun ω => φ (P ω)) := by
    filter_upwards [path_identification_on_hit hBF hcont hnull F x hF hx hτ hfinite ha,
      hhit] with ω hω hh
    by_cases hm : ω ∈ A
    · simp only [indicator_of_mem hm]
      exact congrArg φ (funext (hω (hh hm)))
    · simp only [indicator_of_notMem hm]
  have hZi : Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hAm
  have hZm : Measurable[hτ.measurableSpace] (A.indicator (fun _ : Ω => (1 : ℝ))) :=
    measurable_const.indicator hA
  have hind : IndepFun (A.indicator (fun _ : Ω => (1 : ℝ))) (fun ω => φ (P ω)) μ :=
    (BrownianStoppingRestartAE.indepFun_future hBF hcont hnull hτ hfinite hZm).comp
      measurable_id hφ
  refine ⟨(hPi.indicator hAm).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  have hprod : A.indicator (fun ω => φ (P ω)) =
      fun ω => A.indicator (fun _ : Ω => (1 : ℝ)) ω * φ (P ω) := by
    funext ω
    by_cases hm : ω ∈ A <;> simp [hm]
  rw [hprod, hind.integral_fun_mul_eq_mul_integral hZi.aestronglyMeasurable hPi.aestronglyMeasurable,
    integral_indicator_const _ hAm]
  have hmean : (∫ ω, φ (P ω) ∂μ) =
      ∫ w, φ (CIRLampertiFunctional.pathMap F a hF ha w) ∂gaussianLimit :=
    hW.integral_comp hφ.aestronglyMeasurable
  rw [hmean]
  simp


include hτ hfinite in
/-- Whole-state-path-law form for globally measurable observables. -/
theorem expected_observable_on_event {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A)
    (hhit : ∀ᵐ ω ∂μ, ω ∈ A → (S).process (τf ω) ω = a)
    {φ : (ℝ≥0 → ℝ) → ℝ} (hφ : Measurable φ)
    (hφi : Integrable φ (CIRLampertiFunctional.pathLaw F a hF ha)) :
    Integrable (A.indicator (fun ω => φ (fun t => (S).process (τf ω + t) ω))) μ ∧
      (∫ ω, A.indicator (fun ω => φ (fun t => (S).process (τf ω + t) ω)) ω ∂μ) =
        μ.real A * ∫ w, φ w ∂CIRLampertiFunctional.pathLaw F a hF ha := by
  have he := expected_functional_on_event hBF hcont hnull F x hF hx hτ hfinite ha hA hhit
    (hφ.comp (CIRLampertiFunctional.pathMap_measurable F a hF ha))
    ((CIRLampertiFunctional.pathMap_hasLaw F a hF ha).integrable_comp hφi)
  refine ⟨he.1, he.2.trans ?_⟩
  congr 1
  exact (CIRLampertiFunctional.pathMap_hasLaw F a hF ha).integral_comp hφ.aestronglyMeasurable

end ItoPort.CIRStoppingRestartEvent
