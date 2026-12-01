import ItoPort.CIRStoppingRestart

/-! Arbitrary measurable future-path marks at actual fixed-state returns.
This applies to entire policy-cycle marks, not only one threshold leg. The
canonical composite must be measurable; the observable on all arbitrary
paths need not be. Law and independence from the full stopped past follow
from the actual Brownian restart and CIR path identification.
-/
noncomputable section
set_option maxHeartbeats 200000
namespace ItoPort.CIRRegenerativeFunctional
open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoLocalMartingale
open scoped NNReal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
  (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "τf" => BrownianStoppingRestartAE.finiteTime τ

include hτ hfinite

omit [MeasurableSpace E] in
theorem observable_eq_canonical
    (hhit : ∀ᵐ ω ∂μ, (S).process (τf ω) ω = a)
    (φ : (ℝ≥0 → ℝ) → E) :
    (fun ω => φ (fun t => (S).process (τf ω+t) ω)) =ᵐ[μ]
      (fun ω => φ (CIRLampertiFunctional.pathMap F a hF ha
        (fun t => BrownianStoppingRestartAE.future (B := B) τ t ω))) := by
  have hp := CIRStoppingRestart.path_identification hBF hcont hnull F x hF hx
    hτ hfinite ha hhit
  filter_upwards [hp] with ω hw
  exact congrArg φ (funext hw)

theorem observable_hasLaw
    (hhit : ∀ᵐ ω ∂μ, (S).process (τf ω) ω = a)
    (φ : (ℝ≥0 → ℝ) → E)
    (hφ : Measurable (fun w => φ (CIRLampertiFunctional.pathMap F a hF ha w))) :
    HasLaw (fun ω => φ (fun t => (S).process (τf ω+t) ω))
      (gaussianLimit.map (fun w => φ (CIRLampertiFunctional.pathMap F a hF ha w))) μ := by
  have hM : HasLaw (fun w => φ (CIRLampertiFunctional.pathMap F a hF ha w))
      (gaussianLimit.map (fun w => φ (CIRLampertiFunctional.pathMap F a hF ha w))) gaussianLimit :=
    ⟨hφ.aemeasurable,rfl⟩
  exact (hM.comp (BrownianStoppingRestartAE.future_hasLaw hBF hcont hnull hτ hfinite)).congr
    (observable_eq_canonical (τ := τ) (a := a) hBF hcont hnull F x hF hx hτ hfinite ha hhit φ)

theorem observable_indepFun
    (hhit : ∀ᵐ ω ∂μ, (S).process (τf ω) ω = a)
    (φ : (ℝ≥0 → ℝ) → E)
    (hφ : Measurable (fun w => φ (CIRLampertiFunctional.pathMap F a hF ha w)))
    {D : Type*} [MeasurableSpace D] {Z : Ω → D}
    (hZ : Measurable[hτ.measurableSpace] Z) :
    IndepFun Z (fun ω => φ (fun t => (S).process (τf ω+t) ω)) μ := by
  have hi := (BrownianStoppingRestartAE.indepFun_future hBF hcont hnull hτ hfinite hZ).comp
    measurable_id hφ
  exact hi.congr EventuallyEq.rfl
    (observable_eq_canonical (τ := τ) (a := a) hBF hcont hnull F x hF hx hτ hfinite ha hhit φ).symm

end ItoPort.CIRRegenerativeFunctional
