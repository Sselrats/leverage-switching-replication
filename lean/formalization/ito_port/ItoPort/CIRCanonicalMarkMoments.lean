import ItoPort.CIRIntegrableIndependentLegs

/-! Genuine moments for the canonical Gaussian-space signed/absolute marks.
The proved actual first-hit law transfers the Green moments to the concrete
canonical functional. No moment or independence of a new excursion is assumed.
-/
noncomputable section
namespace ItoPort.CIRCanonicalMarkMoments
open MeasureTheory ProbabilityTheory Switching
open MathFin.ItoLocalMartingale
open scoped NNReal
open CIRIntegrableRegenerativeMarks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F a : ℝ) (hF : 1 < F) (ha : 0 < a) (b : ℝ) (hb : 0 < b)
  (f : ℝ → ℝ) (hf : Continuous f)

include hb hf in
theorem identDistrib :
    IdentDistrib (CIRIntegrableFirstHitMarks.firstMark hBF hcont hnull F a hF ha b f)
      (canonicalMark F a hF ha b f) μ gaussianLimit := by
  have h := CIRIntegrableIndependentLegs.firstMark_hasLaw hBF hcont hnull F a hF ha b hb f hf
  exact ⟨h.aemeasurable, (canonicalMark_measurable F a hF ha b f hf).aemeasurable, h.map_eq⟩

include hBF hcont hnull hb hf in
theorem integrable (hi : Integrable f (GammaMeasure.law F)) :
    Integrable (canonicalMark F a hF ha b f) gaussianLimit :=
  (identDistrib hBF hcont hnull F a hF ha b hb f hf).integrable_iff.mp
    (CIRIntegrableFirstHitMarks.firstMark_integrable hBF hcont hnull F a hF ha b hb hi)

include hBF hcont hnull hb hf in
theorem means (hi : Integrable f (GammaMeasure.law F)) :
    (∫ w, (canonicalMark F a hF ha b f w).1 ∂gaussianLimit) =
        ActualCIRHittingMean.greenMean F a b ∧
      (∫ w, (canonicalMark F a hF ha b f w).2.1 ∂gaussianLimit) =
        CIRIntegrableFirstHitMarks.greenReward F a b f ∧
      (∫ w, (canonicalMark F a hF ha b f w).2.2 ∂gaussianLimit) =
        CIRIntegrableFirstHitMarks.greenReward F a b (fun y => |f y|) := by
  have hd := identDistrib hBF hcont hnull F a hF ha b hb f hf
  have hm := CIRIntegrableFirstHitMarks.firstMark_means hBF hcont hnull F a hF ha b hb hi
  exact ⟨(hd.comp measurable_fst).integral_eq.symm.trans hm.1,
    (hd.comp measurable_snd.fst).integral_eq.symm.trans hm.2.1,
    (hd.comp measurable_snd.snd).integral_eq.symm.trans hm.2.2⟩

end ItoPort.CIRCanonicalMarkMoments
