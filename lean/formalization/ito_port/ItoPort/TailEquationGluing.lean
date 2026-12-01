import ItoPort.StoppedDrift

/-!
# Joining the drift equations of a past path and a tail continuation

The integral over the clamped past and the tail indicator integral sum to the
full drift integral. Common-event agreement of the two paths on the old interval
then joins their actual integral equations. The noise remains an explicit sum;
identifying it with one Itô class is a separate stochastic-algebra step.
-/

noncomputable section

namespace ItoPort.TailEquationGluing

open MeasureTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal

theorem integral_split_tail (a t : ℝ≥0) {f : ℝ≥0 → ℝ}
    (hf : Integrable f (timeMeasure_T t)) :
    (∫ s, f s ∂timeMeasure_T (min t a)) +
      (∫ s, if a < s then f s else 0 ∂timeMeasure_T t) =
      ∫ s, f s ∂timeMeasure_T t := by
  classical
  have hhead : (∫ s, f s ∂timeMeasure_T (min t a)) =
      ∫ s, (Iic a).indicator f s ∂timeMeasure_T t := by
    change (∫ s in Ioc (0 : ℝ≥0) (min t a), f s ∂timeMeasure) =
      ∫ s in Ioc (0 : ℝ≥0) t, (Iic a).indicator f s ∂timeMeasure
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
  have htail : (fun s => if a < s then f s else 0) = (Ioi a).indicator f := by
    funext s
    simp only [Set.indicator, mem_Ioi]
  rw [hhead, htail, ← integral_add (hf.indicator measurableSet_Iic) (hf.indicator measurableSet_Ioi)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : a < s <;> simp [hs, le_of_not_gt, not_le_of_gt]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Joining two common-event equations retains the old noise evaluated at the
clamped time and the new noise evaluated at the current time. -/
theorem equation_of_past_and_tail (a T : ℝ≥0) (x₀ : ℝ) (b : ℝ → ℝ)
    (X U M N : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a → X t ω = x₀ +
      (∫ s, b (X s ω) ∂timeMeasure_T t) + M t ω)
    (hU : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → U t ω = X (min t a) ω +
      (∫ s, if a < s then b (U s ω) else 0 ∂timeMeasure_T t) + N t ω)
    (hagree : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a → U t ω = X t ω)
    (hint : ∀ᵐ ω ∂μ, Integrable (fun s => b (U s ω)) (timeMeasure_T T)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → U t ω = x₀ +
      (∫ s, b (U s ω) ∂timeMeasure_T t) + (M (min t a) ω + N t ω) := by
  filter_upwards [hX, hU, hagree, hint] with ω hX hU hagree hint
  intro t ht
  have hhead : (∫ s, b (X s ω) ∂timeMeasure_T (min t a)) =
      ∫ s, b (U s ω) ∂timeMeasure_T (min t a) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact congrArg b (hagree s (hs.2.trans (min_le_right t a))).symm
  have hsplit := integral_split_tail a t (StoppedDrift.integrable_to_bound ht hint)
  rw [hU t ht, hX (min t a) (min_le_right t a), hhead]
  linarith

end ItoPort.TailEquationGluing
