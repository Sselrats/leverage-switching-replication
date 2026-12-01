import ItoPort.ExtendedPayoff
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Nonnegative changes of payoff units preserve one-sided extended expectations,
including the minus-infinite branch. -/

noncomputable section
namespace ItoPort.ExtendedPayoffScaling
open MeasureTheory Filter
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem positivePart_const_mul {Y : Ω → ℝ} (hpos : Integrable (fun ω => max (Y ω) 0) μ)
    {a : ℝ} (ha : 0 ≤ a) : Integrable (fun ω => max (a * Y ω) 0) μ := by
  simpa only [mul_max_of_nonneg _ _ ha, mul_zero] using hpos.const_mul a

theorem expectation_const_mul {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ)
    (hpos : Integrable (fun ω => max (Y ω) 0) μ) {a : ℝ} (ha : 0 ≤ a) :
    ExtendedPayoff.expectation μ (fun ω => a * Y ω) (hY.const_mul a)
      (positivePart_const_mul hpos ha) =
      (a : EReal) * ExtendedPayoff.expectation μ Y hY hpos := by
  unfold ExtendedPayoff.expectation
  simp_rw [show ∀ ω, -(a * Y ω) = a * -Y ω by intro ω; ring,
    ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
    max_eq_left ha]
  exact (EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha)
    (EReal.coe_ne_top a)).symm

theorem expectation_congr_ae {Y Z : Ω → ℝ}
    (hY : AEStronglyMeasurable Y μ) (hpY : Integrable (fun ω => max (Y ω) 0) μ)
    (hZ : AEStronglyMeasurable Z μ) (hpZ : Integrable (fun ω => max (Z ω) 0) μ)
    (hYZ : Y =ᵐ[μ] Z) :
    ExtendedPayoff.expectation μ Y hY hpY = ExtendedPayoff.expectation μ Z hZ hpZ := by
  unfold ExtendedPayoff.expectation
  congr 1
  · exact congrArg (fun x : ℝ≥0∞ => (x : EReal))
      (lintegral_congr_ae (hYZ.mono fun _ h => congrArg ENNReal.ofReal h))
  · exact congrArg (fun x : ℝ≥0∞ => (x : EReal))
      (lintegral_congr_ae (hYZ.mono fun _ h => congrArg (fun y => ENNReal.ofReal (-y)) h))

theorem liminf_const_mul {ι : Type*} (l : Filter ι) [l.NeBot]
    (g : ι → EReal) {a : ℝ} (ha : 0 ≤ a) :
    liminf (fun t => (a : EReal) * g t) l = (a : EReal) * liminf g l :=
  EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha) (EReal.coe_ne_top a)

end ItoPort.ExtendedPayoffScaling
