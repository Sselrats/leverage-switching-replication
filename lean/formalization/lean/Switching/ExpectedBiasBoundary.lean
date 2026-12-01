import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Expected terminal-bias estimates for the verification argument

Linear growth and a uniform first-moment bound imply integrability of the
selected terminal bias and an explicit O(1/T) bound on its expected boundary
term. These statements apply to arbitrary random terminal labels, with
measurability of the selected bias supplied explicitly.

The CIR mean formula is an explicit input to the final specialization: this
module does not construct a CIR solution or prove that formula from an SDE.
No Ito formula, admissibility, or stochastic-control value theorem is asserted.
-/

noncomputable section
namespace Switching.ExpectedBiasBoundary
open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_of_linear_growth {X Y : Ω → ℝ} {K : ℝ}
    (hX : Integrable X μ) (hY : AEStronglyMeasurable Y μ)
    (hb : ∀ᵐ ω ∂μ, |Y ω| ≤ K * (1 + X ω)) : Integrable Y μ := by
  apply (((integrable_const 1).add hX).const_mul K).mono' hY
  simpa only [Real.norm_eq_abs, Pi.add_apply] using hb

theorem expected_abs_le {X Y : Ω → ℝ} {K : ℝ}
    (hX : Integrable X μ) (hY : AEStronglyMeasurable Y μ)
    (hb : ∀ᵐ ω ∂μ, |Y ω| ≤ K * (1 + X ω)) :
    (∫ ω, |Y ω| ∂μ) ≤ K * (1 + ∫ ω, X ω ∂μ) := by
  have hi := integrable_of_linear_growth hX hY hb
  have h := integral_mono_ae hi.abs (((integrable_const 1).add hX).const_mul K) hb
  simpa [integral_const_mul, integral_add (integrable_const 1) hX] using h

theorem abs_expectation_le {X Y : Ω → ℝ} {K : ℝ}
    (hX : Integrable X μ) (hY : AEStronglyMeasurable Y μ)
    (hb : ∀ᵐ ω ∂μ, |Y ω| ≤ K * (1 + X ω)) :
    |∫ ω, Y ω ∂μ| ≤ K * (1 + ∫ ω, X ω ∂μ) :=
  (abs_integral_le_integral_abs (f := Y)).trans (expected_abs_le hX hY hb)

/-- No measurability or independence of the label from the state is assumed
implicitly: the selected random bias is required to be measurable. -/
theorem selected_bias_integrable {ι : Type*} {h : ι → ℝ → ℝ}
    {α : Ω → ι} {X : Ω → ℝ} {K : ℝ}
    (hX : Integrable X μ) (hpos : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hY : AEStronglyMeasurable (fun ω => h (α ω) (X ω)) μ)
    (hb : ∀ i x, 0 ≤ x → |h i x| ≤ K * (1 + x)) :
    Integrable (fun ω => h (α ω) (X ω)) μ := by
  apply integrable_of_linear_growth hX hY
  filter_upwards [hpos] with ω hω using hb (α ω) (X ω) hω

theorem expected_boundary_bound {X Y : ℝ → Ω → ℝ} {K C : ℝ}
    (hK : 0 ≤ K) (hX : ∀ T, 0 ≤ T → Integrable (X T) μ)
    (hY : ∀ T, 0 ≤ T → AEStronglyMeasurable (Y T) μ)
    (hb : ∀ T, 0 ≤ T → ∀ᵐ ω ∂μ, |Y T ω| ≤ K * (1 + X T ω))
    (hm : ∀ T, 0 ≤ T → (∫ ω, X T ω ∂μ) ≤ C)
    (initial : ℝ) {T : ℝ} (hT : 0 < T) :
    |(initial - ∫ ω, Y T ω ∂μ) / T| ≤ (|initial| + K * (1 + C)) / T := by
  rw [abs_div, abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  calc
    |initial - ∫ ω, Y T ω ∂μ| ≤ |initial| + |∫ ω, Y T ω ∂μ| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le initial 0 (∫ ω, Y T ω ∂μ)
    _ ≤ |initial| + K * (1 + C) := by
      have he := abs_expectation_le (hX T hT.le) (hY T hT.le) (hb T hT.le)
      have hm' := mul_le_mul_of_nonneg_left (add_le_add_left (hm T hT.le) 1) hK
      linarith

theorem expected_boundary_tendsto_zero {X Y : ℝ → Ω → ℝ} {K C : ℝ}
    (hK : 0 ≤ K) (hX : ∀ T, 0 ≤ T → Integrable (X T) μ)
    (hY : ∀ T, 0 ≤ T → AEStronglyMeasurable (Y T) μ)
    (hb : ∀ T, 0 ≤ T → ∀ᵐ ω ∂μ, |Y T ω| ≤ K * (1 + X T ω))
    (hm : ∀ T, 0 ≤ T → (∫ ω, X T ω ∂μ) ≤ C) (initial : ℝ) :
    Tendsto (fun T => (initial - ∫ ω, Y T ω ∂μ) / T) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (g := fun T : ℝ => (|initial| + K * (1 + C)) / T)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact expected_boundary_bound hK hX hY hb hm initial hT
  · exact tendsto_id.const_div_atTop _

/-- Elementary consequence of the CIR mean formula; its stochastic derivation
is deliberately not hidden in this lemma. -/
theorem cir_mean_le {x T : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) :
    1 + (x - 1) * Real.exp (-T) ≤ 1 + x := by
  have he : 0 < Real.exp (-T) := Real.exp_pos _
  have he1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT)
  nlinarith [mul_nonneg hx (sub_nonneg.mpr he1)]

theorem expected_boundary_tendsto_zero_of_cir_mean {X Y : ℝ → Ω → ℝ} {K x : ℝ}
    (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hX : ∀ T, 0 ≤ T → Integrable (X T) μ)
    (hY : ∀ T, 0 ≤ T → AEStronglyMeasurable (Y T) μ)
    (hb : ∀ T, 0 ≤ T → ∀ᵐ ω ∂μ, |Y T ω| ≤ K * (1 + X T ω))
    (hm : ∀ T, 0 ≤ T → (∫ ω, X T ω ∂μ) = 1 + (x - 1) * Real.exp (-T))
    (initial : ℝ) :
    Tendsto (fun T => (initial - ∫ ω, Y T ω ∂μ) / T) atTop (𝓝 0) := by
  apply expected_boundary_tendsto_zero hK hX hY hb (C := 1 + x) _ initial
  intro T hT
  rw [hm T hT]
  exact cir_mean_le hx hT

end Switching.ExpectedBiasBoundary
end
