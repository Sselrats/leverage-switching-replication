import Switching.OccupationGap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passing common cutoffs through the switching term

Only the bias differences are integrated against switching measures.
Finite switching mass and bounded measurable differences imply their
integrability; common measurable cutoffs bounded in absolute value by one
and converging almost everywhere to one can then be removed by dominated
convergence. No integrability of an individual bias, and no first moment
of switching locations, is assumed.

The balance glue accepts convergence of the running integrals (or explicit
L1 convergence) and vanishing aggregate generator error. It does not
construct smooth cutoffs, justify compact tests or mollification, estimate
CIR generator errors, or establish a stochastic occupation balance.
-/

noncomputable section

namespace Switching.SwitchingCutoff

open MeasureTheory Set Filter
open scoped BigOperators Topology

section Integral

variable {State : Type*} [MeasurableSpace State]

theorem cutoff_mul_integrable (μ : Measure State) (f cutoff : State → ℝ)
    (hf : Integrable f μ) (hcutoff : AEStronglyMeasurable cutoff μ)
    (hbound : ∀ᵐ x ∂μ, |cutoff x| ≤ 1) :
    Integrable (fun x => cutoff x * f x) μ := by
  apply hf.abs.mono' (hcutoff.mul hf.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg (f x))

/-- A common cutoff can be removed from an integrable difference; finiteness
of the underlying measure is unnecessary once difference integrability is known. -/
theorem tendsto_integral_cutoff_mul (μ : Measure State) (f : State → ℝ)
    (cutoff : ℕ → State → ℝ) (hf : Integrable f μ)
    (hcutoff : ∀ N, AEStronglyMeasurable (cutoff N) μ)
    (hbound : ∀ N, ∀ᵐ x ∂μ, |cutoff N x| ≤ 1)
    (hlimit : ∀ᵐ x ∂μ, Tendsto (fun N => cutoff N x) atTop (𝓝 1)) :
    Tendsto (fun N => ∫ x, cutoff N x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun N => (hcutoff N).mul hf.aestronglyMeasurable) hf.abs
  · intro N
    filter_upwards [hbound N] with x hx
    simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg (f x))
  · filter_upwards [hlimit] with x hx
    simpa only [Pi.mul_apply, one_mul] using hx.mul_const (f x)

/-- The integral estimate needed for the running-side glue is explicit real
L1 convergence; it is not replaced by an assumed limit of signed integrals. -/
theorem tendsto_integral_of_abs_sub (μ : Measure State) (f : State → ℝ)
    (approx : ℕ → State → ℝ) (hf : Integrable f μ)
    (happrox : ∀ N, Integrable (approx N) μ)
    (hL1 : Tendsto (fun N => ∫ x, |approx N x - f x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, approx N x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hL1
  rw [← integral_sub (happrox N) hf]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => approx N x - f x)

end Integral

section Difference

variable {Label State : Type*}

/-- The same cutoff multiplies both labels before subtraction. This exact
identity requires no measurability or integrability of the individual biases. -/
theorem biasDifference_cutoff (h : Label → State → ℝ) (cutoff : State → ℝ)
    (e : OccupationGap.Edge Label) (x : State) :
    OccupationGap.biasDifference (fun i y => cutoff y * h i y) e x =
      cutoff x * OccupationGap.biasDifference h e x := by
  unfold OccupationGap.biasDifference
  ring

variable [MeasurableSpace State]

theorem cutoff_difference_integrable (switching : OccupationGap.Edge Label → Measure State)
    [∀ e, IsFiniteMeasure (switching e)] (h : Label → State → ℝ) (bound : ℝ)
    (hmeas : ∀ e, AEStronglyMeasurable (OccupationGap.biasDifference h e) (switching e))
    (hdiff : ∀ e, ∀ᵐ x ∂switching e, |OccupationGap.biasDifference h e x| ≤ bound)
    (cutoff : State → ℝ)
    (hcutoff : ∀ e, AEStronglyMeasurable cutoff (switching e))
    (hbound : ∀ e, ∀ᵐ x ∂switching e, |cutoff x| ≤ 1)
    (e : OccupationGap.Edge Label) :
    Integrable (OccupationGap.biasDifference (fun i y => cutoff y * h i y) e) (switching e) := by
  have hi := OccupationGap.difference_integrable_of_bounded switching h bound hmeas hdiff e
  change Integrable (fun x => OccupationGap.biasDifference (fun i y => cutoff y * h i y) e x)
    (switching e)
  simpa only [biasDifference_cutoff] using
    cutoff_mul_integrable (switching e) (OccupationGap.biasDifference h e) cutoff hi
      (hcutoff e) (hbound e)

theorem tendsto_integral_cutoff_difference
    (switching : OccupationGap.Edge Label → Measure State)
    [∀ e, IsFiniteMeasure (switching e)] (h : Label → State → ℝ) (bound : ℝ)
    (hmeas : ∀ e, AEStronglyMeasurable (OccupationGap.biasDifference h e) (switching e))
    (hdiff : ∀ e, ∀ᵐ x ∂switching e, |OccupationGap.biasDifference h e x| ≤ bound)
    (cutoff : ℕ → State → ℝ)
    (hcutoff : ∀ e N, AEStronglyMeasurable (cutoff N) (switching e))
    (hbound : ∀ e N, ∀ᵐ x ∂switching e, |cutoff N x| ≤ 1)
    (hlimit : ∀ e, ∀ᵐ x ∂switching e, Tendsto (fun N => cutoff N x) atTop (𝓝 1))
    (e : OccupationGap.Edge Label) :
    Tendsto (fun N => ∫ x, OccupationGap.biasDifference
      (fun i y => cutoff N y * h i y) e x ∂switching e) atTop
      (𝓝 (∫ x, OccupationGap.biasDifference h e x ∂switching e)) := by
  have hi := OccupationGap.difference_integrable_of_bounded switching h bound hmeas hdiff e
  simpa only [biasDifference_cutoff] using
    tendsto_integral_cutoff_mul (switching e) (OccupationGap.biasDifference h e) cutoff hi
      (hcutoff e) (hbound e) (hlimit e)

end Difference

section Sum

variable {Label State : Type*} [Fintype Label] [DecidableEq Label] [MeasurableSpace State]

/-- The switching expression obtained after summing the cutoff balance equations. -/
def truncatedSwitching (switching : OccupationGap.Edge Label → Measure State)
    (h : Label → State → ℝ) (cutoff : ℕ → State → ℝ) (N : ℕ) : ℝ :=
  ∑ e, ∫ x, OccupationGap.biasDifference (fun i y => cutoff N y * h i y) e x ∂switching e

theorem truncatedSwitching_eq (switching : OccupationGap.Edge Label → Measure State)
    (h : Label → State → ℝ) (cutoff : ℕ → State → ℝ) (N : ℕ) :
    truncatedSwitching switching h cutoff N =
      ∑ e, ∫ x, cutoff N x * OccupationGap.biasDifference h e x ∂switching e := by
  simp only [truncatedSwitching, biasDifference_cutoff]

theorem tendsto_truncatedSwitching
    (switching : OccupationGap.Edge Label → Measure State)
    [∀ e, IsFiniteMeasure (switching e)] (h : Label → State → ℝ) (bound : ℝ)
    (hmeas : ∀ e, AEStronglyMeasurable (OccupationGap.biasDifference h e) (switching e))
    (hdiff : ∀ e, ∀ᵐ x ∂switching e, |OccupationGap.biasDifference h e x| ≤ bound)
    (cutoff : ℕ → State → ℝ)
    (hcutoff : ∀ e N, AEStronglyMeasurable (cutoff N) (switching e))
    (hbound : ∀ e N, ∀ᵐ x ∂switching e, |cutoff N x| ≤ 1)
    (hlimit : ∀ e, ∀ᵐ x ∂switching e, Tendsto (fun N => cutoff N x) atTop (𝓝 1)) :
    Tendsto (truncatedSwitching switching h cutoff) atTop
      (𝓝 (∑ e, ∫ x, OccupationGap.biasDifference h e x ∂switching e)) := by
  exact tendsto_finsetSum Finset.univ (fun e _ =>
    tendsto_integral_cutoff_difference switching h bound hmeas hdiff cutoff hcutoff hbound hlimit e)

/-- Convergence of the running terms and disappearance of aggregate product
errors suffice to recover the untruncated summed balance. -/
theorem summed_balance_of_limits
    (occupation : Label → Measure State) (switching : OccupationGap.Edge Label → Measure State)
    [∀ e, IsFiniteMeasure (switching e)] (A h : Label → State → ℝ) (bound : ℝ)
    (hmeas : ∀ e, AEStronglyMeasurable (OccupationGap.biasDifference h e) (switching e))
    (hdiff : ∀ e, ∀ᵐ x ∂switching e, |OccupationGap.biasDifference h e x| ≤ bound)
    (cutoff : ℕ → State → ℝ)
    (hcutoff : ∀ e N, AEStronglyMeasurable (cutoff N) (switching e))
    (hbound : ∀ e N, ∀ᵐ x ∂switching e, |cutoff N x| ≤ 1)
    (hlimit : ∀ e, ∀ᵐ x ∂switching e, Tendsto (fun N => cutoff N x) atTop (𝓝 1))
    (running error : ℕ → ℝ)
    (hrunning : Tendsto running atTop (𝓝 (∑ i, ∫ x, A i x ∂occupation i)))
    (herror : Tendsto error atTop (𝓝 0))
    (hbalance : ∀ N, running N + truncatedSwitching switching h cutoff N + error N = 0) :
    (∑ i, ∫ x, A i x ∂occupation i) +
      (∑ e, ∫ x, OccupationGap.biasDifference h e x ∂switching e) = 0 := by
  have hs := tendsto_truncatedSwitching switching h bound hmeas hdiff cutoff hcutoff hbound hlimit
  have hall := (hrunning.add hs).add herror
  have hz : Tendsto (fun N => running N + truncatedSwitching switching h cutoff N + error N)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [hbalance] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  simpa only [add_zero] using tendsto_nhds_unique hall hz

/-- L1 convergence is sufficient for the running-integral premise of the
balance glue; no individual bias integrability enters this step either. -/
theorem summed_balance_of_L1
    (occupation : Label → Measure State) (switching : OccupationGap.Edge Label → Measure State)
    [∀ e, IsFiniteMeasure (switching e)] (A h : Label → State → ℝ) (bound : ℝ)
    (hmeas : ∀ e, AEStronglyMeasurable (OccupationGap.biasDifference h e) (switching e))
    (hdiff : ∀ e, ∀ᵐ x ∂switching e, |OccupationGap.biasDifference h e x| ≤ bound)
    (cutoff : ℕ → State → ℝ)
    (hcutoff : ∀ e N, AEStronglyMeasurable (cutoff N) (switching e))
    (hbound : ∀ e N, ∀ᵐ x ∂switching e, |cutoff N x| ≤ 1)
    (hlimit : ∀ e, ∀ᵐ x ∂switching e, Tendsto (fun N => cutoff N x) atTop (𝓝 1))
    (approx : ℕ → Label → State → ℝ) (error : ℕ → ℝ)
    (hA : ∀ i, Integrable (A i) (occupation i))
    (happrox : ∀ N i, Integrable (approx N i) (occupation i))
    (hL1 : ∀ i, Tendsto (fun N => ∫ x, |approx N i x - A i x| ∂occupation i) atTop (𝓝 0))
    (herror : Tendsto error atTop (𝓝 0))
    (hbalance : ∀ N, (∑ i, ∫ x, approx N i x ∂occupation i) +
      truncatedSwitching switching h cutoff N + error N = 0) :
    (∑ i, ∫ x, A i x ∂occupation i) +
      (∑ e, ∫ x, OccupationGap.biasDifference h e x ∂switching e) = 0 := by
  apply summed_balance_of_limits occupation switching A h bound hmeas hdiff cutoff hcutoff
    hbound hlimit (fun N => ∑ i, ∫ x, approx N i x ∂occupation i) error ?_ herror hbalance
  exact tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_integral_of_abs_sub (occupation i) (A i) (fun N => approx N i) (hA i)
      (fun N => happrox N i) (hL1 i))

/-- The existing gap identity now receives a proved summed balance, derived
from cutoff identities and explicitly supplied running-side convergence. -/
theorem gap_identity_of_L1
    (occupation : Label → Measure State) (switching : OccupationGap.Edge Label → Measure State)
    [∀ i, IsFiniteMeasure (occupation i)] [∀ e, IsFiniteMeasure (switching e)]
    (R A h : Label → State → ℝ) (g cost bound : ℝ)
    (hR : ∀ i, Integrable (R i) (occupation i))
    (hA : ∀ i, Integrable (A i) (occupation i))
    (hmass : ∑ i, (occupation i).real univ = 1)
    (hmeas : ∀ e, AEStronglyMeasurable (OccupationGap.biasDifference h e) (switching e))
    (hdiff : ∀ e, ∀ᵐ x ∂switching e, |OccupationGap.biasDifference h e x| ≤ bound)
    (cutoff : ℕ → State → ℝ)
    (hcutoff : ∀ e N, AEStronglyMeasurable (cutoff N) (switching e))
    (hbound : ∀ e N, ∀ᵐ x ∂switching e, |cutoff N x| ≤ 1)
    (hlimit : ∀ e, ∀ᵐ x ∂switching e, Tendsto (fun N => cutoff N x) atTop (𝓝 1))
    (approx : ℕ → Label → State → ℝ) (error : ℕ → ℝ)
    (happrox : ∀ N i, Integrable (approx N i) (occupation i))
    (hL1 : ∀ i, Tendsto (fun N => ∫ x, |approx N i x - A i x| ∂occupation i) atTop (𝓝 0))
    (herror : Tendsto error atTop (𝓝 0))
    (hbalance : ∀ N, (∑ i, ∫ x, approx N i x ∂occupation i) +
      truncatedSwitching switching h cutoff N + error N = 0) :
    g - OccupationGap.objective occupation switching R cost =
      OccupationGap.runningGap occupation R A g + OccupationGap.switchingGap switching h cost := by
  exact OccupationGap.gap_identity occupation switching R A h g cost hR hA
    (OccupationGap.difference_integrable_of_bounded switching h bound hmeas hdiff) hmass
    (summed_balance_of_L1 occupation switching A h bound hmeas hdiff cutoff hcutoff hbound hlimit
      approx error hA happrox hL1 herror hbalance)

end Sum

end Switching.SwitchingCutoff

end
