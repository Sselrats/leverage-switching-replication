import ItoPort.CIRUnclippedEquation
import ItoPort.CIRLongRun
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact means and terminal-bias estimates for the constructed positive path

All stochastic statements in this module retain the explicit, unresolved
`CIRUnclippedPath.StoppedLyapunovBound`. The state is the actual patched process,
not an arbitrary process supplied with its desired mean. Its first moments
come from the stopped clipped equations and Fatou; its exact mean comes from
the actual finite-horizon square-root Itô equation.

The terminal-bias result applies to a finite family of actual differentiable
functions with bounded slope on positive states and measurable terminal
labels. Its growth bound and selected-bias measurability are proved here.
This does not remove the stopped Lyapunov premise or prove a switching-control
verification inequality.
-/

noncomputable section
namespace ItoPort.CIRConstructedMean

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM MathFin.ItoIntegralProcessGeneral
open MathFin.ItoIntegralProcessContinuousModification
open scoped Topology NNReal ENNReal

/-- The exponential mean lies between the initial state and one. -/
theorem meanCurve_le_max (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    1 + (x - 1) * Real.exp (-t) ≤ max 1 x := by
  have he : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  rcases le_total 1 x with hx | hx
  · rw [max_eq_right hx]
    nlinarith [mul_le_mul_of_nonneg_left he1 (sub_nonneg.mpr hx)]
  · rw [max_eq_left hx]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) he]

/-- Finitely many bounded slopes give a common linear-growth constant.
Only differentiability on positive states is needed for this estimate. -/
theorem finite_family_linear_growth {Label : Type*} [Fintype Label]
    (u : Label → ℝ → ℝ)
    (hdiff : ∀ i y, 0 < y → DifferentiableAt ℝ (u i) y)
    (hslope : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i y, 0 < y → |u i y| ≤ K * (1 + y) := by
  classical
  choose C hC hc using hslope
  let D : Label → ℝ := fun i => |u i 1| + C i
  have hD (i : Label) : 0 ≤ D i := add_nonneg (abs_nonneg _) (hC i)
  refine ⟨∑ i, D i, Finset.sum_nonneg (fun i _ => hD i), ?_⟩
  intro i y hy
  have hdist := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := u i) (s := Ioi (0 : ℝ))
    (fun z hz => hdiff i z hz)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hc i z hz)
    (convex_Ioi 0) (show (1 : ℝ) ∈ Ioi 0 by norm_num) hy
  simp only [Real.norm_eq_abs] at hdist
  have habs : |y - 1| ≤ y + 1 := by
    simpa only [abs_of_pos hy, abs_one] using abs_sub y 1
  have hsum : D i ≤ ∑ j, D j :=
    Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)
  calc
    |u i y| ≤ |u i y - u i 1| + |u i 1| := by
      simpa only [sub_add_cancel] using abs_add_le (u i y - u i 1) (u i 1)
    _ ≤ C i * (y + 1) + |u i 1| :=
      add_le_add (hdist.trans (mul_le_mul_of_nonneg_left habs (hC i))) le_rfl
    _ ≤ D i * (1 + y) := by
      dsimp [D]
      nlinarith [mul_nonneg (abs_nonneg (u i 1)) hy.le]
    _ ≤ (∑ j, D j) * (1 + y) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)

/-- Finite measurable label selection preserves measurability of a continuous
bias evaluated at a measurable state; no independence is required. -/
theorem measurable_selected_bias {Ω Label : Type*}
    [MeasurableSpace Ω] [Fintype Label] [MeasurableSpace Label]
    [MeasurableSingletonClass Label] (u : Label → ℝ → ℝ)
    (hu : ∀ i, Continuous (u i)) {α : Ω → Label} {Y : Ω → ℝ}
    (hα : Measurable α) (hY : Measurable Y) :
    Measurable (fun ω => u (α ω) (Y ω)) :=
  (measurable_from_prod_countable_right (f := fun z : Label × ℝ => u z.1 z.2)
    (fun i => (hu i).measurable)).comp
    (hα.prodMk hY)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  (hbound : CIRUnclippedPath.StoppedLyapunovBound hB hBmeas hBcont F x hF hx)

local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x hF hx
local notation "Y" => CIRTimeBridge.extendProcess X

include hbound

/-- The constructed equation supplies the actual terminal raw Itô integral
required by `CIRMean`; centering is not a new hypothesis. -/
theorem terminal_decomposition (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, Y T ω = x + (∫ t in 0..(T : ℝ), (1 - Y t ω)) +
      itoIntegralCLM_T hB T hBmeas
        (CIRUnclippedEquation.diffusionClass hB hBmeas hBcont F x hF hx hbound T) ω := by
  have hm := itoContinuousMod_modification hB T hBmeas hBcont
    (CIRUnclippedEquation.diffusionClass hB hBmeas hBcont F x hF hx hbound T)
    (t := T) le_rfl
  rw [itoProcessCLM_terminal_eq hB T hBmeas] at hm
  filter_upwards [CIRUnclippedEquation.equation hB hBmeas hBcont F x hF hx hbound T, hm]
    with ω heq hmod
  rw [CIRTimeBridge.extendProcess_coe,
    CIRTimeBridge.drift_intervalIntegral_extendProcess_eq, ← hmod]
  exact heq T le_rfl

/-- The exact normalized mean is derived from the actual constructed equation,
proved slice/product L¹ estimates, Fubini, and centering of the genuine Itô operator. -/
theorem extendProcess_mean_eq {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, Y t ω ∂μ) = 1 + (x - 1) * Real.exp (-t) :=
  CIRMean.mean_eq_of_ito hB hBmeas
    (fun t _ => CIRUnclippedMoments.extendProcess_integrable_slice
      hB hBmeas hBcont F x hF hx hbound t)
    (CIRUnclippedMoments.extendProcess_integrable_prod hB hBmeas hBcont F x hF hx hbound)
    (CIRUnclippedEquation.diffusionClass hB hBmeas hBcont F x hF hx hbound)
    (terminal_decomposition hB hBmeas hBcont F x hF hx hbound) ht

theorem process_mean_eq (t : ℝ≥0) :
    (∫ ω, X t ω ∂μ) = 1 + (x - 1) * Real.exp (-(t : ℝ)) := by
  simpa only [CIRTimeBridge.extendProcess_coe] using
    extendProcess_mean_eq hB hBmeas hBcont F x hF hx hbound t.coe_nonneg

/-- A uniform bound, sharper than the finite-time Fatou bound `x+t`. -/
theorem extendProcess_mean_le {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, Y t ω ∂μ) ≤ max 1 x := by
  rw [extendProcess_mean_eq hB hBmeas hBcont F x hF hx hbound ht]
  exact meanCurve_le_max x ht

theorem process_mean_le (t : ℝ≥0) : (∫ ω, X t ω ∂μ) ≤ max 1 x := by
  rw [process_mean_eq hB hBmeas hBcont F x hF hx hbound t]
  exact meanCurve_le_max x t.coe_nonneg

/-- Positivity makes the uniform first moment an actual uniform L¹ bound. -/
theorem integral_abs_process_le (t : ℝ≥0) :
    (∫ ω, |X t ω| ∂μ) ≤ max 1 x := by
  have he : (fun ω => |X t ω|) = fun ω => X t ω := by
    funext ω
    exact abs_of_pos (CIRUnclippedPath.process_positive hB hBmeas hBcont F x hF hx t ω)
  rw [he]
  exact process_mean_le hB hBmeas hBcont F x hF hx hbound t

/-- The actual constructed state removes every measurable linear-growth
terminal bias per unit time. -/
theorem expected_boundary_tendsto_zero {Z : ℝ → Ω → ℝ} {K : ℝ}
    (hK : 0 ≤ K)
    (hZ : ∀ t, 0 ≤ t → AEStronglyMeasurable (Z t) μ)
    (hgrowth : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ, |Z t ω| ≤ K * (1 + Y t ω))
    (initial : ℝ) :
    Tendsto (fun t => (initial - ∫ ω, Z t ω ∂μ) / t) atTop (𝓝 0) :=
  Switching.ExpectedBiasBoundary.expected_boundary_tendsto_zero hK
    (fun t _ => CIRUnclippedMoments.extendProcess_integrable_slice
      hB hBmeas hBcont F x hF hx hbound t)
    hZ hgrowth
    (fun _ ht => extendProcess_mean_le hB hBmeas hBcont F x hF hx hbound ht) initial

/-- Each selected bias is genuinely integrable, derived from bounded slopes
and the constructed state's first moment. -/
theorem selected_bias_integrable {Label : Type*} [Fintype Label]
    [MeasurableSpace Label] [MeasurableSingletonClass Label]
    (u : Label → ℝ → ℝ) (hu : ∀ i, Differentiable ℝ (u i))
    (hslope : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ C)
    (α : Ω → Label) (hα : Measurable α) (t : ℝ) :
    Integrable (fun ω => u (α ω) (Y t ω)) μ := by
  obtain ⟨K, _, hK⟩ := finite_family_linear_growth u (fun i y _ => hu i y) hslope
  have hY : Measurable (Y t) :=
    (CIRUnclippedMoments.process_measurable hB hBmeas hBcont F x hF hx hbound).comp
      measurable_prodMk_left
  apply Switching.ExpectedBiasBoundary.integrable_of_linear_growth
    (CIRUnclippedMoments.extendProcess_integrable_slice
      hB hBmeas hBcont F x hF hx hbound t)
    (measurable_selected_bias u (fun i => (hu i).continuous) hα hY).aestronglyMeasurable
  exact ae_of_all _ (fun ω => hK (α ω) (Y t ω)
    (CIRUnclippedPath.process_positive hB hBmeas hBcont F x hF hx t.toNNReal ω))

/-- Finite bounded-slope biases need neither a separately assumed growth
estimate nor an assumed mean formula. Labels may depend arbitrarily on the state. -/
theorem finite_family_expected_boundary_tendsto_zero {Label : Type*} [Fintype Label]
    [MeasurableSpace Label] [MeasurableSingletonClass Label]
    (u : Label → ℝ → ℝ) (hu : ∀ i, Differentiable ℝ (u i))
    (hslope : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ C)
    (α : ℝ → Ω → Label) (hα : ∀ t, 0 ≤ t → Measurable (α t)) (initial : ℝ) :
    Tendsto (fun t => (initial - ∫ ω, u (α t ω) (Y t ω) ∂μ) / t)
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hg⟩ := finite_family_linear_growth u (fun i y _ => hu i y) hslope
  apply expected_boundary_tendsto_zero hB hBmeas hBcont F x hF hx hbound hK
  · intro t ht
    have hY : Measurable (Y t) :=
      (CIRUnclippedMoments.process_measurable hB hBmeas hBcont F x hF hx hbound).comp
        measurable_prodMk_left
    exact (measurable_selected_bias u (fun i => (hu i).continuous) (hα t ht) hY).aestronglyMeasurable
  · intro t _
    exact ae_of_all _ (fun ω => hg (α t ω) (Y t ω)
      (CIRUnclippedPath.process_positive hB hBmeas hBcont F x hF hx t.toNNReal ω))

/-- Specialization to the actual switching-label process built from switch
times and the indexed label sequence. No extra terminal-label measurability
or boundary estimate is supplied. -/
theorem switching_bias_boundary_tendsto_zero {Label : Type*} [Fintype Label]
    [MeasurableSpace Label] [MeasurableSingletonClass Label]
    (u : Label → ℝ → ℝ) (hu : ∀ i, Differentiable ℝ (u i))
    (hslope : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ C)
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (hι : ∀ n, Measurable (ι n))
    (initialLabel : Label) :
    Tendsto (fun t : ℝ =>
      (u initialLabel x -
        ∫ ω, u (SwitchingLabel.process τ ι t.toNNReal ω) (Y t ω) ∂μ) / t)
      atTop (𝓝 0) := by
  apply finite_family_expected_boundary_tendsto_zero hB hBmeas hBcont F x hF hx hbound
    u hu hslope (fun t => SwitchingLabel.process τ ι t.toNNReal) _ (u initialLabel x)
  intro t _
  exact (SwitchingLabel.measurable_uncurry_process τ ι hτ hι).comp measurable_prodMk_left

end ItoPort.CIRConstructedMean
