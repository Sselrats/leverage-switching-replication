import Switching.GammaLyapunov
import MathFin.Foundations.ItoIntegralProcessGeneral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Lyapunov exit estimates for positive-state localization

The explicit CIR Lyapunov function is `V(x) = x - log x`. Its coercive
sublevels give compact positive intervals. A uniformly bounded expectation
of `V` at stopped states yields vanishing exit probabilities and rules out
simultaneous exit from all these intervals by a fixed finite horizon.

Stopped states, their exit-boundary property, and the switched/stopped Itô
decomposition are explicit inputs. This does not construct a CIR solution or
prove the stopped Itô formula needed to discharge those inputs.
-/

noncomputable section

namespace ItoPort.CIRExitBounds

open MeasureTheory ProbabilityTheory Filter Set
open Switching.GammaLyapunov
open MathFin.ItoIntegralCLM MathFin.ItoIntegralProcessGeneral
open scoped NNReal ENNReal Topology

/-- Crossing either side of a coercive positive interval forces `V ≥ R`. -/
theorem lyapunov_ge_of_outside {x R : ℝ} (hx : 0 < x)
    (hout : x ≤ Real.exp (-R) ∨ 2 * (R - 1 + Real.log 2) ≤ x) :
    R ≤ lyapunov x := by
  rcases hout with hlow | hupp
  · have hl := Real.log_le_log hx hlow
    rw [Real.log_exp] at hl
    have hv := neg_log_le_lyapunov hx.le
    linarith
  · have hv := linear_le_lyapunov hx
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Markov's inequality for the actual Lyapunov value of a stopped state. -/
theorem exit_probability_le {Y : Ω → ℝ} {event : Set Ω} {R L : ℝ}
    (hR : 0 < R) (hY : ∀ᵐ ω ∂μ, 0 < Y ω)
    (hVi : Integrable (fun ω => lyapunov (Y ω)) μ)
    (hVm : (∫ ω, lyapunov (Y ω) ∂μ) ≤ L)
    (hexit : ∀ᵐ ω ∂μ, ω ∈ event →
      Y ω ≤ Real.exp (-R) ∨ 2 * (R - 1 + Real.log 2) ≤ Y ω) :
    μ.real event ≤ L / R := by
  have hVn : ∀ᵐ ω ∂μ, 0 ≤ lyapunov (Y ω) :=
    hY.mono fun ω hω => (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_lyapunov hω)
  have hs : event ≤ᵐ[μ] {ω | R ≤ lyapunov (Y ω)} := by
    filter_upwards [hY, hexit] with ω hω he hmem
    exact lyapunov_ge_of_outside hω (he hmem)
  have hm : μ.real event ≤ μ.real {ω | R ≤ lyapunov (Y ω)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
  apply (le_div_iff₀ hR).mpr
  calc
    μ.real event * R = R * μ.real event := mul_comm _ _
    _ ≤ R * μ.real {ω | R ≤ lyapunov (Y ω)} := mul_le_mul_of_nonneg_left hm hR.le
    _ ≤ ∫ ω, lyapunov (Y ω) ∂μ := mul_meas_ge_le_integral_of_nonneg hVn hVi R
    _ ≤ L := hVm

/-- Uniform stopped Lyapunov expectations make exit probabilities tend to
zero as the positive compact intervals exhaust the state space. -/
theorem exit_probabilities_tendsto_zero {Y : ℕ → Ω → ℝ} {event : ℕ → Set Ω} {L : ℝ}
    (hY : ∀ n, ∀ᵐ ω ∂μ, 0 < Y n ω)
    (hVi : ∀ n, Integrable (fun ω => lyapunov (Y n ω)) μ)
    (hVm : ∀ n, (∫ ω, lyapunov (Y n ω) ∂μ) ≤ L)
    (hexit : ∀ n, ∀ᵐ ω ∂μ, ω ∈ event n →
      Y n ω ≤ Real.exp (-((n : ℝ) + 1)) ∨
        2 * (((n : ℝ) + 1) - 1 + Real.log 2) ≤ Y n ω) :
    Tendsto (fun n => μ.real (event n)) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => L / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => exit_probability_le (by positivity) (hY n) (hVi n) (hVm n) (hexit n)) hlim

/-- An event contained in every member of a family with probabilities tending
to zero is null. In the exit-time application this is `{∀ n, τₙ ≤ T}`. -/
theorem all_exits_null {event : ℕ → Set Ω}
    (hlim : Tendsto (fun n => μ.real (event n)) atTop (𝓝 0)) :
    μ (⋂ n, event n) = 0 := by
  apply (measureReal_eq_zero_iff (by finiteness)).mp
  apply le_antisymm ?_ measureReal_nonneg
  exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
    measureReal_mono (μ := μ) (iInter_subset event n))

/-- Fixed-horizon exit estimates give a single probability-one event on which
the localization times are unbounded. No monotonicity is needed for this claim. -/
theorem exit_times_unbounded_ae {τ : ℕ → Ω → WithTop ℝ≥0}
    (hlim : ∀ m : ℕ,
      Tendsto (fun n => μ.real {ω | τ n ω ≤ ((m : ℝ≥0) : WithTop ℝ≥0)})
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) < τ n ω := by
  have hm : ∀ m : ℕ, ∀ᵐ ω ∂μ,
      ¬ ∀ n, τ n ω ≤ ((m : ℝ≥0) : WithTop ℝ≥0) := by
    intro m
    rw [ae_iff]
    simpa only [not_not, ofPred_forall, mem_ofPred_eq] using all_exits_null (hlim m)
  filter_upwards [ae_all_iff.mpr hm] with ω hω
  intro T
  obtain ⟨m, hmT⟩ := exists_nat_gt T
  by_contra h
  push Not at h
  exact hω m (fun n => (h n).trans (WithTop.coe_le_coe.mpr hmT.le))

/-- Actual centered Itô noise and the stopped drift bound produce the needed
Lyapunov expectation estimate. The stopped decomposition remains a proof obligation. -/
theorem expected_lyapunov_le_of_ito {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {Y drift : Ω → ℝ} {x : ℝ}
    (hVi : Integrable (fun ω => lyapunov (Y ω)) μ)
    (hdecomp : ∀ᵐ ω ∂μ, lyapunov (Y ω) = lyapunov x + drift ω +
      itoIntegralCLM_T hB T hBmeas φ ω)
    (hdrift : ∀ᵐ ω ∂μ, drift ω ≤ 2 * (T : ℝ)) :
    (∫ ω, lyapunov (Y ω) ∂μ) ≤ lyapunov x + 2 * (T : ℝ) := by
  have hnoise := (Lp.memLp (itoIntegralCLM_T hB T hBmeas φ)).integrable (by norm_num)
  have hpath : ∀ᵐ ω ∂μ, lyapunov (Y ω) ≤ lyapunov x + 2 * (T : ℝ) +
      itoIntegralCLM_T hB T hBmeas φ ω := by
    filter_upwards [hdecomp, hdrift] with ω hd hb
    rw [hd]
    linarith
  have h := integral_mono_ae hVi ((integrable_const _).add hnoise) hpath
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) hnoise, integral_itoIntegralCLM_T hB] at h
  simpa using h

end ItoPort.CIRExitBounds

end
