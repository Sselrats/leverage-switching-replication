import ItoPort.CIRLampertiFunctional
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.Sequences

/-!
# Actual CIR transition action on bounded continuous positive-state tests

The transition action is the expectation of the already constructed canonical
CIR path. Its Feller continuity is derived from the actual common-driver
square-root contraction and bounded convergence. No continuity of a chosen
solution map in its initial value is assumed. This module does not yet assert
the Markov identity for a random initial value or invariant initial law.
-/

noncomputable section
namespace ItoPort.CIRFeller
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal Topology BoundedContinuousFunction

abbrev State := {x : ℝ // 0 < x}

def state (F : ℝ) (hF : 1 < F) (t : ℝ≥0) (x : State) (w : ℝ≥0 → ℝ) : State :=
  ⟨CIRLampertiFunctional.pathMap F x hF x.property w t,
    (CIRLampertiFunctional.canonical F x hF x.property).positive t w⟩

theorem state_measurable (F : ℝ) (hF : 1 < F) (t : ℝ≥0) (x : State) :
    Measurable (state F hF t x) :=
  ((measurable_pi_apply t).comp
    (CIRLampertiFunctional.pathMap_measurable F x hF x.property)).subtype_mk

def expectation (F : ℝ) (hF : 1 < F) (t : ℝ≥0) (f : State →ᵇ ℝ) (x : State) : ℝ :=
  ∫ w, f (state F hF t x w) ∂gaussianLimit

theorem test_integrable (F : ℝ) (hF : 1 < F) (t : ℝ≥0) (f : State →ᵇ ℝ) (x : State) :
    Integrable (fun w => f (state F hF t x w)) gaussianLimit := by
  apply (integrable_const ‖f‖).mono'
    (f.continuous.measurable.comp (state_measurable F hF t x)).aestronglyMeasurable
  exact ae_of_all _ fun w => f.norm_coe_le_norm _

theorem expectation_norm_le (F : ℝ) (hF : 1 < F) (t : ℝ≥0) (f : State →ᵇ ℝ)
    (x : State) : ‖expectation F hF t f x‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ w, ‖f (state F hF t x w)‖ ∂gaussianLimit := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ≥0 → ℝ, ‖f‖ ∂gaussianLimit :=
      integral_mono (test_integrable F hF t f x).norm (integrable_const _)
        (fun w => f.norm_coe_le_norm _)
    _ = ‖f‖ := by simp

/-- Each convergent sequence of initial states admits one common probability
one event on which the actual canonical states converge. -/
theorem state_tendsto_ae (F : ℝ) (hF : 1 < F) (t : ℝ≥0)
    {u : ℕ → State} {x : State} (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᵐ w ∂gaussianLimit, Tendsto (fun n => state F hF t (u n) w)
      atTop (𝓝 (state F hF t x w)) := by
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_subtype_rng.mp hu)
  have hδ : Tendsto (fun n => |Real.sqrt (u n : ℝ) - Real.sqrt (x : ℝ)|)
      atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, Function.comp_def] using
      (hs.sub_const (Real.sqrt (x : ℝ))).abs
  have hc := ae_all_iff.mpr fun n => CIRLampertiFunctional.pathMap_sqrt_contraction
    F (u n) x hF (u n).property x.property
  filter_upwards [hc] with w hω
  have hz : Tendsto (fun n => Real.sqrt (state F hF t (u n) w : ℝ) -
      Real.sqrt (state F hF t x w : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hδ
    simpa only [Real.norm_eq_abs, state] using hω n t
  have hroot : Tendsto (fun n => Real.sqrt (state F hF t (u n) w : ℝ)) atTop
      (𝓝 (Real.sqrt (state F hF t x w : ℝ))) := by
    simpa only [sub_add_cancel, zero_add] using hz.add_const (Real.sqrt (state F hF t x w : ℝ))
  have hp := hroot.pow 2
  have he : (fun n => (Real.sqrt (state F hF t (u n) w : ℝ)) ^ 2) =
      fun n => (state F hF t (u n) w : ℝ) :=
    funext fun n => Real.sq_sqrt (state F hF t (u n) w).property.le
  rw [he, Real.sq_sqrt (state F hF t x w).property.le] at hp
  exact tendsto_subtype_rng.mpr hp

theorem expectation_continuous (F : ℝ) (hF : 1 < F) (t : ℝ≥0)
    (f : State →ᵇ ℝ) : Continuous (expectation F hF t f) := by
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    exact (test_integrable F hF t f (u n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun w => f.norm_coe_le_norm _
  · filter_upwards [state_tendsto_ae F hF t hu] with w hw
    exact f.continuous.continuousAt.tendsto.comp hw

/-- The actual Feller transition, constructed from canonical CIR expectations. -/
def transition (F : ℝ) (hF : 1 < F) (t : ℝ≥0) (f : State →ᵇ ℝ) : State →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (expectation F hF t f)
    (expectation_continuous F hF t f) ‖f‖ (expectation_norm_le F hF t f)

theorem transition_apply (F : ℝ) (hF : 1 < F) (t : ℝ≥0) (f : State →ᵇ ℝ) (x : State) :
    transition F hF t f x = expectation F hF t f x := rfl

theorem transition_norm_le (F : ℝ) (hF : 1 < F) (t : ℝ≥0) (f : State →ᵇ ℝ) :
    ‖transition F hF t f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (expectation_norm_le F hF t f)

theorem transition_zero (F : ℝ) (hF : 1 < F) (f : State →ᵇ ℝ) :
    transition F hF 0 f = f := by
  ext x
  have he (w : ℝ≥0 → ℝ) : state F hF 0 x w = x :=
    Subtype.ext ((CIRLampertiFunctional.canonical F x hF x.property).initial w)
  simp only [transition_apply, expectation, he, integral_const, probReal_univ, one_smul]

theorem transition_mono (F : ℝ) (hF : 1 < F) (t : ℝ≥0)
    {f g : State →ᵇ ℝ} (hfg : ∀ x, f x ≤ g x) :
    ∀ x, transition F hF t f x ≤ transition F hF t g x := by
  intro x
  exact integral_mono (test_integrable F hF t f x) (test_integrable F hF t g x)
    (fun w => hfg _)

theorem transition_sub (F : ℝ) (hF : 1 < F) (t : ℝ≥0) (f g : State →ᵇ ℝ) :
    transition F hF t (f - g) = transition F hF t f - transition F hF t g := by
  ext x
  exact integral_sub (test_integrable F hF t f x) (test_integrable F hF t g x)

theorem transition_contraction (F : ℝ) (hF : 1 < F) (t : ℝ≥0) (f g : State →ᵇ ℝ) :
    ‖transition F hF t f - transition F hF t g‖ ≤ ‖f - g‖ := by
  rw [← transition_sub F hF t f g]
  exact transition_norm_le F hF t (f - g)

section Supplied
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t => B t ω)

/-- The transition is the expectation for the actual solution on any supplied
continuous Brownian basis, not only the canonical realization. -/
theorem constructed_expectation (F : ℝ) (hF : 1 < F) (t : ℝ≥0)
    (f : State →ᵇ ℝ) (x : State) :
    (∫ ω, f ⟨(CIRConstructedProcess.construct hB hBm hBc F x hF x.property).process t ω,
      (CIRConstructedProcess.construct hB hBm hBc F x hF x.property).positive t ω⟩ ∂μ) =
      transition F hF t f x := by
  have hW := hB.hasLaw_gaussianLimit (Measurable.of_eval hBm).aemeasurable
  have he := CIRLampertiFunctional.constructed_pathMap hB hBm hBc F x hF x.property
  have hea : (fun ω => f
      ⟨(CIRConstructedProcess.construct hB hBm hBc F x hF x.property).process t ω,
        (CIRConstructedProcess.construct hB hBm hBc F x hF x.property).positive t ω⟩) =ᵐ[μ]
      fun ω => f (state F hF t x (fun s => B s ω)) := by
    filter_upwards [he] with ω hω
    exact congrArg f (Subtype.ext (hω t))
  rw [integral_congr_ae hea]
  exact hW.integral_comp
    (f.continuous.measurable.comp (state_measurable F hF t x)).aestronglyMeasurable

end Supplied

end ItoPort.CIRFeller
