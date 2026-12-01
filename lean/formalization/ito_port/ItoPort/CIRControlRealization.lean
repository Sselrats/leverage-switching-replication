import ItoPort.CIRPositiveUniqueness
import ItoPort.CIRControlCongruence

/-!
# Control conclusions for a supplied positive CIR solution

A supplied `CIRPositiveUniqueness.Solution` contains continuous positive
paths adapted to the Brownian augmentation, their initial value, and actual
finite-horizon raw L² diffusion classes satisfying the CIR equation.
It contains no moment or uniqueness assumption.

Pathwise uniqueness identifies those paths with the constructed canonical
solution. We transfer slice and product integrability, the exact first
moment, and its uniform bound, while retaining the supplied process and
diffusion classes definitionally. This realizes the richer control
interface without replacing the supplied equation or assuming its moments.

Every actual policy in the same supplied filtration then has the canonical
extended expected payoff and long-run gain, and the full control values
agree. Infinite expected switching counts remain in the policy class.
This concerns the existing finite-horizon raw L², Brownian-augmentation
solution interface; no general local-L²-only solution class is asserted.
-/

noncomputable section
namespace ItoPort.CIRControlRealization

open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRPositiveUniqueness.Solution (μ := μ) hBmeas F x)
  (hB : IsPreBrownianReal B μ)
  (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 1 < F) (hx : 0 < x)

local notation "canonical" =>
  CIRConstructedProcess.construct hB hBmeas hBcont F x hF hx

/-- The supplied process agrees with the canonical one on one event for all
times. This is derived from the actual equations, not an added premise. -/
theorem process_eq_canonical :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, S.process t ω = (canonical).process t ω :=
  CIRPositiveUniqueness.eq_construct S hB hBcont hF hx

/-- Common-event path equality also gives the product equality needed for
finite-horizon time integrals. -/
theorem process_ae_eq_prod (T : ℝ≥0) :
    Function.uncurry S.process =ᵐ[(timeMeasure_T T).prod μ]
      Function.uncurry (canonical).process := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (process_eq_canonical S hB hBcont hF hx)] with z hz
  exact hz z.1

include hB hBcont hF hx in
/-- Slice L¹ follows from uniqueness and the proved canonical first moment. -/
theorem process_integrable (t : ℝ≥0) : Integrable (S.process t) μ :=
  ((canonical).integrable t).congr
    ((process_eq_canonical S hB hBcont hF hx).mono fun _ h => (h t).symm)

include hB hBcont hF hx in
/-- Time-product L¹ is likewise a consequence rather than a solution input. -/
theorem process_integrable_prod (T : ℝ≥0) :
    Integrable (Function.uncurry S.process) ((timeMeasure_T T).prod μ) :=
  ((canonical).integrable_prod T).congr
    (process_ae_eq_prod S hB hBcont hF hx T).symm

include hB hBcont hF hx in
/-- The exact mean of the original supplied process. -/
theorem process_mean (t : ℝ≥0) :
    (∫ ω, S.process t ω ∂μ) = 1 + (x - 1) * Real.exp (-(t : ℝ)) := by
  calc
    (∫ ω, S.process t ω ∂μ) = ∫ ω, (canonical).process t ω ∂μ :=
      integral_congr_ae
        ((process_eq_canonical S hB hBcont hF hx).mono fun _ h => h t)
    _ = _ := (canonical).mean t

include hB hBcont hF hx in
/-- A uniform first absolute moment bound for the supplied paths. -/
theorem process_uniform_abs_mean (t : ℝ≥0) :
    (∫ ω, |S.process t ω| ∂μ) ≤ max 1 x := by
  calc
    (∫ ω, |S.process t ω| ∂μ) = ∫ ω, |(canonical).process t ω| ∂μ :=
      integral_congr_ae
        ((process_eq_canonical S hB hBcont hF hx).mono fun _ h => congrArg abs (h t))
    _ ≤ _ := (canonical).uniform_abs_mean t

/-- Enrich the supplied actual solution with derived moment facts. Its paths,
raw diffusion classes, and actual Itô equation are preserved. -/
def realize : CIRConstructedProcess.Solution (μ := μ) hBmeas F x where
  process := S.process
  continuous := S.continuous
  adapted := S.adapted
  initial := S.initial
  positive := S.positive
  measurable := S.stronglyMeasurable.measurable
  integrable := process_integrable S hB hBcont hF hx
  integrable_prod := process_integrable_prod S hB hBcont hF hx
  diffusionClass := S.diffusionClass
  diffusionClass_coe := S.diffusionClass_coe
  equation := S.equation
  mean := process_mean S hB hBcont hF hx
  uniform_abs_mean := process_uniform_abs_mean S hB hBcont hF hx

@[simp] theorem realize_process :
    (realize S hB hBcont hF hx).process = S.process := rfl

@[simp] theorem realize_diffusionClass (T : ℝ≥0) :
    (realize S hB hBcont hF hx).diffusionClass T = S.diffusionClass T := rfl

/-- Forgetting the derived moment fields recovers exactly the supplied
minimal solution, including its original raw diffusion classes. -/
@[simp] theorem ofConstructed_realize :
    CIRPositiveUniqueness.ofConstructed (realize S hB hBcont hF hx) = S := rfl

section Controls

variable {Label : Type*} [Fintype Label] [MeasurableSpace Label]
  [MeasurableSingletonClass Label]
  (level fee : Label → ℝ) (eta cost : ℝ) (hc : 0 ≤ cost)
  {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : Label}

omit [Fintype Label] [MeasurableSingletonClass Label] in
/-- The actual running-reward paths agree for every horizon on one event. -/
theorem runningReward_eq_canonical
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      SwitchingRewardIntegrability.runningReward level fee eta p.process S.process T ω =
        SwitchingRewardIntegrability.runningReward level fee eta p.process
          (canonical).process T ω :=
  CIRControlCongruence.runningReward_eq_all_horizons level fee eta p.process
    (process_eq_canonical S hB hBcont hF hx)

omit [Fintype Label] [MeasurableSingletonClass Label] in
/-- Net payoff equality retains the actual indexed count, including
coincident and time-zero interventions. -/
theorem netPayoff_eq_canonical
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      ExtendedPayoff.payoff cost
        (SwitchingRewardIntegrability.runningReward level fee eta p.process S.process T)
        (SwitchingCount.count p.times T) ω =
      ExtendedPayoff.payoff cost
        (SwitchingRewardIntegrability.runningReward level fee eta p.process
          (canonical).process T)
        (SwitchingCount.count p.times T) ω :=
  CIRControlCongruence.netPayoff_eq_all_horizons level fee eta cost p.process
    (process_eq_canonical S hB hBcont hF hx) p.times

/-- The one-sided extended expected payoff agrees even if the expected
number of interventions is infinite. -/
theorem finiteGain_eq_canonical
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0) :
    CIRSwitchingControl.finiteGain (realize S hB hBcont hF hx) level fee eta cost hc p T =
      CIRSwitchingControl.finiteGain (canonical) level fee eta cost hc p T :=
  CIRControlCongruence.finiteGain_eq (realize S hB hBcont hF hx) (canonical)
    level fee eta cost hc (process_eq_canonical S hB hBcont hF hx) p T

/-- Equality of the actual liminf of expected net payoff per unit time. -/
theorem gain_eq_canonical (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    CIRSwitchingControl.gain (realize S hB hBcont hF hx) level fee eta cost hc p =
      CIRSwitchingControl.gain (canonical) level fee eta cost hc p :=
  CIRControlCongruence.gain_eq (realize S hB hBcont hF hx) (canonical)
    level fee eta cost hc (process_eq_canonical S hB hBcont hF hx) p

/-- The complete policy supremum equals its canonical-model value, with no
extra moment or uniqueness premise on the supplied solution. -/
theorem value_eq_canonical (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Label) :
    CIRSwitchingControl.value (realize S hB hBcont hF hx) level fee eta cost hc
        𝓕 initialLabel =
      CIRSwitchingControl.value (canonical) level fee eta cost hc 𝓕 initialLabel :=
  CIRControlCongruence.value_eq (realize S hB hBcont hF hx) (canonical)
    level fee eta cost hc (process_eq_canonical S hB hBcont hF hx) 𝓕 initialLabel

/-- Any canonical control upper bound transfers to the supplied process. -/
theorem value_le_canonical_iff (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Label)
    (g : EReal) :
    CIRSwitchingControl.value (realize S hB hBcont hF hx) level fee eta cost hc
        𝓕 initialLabel ≤ g ↔
      CIRSwitchingControl.value (canonical) level fee eta cost hc 𝓕 initialLabel ≤ g :=
  CIRControlCongruence.value_le_iff (realize S hB hBcont hF hx) (canonical)
    level fee eta cost hc (process_eq_canonical S hB hBcont hF hx) 𝓕 initialLabel g

/-- The same indexed policy is optimal for the supplied process exactly
when it is optimal for the canonical process. -/
theorem optimal_iff_canonical (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    CIRSwitchingControl.gain (realize S hB hBcont hF hx) level fee eta cost hc p =
        CIRSwitchingControl.value (realize S hB hBcont hF hx) level fee eta cost hc
          𝓕 initialLabel ↔
      CIRSwitchingControl.gain (canonical) level fee eta cost hc p =
        CIRSwitchingControl.value (canonical) level fee eta cost hc 𝓕 initialLabel :=
  CIRControlCongruence.optimal_iff (realize S hB hBcont hF hx) (canonical)
    level fee eta cost hc (process_eq_canonical S hB hBcont hF hx) p

end Controls
end ItoPort.CIRControlRealization
