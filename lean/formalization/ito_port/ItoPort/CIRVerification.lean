import ItoPort.CIRIntegrandL2
import ItoPort.CIRPredictable
import ItoPort.ExpectedPayoff
import ItoPort.NullOccupation

/-!
# Assemble CIR-shaped noise and transfer the generator inequality

The Itô-domain element below is constructed from the actual function
`H * sqrt (2 * X / F)`. Predictability and a first-moment bound supply its
domain conditions. The expected-payoff theorem therefore needs neither an
abstract noise-centering hypothesis nor an assumed L² integrand.

The state process, its adaptedness/path regularity, its first-moment bound,
and the switched Itô decomposition still have to be proved for CIR. A second
theorem transfers labelwise state-a.e. generator inequalities using absolute
continuity of the actual marginal laws; that absolute continuity is an input.
-/

noncomputable section

namespace ItoPort.CIRVerification

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM MathFin.ItoIntegralL2
open CIRPredictable
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {F K C : ℝ} {H X : ℝ≥0 → Ω → ℝ}

/-- Product L² estimates pass to the actual predictable domain of the Itô CLM. -/
theorem integrand_memLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hF : 0 < F) (hK : 0 ≤ K)
    (hXp : IsStronglyPredictable (natFiltration hBmeas) X)
    (hHp : IsStronglyPredictable (natFiltration hBmeas) H)
    (hXi : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (hXn : ∀ᵐ z ∂(timeMeasure_T T).prod μ, 0 ≤ X z.1 z.2)
    (hHb : ∀ᵐ z ∂(timeMeasure_T T).prod μ, |H z.1 z.2| ≤ K) :
    MemLp (Function.uncurry (diffusionIntegrand F H X)) 2
      (trimMeasure_T (μ := μ) T hBmeas) := by
  apply memLp_trimMeasure_T_of_predictable T hBmeas
    (diffusionIntegrand_stronglyPredictable_of_predictable F hHp hXp)
  exact CIRIntegrandL2.memLp_integrand hF hK hXi
    (stronglyMeasurable_uncurry hHp).aestronglyMeasurable hXn hHb

/-- The actual equivalence class to which the imported Itô operator applies. -/
def integrandLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hF : 0 < F) (hK : 0 ≤ K)
    (hXp : IsStronglyPredictable (natFiltration hBmeas) X)
    (hHp : IsStronglyPredictable (natFiltration hBmeas) H)
    (hXi : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (hXn : ∀ᵐ z ∂(timeMeasure_T T).prod μ, 0 ≤ X z.1 z.2)
    (hHb : ∀ᵐ z ∂(timeMeasure_T T).prod μ, |H z.1 z.2| ≤ K) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  (integrand_memLp T hBmeas hF hK hXp hHp hXi hXn hHb).toLp
    (Function.uncurry (diffusionIntegrand F H X))

theorem integrandLp_coe_ae (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hF : 0 < F) (hK : 0 ≤ K)
    (hXp : IsStronglyPredictable (natFiltration hBmeas) X)
    (hHp : IsStronglyPredictable (natFiltration hBmeas) H)
    (hXi : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (hXn : ∀ᵐ z ∂(timeMeasure_T T).prod μ, 0 ≤ X z.1 z.2)
    (hHb : ∀ᵐ z ∂(timeMeasure_T T).prod μ, |H z.1 z.2| ≤ K) :
    (integrandLp T hBmeas hF hK hXp hHp hXi hXn hHb : ℝ≥0 × Ω → ℝ)
      =ᵐ[trimMeasure_T (μ := μ) T hBmeas] Function.uncurry (diffusionIntegrand F H X) :=
  MemLp.coeFn_toLp _

variable [IsProbabilityMeasure μ]

/-- Adaptedness, path regularity, and real first moments construct the domain
element used by the payoff theorem below. Slice integrability is explicit. -/
def integrandLpOfMoments (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hF : 0 < F) (hK : 0 ≤ K)
    (hXa : StronglyAdapted (natFiltration hBmeas) X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hHa : StronglyAdapted (natFiltration hBmeas) H)
    (hHl : ∀ ω, IsLeftContinuous (fun t => H t ω))
    (hXn : ∀ t ∈ Ioc 0 T, ∀ᵐ ω ∂μ, 0 ≤ X t ω)
    (hXi : ∀ t ∈ Ioc 0 T, Integrable (X t) μ)
    (hXm : ∀ t ∈ Ioc 0 T, ∫ ω, X t ω ∂μ ≤ C)
    (hHb : ∀ᵐ z ∂(timeMeasure_T T).prod μ, |H z.1 z.2| ≤ K) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) := by
  have hXp := state_stronglyPredictable hXa hXc
  have hHp := hHa.isStronglyPredictable_of_leftContinuous hHl
  have hXj := (stronglyMeasurable_uncurry hXp).measurable
  exact integrandLp T hBmeas hF hK hXp hHp
    (CIRIntegrandL2.integrable_source_of_integral_bound_ae hXj hXn hXi hXm)
    (CIRIntegrandL2.ae_source_nonneg_of_ae hXj hXn) hHb

/-- Expected payoff with a constructed CIR-shaped integrand. Its domain
membership, noise integrability and zero mean are all derived. -/
theorem expected_payoff_le_of_moments
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hF : 0 < F) (hK : 0 ≤ K)
    (hXa : StronglyAdapted (natFiltration hBmeas) X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hHa : StronglyAdapted (natFiltration hBmeas) H)
    (hHl : ∀ ω, IsLeftContinuous (fun t => H t ω))
    (hXn : ∀ t ∈ Ioc 0 T, ∀ᵐ ω ∂μ, 0 ≤ X t ω)
    (hXi : ∀ t ∈ Ioc 0 T, Integrable (X t) μ)
    (hXm : ∀ t ∈ Ioc 0 T, ∫ ω, X t ω ∂μ ≤ C)
    (hHb : ∀ᵐ z ∂(timeMeasure_T T).prod μ, |H z.1 z.2| ≤ K)
    {N : Ω → ℕ} {jump : (ω : Ω) → Fin (N ω) → ℝ}
    {terminal drift running : Ω → ℝ} {initial cost g : ℝ}
    (hterminal : Integrable terminal μ) (hrunning : Integrable running μ)
    (hN : Integrable (fun ω => (N ω : ℝ)) μ)
    (hdecomp : ∀ᵐ ω ∂μ, terminal ω = initial + drift ω + ∑ j, jump ω j +
      itoIntegralCLM_T hB T hBmeas
        (integrandLpOfMoments T hBmeas hF hK hXa hXc hHa hHl hXn hXi hXm hHb) ω)
    (hdrift : ∀ᵐ ω ∂μ, drift ω + running ω ≤ g * (T : ℝ))
    (hjump : ∀ᵐ ω ∂μ, ∀ j, jump ω j ≤ cost) :
    (∫ ω, running ω - cost * N ω ∂μ) ≤
      g * (T : ℝ) + initial - ∫ ω, terminal ω ∂μ := by
  exact ItoPort.expected_payoff_le_of_ito hB T hBmeas _
    hterminal hrunning hN hdecomp hdrift hjump

/-- State-a.e. inequalities suffice for the integrated drift bound if the
actual state laws are absolutely continuous at almost every positive time. -/
theorem ae_integrated_generator_reward_le (T : ℝ≥0) {ν : Measure ℝ}
    {Label : Type*} [Countable Label] (A : ℝ≥0 → Ω → Label)
    (hXj : Measurable (Function.uncurry X))
    (hdom : ∀ᵐ t ∂timeMeasure_T T, μ.map (X t) ≪ ν)
    {generator reward : Label → ℝ → ℝ} {g : ℝ}
    (hbound : ∀ i, ∀ᵐ x ∂ν, generator i x + reward i x ≤ g)
    (hg : ∀ᵐ ω ∂μ, Integrable (fun t => generator (A t ω) (X t ω)) (timeMeasure_T T))
    (hr : ∀ᵐ ω ∂μ, Integrable (fun t => reward (A t ω) (X t ω)) (timeMeasure_T T)) :
    ∀ᵐ ω ∂μ, (∫ t, generator (A t ω) (X t ω) ∂timeMeasure_T T) +
      (∫ t, reward (A t ω) (X t ω) ∂timeMeasure_T T) ≤ g * (T : ℝ) := by
  have h := NullOccupation.ae_integral_generator_reward_le hXj hdom hbound A hg hr
  simpa [Measure.real_def, timeMeasure_T, timeMeasure_Ioc, mul_comm] using h

end ItoPort.CIRVerification

end
