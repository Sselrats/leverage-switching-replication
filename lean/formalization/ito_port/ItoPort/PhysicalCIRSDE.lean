import ItoPort.ItoClockScaling
import ItoPort.PhysicalCIRControl

/-!
# The physical CIR equation with its actual rescaled Brownian driver

For V(t)=θ X(κt), the driver is W(t)=B(κt)/√κ and the diffusion is
sqrt(2κθ/F) sqrt(V). Its finite-horizon class is the actual transported raw
Itô class. The equation follows from the proved stochastic clock identity;
no stochastic integral scaling or physical SDE is assumed.
-/
noncomputable section
namespace ItoPort.PhysicalCIRSDE
open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBm : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBm F x)
  (θ : ℝ) (κ : ℝ≥0) (hk : 0 < κ)

theorem state_continuous (ω : Ω) :
    Continuous (fun t => PhysicalCIRControl.state S θ κ t ω) :=
  continuous_const.mul ((S.continuous ω).comp (continuous_const.mul continuous_id))

theorem state_initial (ω : Ω) : PhysicalCIRControl.state S θ κ 0 ω = θ * x := by
  simp only [PhysicalCIRControl.state, mul_zero, S.initial]

theorem state_positive (hθ : 0 < θ) (t : ℝ≥0) (ω : Ω) :
    0 < PhysicalCIRControl.state S θ κ t ω := mul_pos hθ (S.positive (κ * t) ω)

theorem state_adapted {𝓕 : Filtration ℝ≥0 mΩ} (hS : StronglyAdapted 𝓕 S.process) :
    StronglyAdapted (PhysicalCIRControl.filtration κ hk 𝓕)
      (PhysicalCIRControl.state S θ κ) :=
  fun t => stronglyMeasurable_const.mul (hS (κ * t))

def diffusionClass (T : ℝ≥0) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T (BrownianClock.measurable hBm κ)) :=
  θ • ClockLp.clockClass hBm κ hk T (S.diffusionClass (κ * T))

private theorem coefficient_identity (hθ : 0 < θ) (hF : 0 < F)
    (t : ℝ≥0) (ω : Ω) :
    θ * (Real.sqrt κ * Real.sqrt (2 * S.process (κ * t) ω / F)) =
      Real.sqrt (2 * (κ : ℝ) * θ / F) *
        Real.sqrt (PhysicalCIRControl.state S θ κ t ω) := by
  have hX := (S.positive (κ * t) ω).le
  have hkR : 0 ≤ (κ : ℝ) := κ.coe_nonneg
  have hV : 0 ≤ PhysicalCIRControl.state S θ κ t ω := mul_nonneg hθ.le hX
  have hD : 0 ≤ 2 * S.process (κ * t) ω / F := by positivity
  have hC : 0 ≤ 2 * (κ : ℝ) * θ / F := by positivity
  have he : (θ * (Real.sqrt κ * Real.sqrt (2 * S.process (κ * t) ω / F))) ^ 2 =
      (Real.sqrt (2 * (κ : ℝ) * θ / F) *
        Real.sqrt (PhysicalCIRControl.state S θ κ t ω)) ^ 2 := by
    simp only [mul_pow]
    rw [Real.sq_sqrt hkR, Real.sq_sqrt hD, Real.sq_sqrt hC, Real.sq_sqrt hV]
    simp only [PhysicalCIRControl.state]
    ring
  have hl : 0 ≤ θ * (Real.sqrt κ * Real.sqrt (2 * S.process (κ * t) ω / F)) := by positivity
  have hr : 0 ≤ Real.sqrt (2 * (κ : ℝ) * θ / F) *
      Real.sqrt (PhysicalCIRControl.state S θ κ t ω) := by positivity
  nlinarith

theorem diffusionClass_coe (hθ : 0 < θ) (hF : 0 < F) (T : ℝ≥0) :
    ⇑(diffusionClass S θ κ hk T) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => Real.sqrt (2 * (κ : ℝ) * θ / F) *
        Real.sqrt (PhysicalCIRControl.state S θ κ z.1 z.2) := by
  have hs := ae_of_ae_trim (natFiltration (BrownianClock.measurable hBm κ)).predictable_le_prod
    (Lp.coeFn_smul θ (ClockLp.clockClass hBm κ hk T (S.diffusionClass (κ * T))))
  filter_upwards [hs, ClockLp.clockClass_coeFn_product hBm κ hk T (S.diffusionClass (κ * T)),
    ClockMeasure.ae_eq_comp κ hk T (S.diffusionClass_coe (κ * T))] with z hs hc hφ
  change (diffusionClass S θ κ hk T) z = θ *
    (ClockLp.clockClass hBm κ hk T (S.diffusionClass (κ * T))) z at hs
  change (S.diffusionClass (κ * T)) (κ * z.1, z.2) = Real.sqrt (2 * S.process (κ * z.1) z.2 / F) at hφ
  rw [hs, hc, hφ]
  exact coefficient_identity S θ κ hθ hF z.1 z.2

include hk in
theorem drift (t : ℝ≥0) (ω : Ω) :
    (∫ s, (κ : ℝ) * (θ - PhysicalCIRControl.state S θ κ s ω) ∂timeMeasure_T t) =
      θ * ∫ s, (1 - S.process s ω) ∂timeMeasure_T (κ * t) := by
  have he : (fun s => (κ : ℝ) * (θ - PhysicalCIRControl.state S θ κ s ω)) =
      fun s => ((κ : ℝ) * θ) * (1 - S.process (κ * s) ω) := by
    funext s
    simp only [PhysicalCIRControl.state]
    ring
  rw [he, integral_const_mul, CIRClockScaling.integral_mul_clock κ hk t (fun s => 1 - S.process s ω)]
  have hkR : (κ : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- Actual physical CIR equation, simultaneously at every time of each finite horizon. -/
theorem equation (hB : IsPreBrownianReal B μ)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      PhysicalCIRControl.state S θ κ t ω = θ * x +
        (∫ s, (κ : ℝ) * (θ - PhysicalCIRControl.state S θ κ s ω) ∂timeMeasure_T t) +
        itoContinuousMod T (BrownianClock.measurable hBm κ) (diffusionClass S θ κ hk T) t ω := by
  filter_upwards [S.equation (κ * T),
    ItoClockScaling.continuousMod_smul hB hBm κ hk T hBc θ (S.diffusionClass (κ * T))]
    with ω he hn t ht
  rw [drift S θ κ hk t ω]
  change θ * S.process (κ * t) ω = _
  simp only [diffusionClass]
  rw [he (κ * t) (mul_le_mul_right ht κ), hn t ht]
  ring

/-- The producer specialized to the actual canonical CIR construction. -/
theorem constructed_equation (hB : IsPreBrownianReal B μ)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hF : 1 < F) (hx : 0 < x) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      PhysicalCIRControl.state (CIRConstructedProcess.construct hB hBm hBc F x hF hx) θ κ t ω = θ * x +
        (∫ s, (κ : ℝ) * (θ - PhysicalCIRControl.state
          (CIRConstructedProcess.construct hB hBm hBc F x hF hx) θ κ s ω) ∂timeMeasure_T t) +
        itoContinuousMod T (BrownianClock.measurable hBm κ)
          (diffusionClass (CIRConstructedProcess.construct hB hBm hBc F x hF hx) θ κ hk T) t ω :=
  equation _ θ κ hk hB hBc T

/-- On a supplied Brownian filtration, the transformed driver and positive
canonical state realize the physical equation in the transformed filtration. -/
theorem constructed_filtered {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (hF : 1 < F) (hx : 0 < x) (hθ : 0 < θ) :
    IsFilteredPreBrownian (BrownianClock.driver B κ)
      (PhysicalCIRControl.filtration κ hk 𝓕) μ ∧
    StronglyAdapted (PhysicalCIRControl.filtration κ hk 𝓕)
      (PhysicalCIRControl.state
        (CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx) θ κ) ∧
    (∀ t ω, 0 < PhysicalCIRControl.state
      (CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx) θ κ t ω) ∧
    (∀ T, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      PhysicalCIRControl.state
        (CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx) θ κ t ω = θ * x +
        (∫ s, (κ : ℝ) * (θ - PhysicalCIRControl.state
          (CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx) θ κ s ω)
          ∂timeMeasure_T t) +
        itoContinuousMod T (BrownianClock.measurable hBm κ)
          (diffusionClass (CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx)
            θ κ hk T) t ω) := by
  refine ⟨BrownianClock.isFilteredPreBrownian hB hk, ?_, ?_, ?_⟩
  · exact state_adapted _ θ κ hk
      (CIRConstructedProcess.adapted_to_filtered hB hBm hBc hnull F x hF hx)
  · exact state_positive _ θ κ hθ
  · exact fun T => constructed_equation θ κ hk hB.toIsPreBrownianReal hBc hF hx T

end ItoPort.PhysicalCIRSDE
