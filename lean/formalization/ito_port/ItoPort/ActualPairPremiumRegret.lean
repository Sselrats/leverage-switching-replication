import ItoPort.ControlPremiumRate
import ItoPort.ActualCIRControl
import Switching.PairPremiumRegret

/-!
# Quadratic premium regret of actual fixed pair policies

A single constant works on each closed interval of active premiums. At each
nominal premium and prescribed initial label an actual optimal stopping policy
is constructed. Its gain at every deployment premium is the same affine line
as the analytic nominal occupation vector. The already proved compact curvature
bound therefore gives quadratic regret for the actual stochastic objective.

The bounds use extended-real value minus extended-real gain directly; their
finiteness is established by the actual pair value and fixed-policy gain
identities. No assumed curvature, moment limit, regeneration, or regret bound
is introduced. Final entry points require only a.e. continuity of the supplied
Brownian driver and use its same-filtration repaired canonical CIR state.
-/

noncomputable section
namespace ItoPort.ActualPairPremiumRegret

open Switching MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- The genuine nominal occupation vector has precisely the affine line
already obtained for the actual frozen stopping policy. -/
theorem nominal_gain_eq_affine {F cost i j nominal : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j nominal) (premium : ℝ) :
    BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) cost
      (PairPremiumRegret.nominalPolicy hF hc hi hij ha) premium =
      PairPremiumRegularity.value F cost i j nominal + (premium - nominal) *
        PairPremiumDerivative.bandSlope F i j
          (PairPremiumRegularity.lower F cost i j nominal)
          (PairPremiumRegularity.upper F cost i j nominal) := by
  rw [BalancedPremium.gain_affine hF _ _ _ _ nominal premium,
    PairPremiumRegret.nominalPolicy_gain_eq_value hF hc hi hij ha,
    PairPremiumRegret.nominalPolicy_meanLeverage hF hc hi hij ha,
    (PairPremiumRegularity.value_hasDerivAt hF hc hi hij ha).deriv]
  ring

section ContinuousDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

include hnull

/-- Uniformity includes both premium directions, interval endpoints, and every
prescribed initial label. Policy existence and actual finite expected counts
are conclusions, and no desired stochastic value or regret is assumed. -/
theorem exists_uniform_quadratic_regret_bound {cost i j a b : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : ∀ premium ∈ Icc a b, PairPremiumRegularity.Active F cost i j premium) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ nominal ∈ Icc a b, ∀ initial : Fin 2,
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
        (∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
          nominal cost hc.le p = CIRSwitchingControl.value S (PairBandValue.levels i j)
            (fun _ => 0) nominal cost hc.le 𝓕 initial ∧
        ∀ premium ∈ Icc a b,
          (0 : EReal) ≤
            CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
              premium cost hc.le 𝓕 initial -
            CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
              premium cost hc.le p ∧
          CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
              premium cost hc.le 𝓕 initial -
            CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
              premium cost hc.le p ≤ ((C * (premium - nominal) ^ 2 / 2 : ℝ) : EReal) := by
  obtain ⟨C, hC, hbound⟩ :=
    PairPremiumRegret.exists_uniform_quadratic_regret_bound hF hc hi hij ha
  refine ⟨C, hC, ?_⟩
  intro nominal hnominal initial
  obtain ⟨p, hN, _, hoptimal, hline⟩ := ControlPremiumRate.exists_active_policy_affine
    hBF hBmeas hBcont hnull F x hF hx hc hi hij (ha nominal hnominal) initial
  refine ⟨p, hN, hoptimal, ?_⟩
  intro premium hpremium
  have hV := PairControl.value_eq_measure hBF hBmeas hBcont hnull F x hF hx
    (ha premium hpremium).1 hi hij hc initial
  have hG := (hline premium).1
  rw [← nominal_gain_eq_affine hF hc hi hij (ha nominal hnominal) premium] at hG
  rw [hV, hG, ← EReal.coe_sub]
  have hr := hbound nominal hnominal premium hpremium
  exact ⟨by exact_mod_cast hr.1, EReal.coe_le_coe_iff.mpr hr.2⟩

/-- A fixed nominal-premium form of the uniform theorem. -/
theorem exists_quadratic_regret_bound {cost i j a b nominal : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : ∀ premium ∈ Icc a b, PairPremiumRegularity.Active F cost i j premium)
    (hnominal : nominal ∈ Icc a b) (initial : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
        nominal cost hc.le p = CIRSwitchingControl.value S (PairBandValue.levels i j)
          (fun _ => 0) nominal cost hc.le 𝓕 initial ∧
      ∀ premium ∈ Icc a b,
        (0 : EReal) ≤
          CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
            premium cost hc.le 𝓕 initial -
          CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
            premium cost hc.le p ∧
        CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
            premium cost hc.le 𝓕 initial -
          CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
            premium cost hc.le p ≤ ((C * (premium - nominal) ^ 2 / 2 : ℝ) : EReal) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_quadratic_regret_bound
    hBF hBmeas hBcont hnull F x hF hx hc hi hij ha
  exact ⟨C, hC, hbound nominal hnominal initial⟩

end ContinuousDriver

section AEContinuousDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- Final same-filtration entry point with only a.e. Brownian path continuity.
The state is the actual canonical positive CIR construction on the repaired
driver, and the regret concerns its original stochastic-control objective. -/
theorem exists_uniform_quadratic_regret_bound_ae {cost i j a b : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : ∀ premium ∈ Icc a b, PairPremiumRegularity.Active F cost i j premium) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ nominal ∈ Icc a b, ∀ initial : Fin 2,
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
        (∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
          nominal cost hc.le p = CIRSwitchingControl.value S (PairBandValue.levels i j)
            (fun _ => 0) nominal cost hc.le 𝓕 initial ∧
        ∀ premium ∈ Icc a b,
          (0 : EReal) ≤
            CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
              premium cost hc.le 𝓕 initial -
            CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
              premium cost hc.le p ∧
          CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
              premium cost hc.le 𝓕 initial -
            CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
              premium cost hc.le p ≤ ((C * (premium - nominal) ^ 2 / 2 : ℝ) : EReal) :=
  exists_uniform_quadratic_regret_bound
    (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc hi hij ha

/-- The final fixed-nominal quadratic regret conclusion under the manuscript's
usual a.e.-continuous Brownian setup. -/
theorem exists_quadratic_regret_bound_ae {cost i j a b nominal : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : ∀ premium ∈ Icc a b, PairPremiumRegularity.Active F cost i j premium)
    (hnominal : nominal ∈ Icc a b) (initial : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
        nominal cost hc.le p = CIRSwitchingControl.value S (PairBandValue.levels i j)
          (fun _ => 0) nominal cost hc.le 𝓕 initial ∧
      ∀ premium ∈ Icc a b,
        (0 : EReal) ≤
          CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
            premium cost hc.le 𝓕 initial -
          CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
            premium cost hc.le p ∧
        CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
            premium cost hc.le 𝓕 initial -
          CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
            premium cost hc.le p ≤ ((C * (premium - nominal) ^ 2 / 2 : ℝ) : EReal) :=
  exists_quadratic_regret_bound
    (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc hi hij ha hnominal initial

end AEContinuousDriver
end ItoPort.ActualPairPremiumRegret
