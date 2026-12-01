import ItoPort.CIRBetweenStops
import ItoPort.ActualCIRControl

/-!
The averaged post-entry CIR occupation estimate on the original Brownian
basis. The initial state at the first stop is genuinely random and integrable.
Both the exact balance and the upper bound follow from proved stopped Dynkin,
without constructing a separate random-initial SDE.
-/

noncomputable section
namespace ItoPort.CIRBetweenStopsOccupation
open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω)) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "hR" => ActualCIRControl.driver_filtered hBF hcont hnull
local notation "hRm" => ActualCIRControl.driver_measurable hBF
local notation "hRc" => ActualCIRControl.driver_continuous (μ := μ) (B := B)
local notation "Y" => CIRStoppingOccupation.terminalState S
local notation "O" => CIRStoppingOccupation.occupation S

theorem stopped_balance {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hmean : (∫⁻ ω, τ ω ∂μ) ≠ ⊤) :
    (∫ ω, Y τ ω ∂μ) = x + (∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) -
      ∫ ω, O τ ω ∂μ := by
  have hb := CIRStoppingOccupation.integrable_stopping_time_bounds S τ hR hRc hnull hτ hmean
  have hlip : LocallyLipschitzOn (Ioi 0) (deriv (id : ℝ → ℝ)) := by
    have hd : deriv (id : ℝ → ℝ) = fun _ => 1 := by funext y; simp
    rw [hd]
    exact (LocallyLipschitz.const (1 : ℝ)).locallyLipschitzOn
  have he := (CIRFilteredStoppedDynkin.expected_identity hR hRm hRc hnull F x hF hx
    (f := id) contDiff_id.contDiffOn hlip (K := 1) (by norm_num)
    (by intro y hy; simp) τ hτ hmean).2.2
  have hg : (fun ω => CIRFilteredStoppedDynkin.generatorIntegral hR hRm hRc F x hF hx
      (f := id) τ ω) = fun ω => StoppingTimeFiniteMean.realTime τ ω - O τ ω := by
    funext ω
    have hgen : Switching.GeneratorIdentity.generator F (id : ℝ → ℝ) = fun y => 1-y := by
      funext y
      simp [Switching.GeneratorIdentity.generator]
    change (∫ s, Switching.GeneratorIdentity.generator F id ((S).process s ω)
      ∂timeMeasure_T ((τ ω).untopD 0)) = _
    rw [hgen, integral_sub (integrable_const 1) (CIRStoppingOccupation.path_integrable S _ ω)]
    simp [StoppingTimeFiniteMean.realTime, CIRStoppingOccupation.occupation,
      integral_const, timeMeasure_T, measureReal_def, timeMeasure_Ioc]
  change (∫ ω, Y τ ω ∂μ) = x + ∫ ω,
    CIRFilteredStoppedDynkin.generatorIntegral hR hRm hRc F x hF hx (f := id) τ ω ∂μ at he
  rw [hg, integral_sub hb.2.1 hb.2.2.1] at he
  linarith

variable {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ)
  (hτσ : ∀ᵐ ω ∂μ, τ ω ≤ σ ω) (hmean : (∫⁻ ω, σ ω ∂μ) ≠ ⊤)

local notation "I" => CIRBetweenStops.integralBetween hR hRm hRc F x hF hx id τ σ

include hτ hσ hτσ hmean in
/-- Exact occupation balance and its nonnegative-terminal-state upper bound,
including actual integrability of the random state at entry. -/
theorem integrable_and_balance :
    Integrable (Y τ) μ ∧ Integrable (Y σ) μ ∧ Integrable I μ ∧
      Integrable (fun ω => StoppingTimeFiniteMean.realTime σ ω -
        StoppingTimeFiniteMean.realTime τ ω) μ ∧
      (∫ ω, I ω ∂μ) = (∫ ω, Y τ ω ∂μ) +
        (∫ ω, StoppingTimeFiniteMean.realTime σ ω - StoppingTimeFiniteMean.realTime τ ω ∂μ) -
        (∫ ω, Y σ ω ∂μ) ∧
      (∫ ω, I ω ∂μ) ≤ (∫ ω, Y τ ω ∂μ) +
        (∫ ω, StoppingTimeFiniteMean.realTime σ ω - StoppingTimeFiniteMean.realTime τ ω ∂μ) := by
  have hmt := CIRBetweenStops.earlier_finite_mean hτσ hmean
  have ht := CIRStoppingOccupation.integrable_stopping_time_bounds S τ hR hRc hnull hτ hmt
  have hs := CIRStoppingOccupation.integrable_stopping_time_bounds S σ hR hRc hnull hσ hmean
  have he : I =ᵐ[μ] fun ω => O σ ω - O τ ω := by
    filter_upwards [CIRBetweenStops.finite_time_order hτ hσ hτσ hmean] with ω ho
    exact CIRBetweenStops.integral_between_eq_sub ho.2.2
      (CIRStoppingOccupation.path_integrable S _ ω)
  have hIi : Integrable I μ := (hs.2.2.1.sub ht.2.2.1).congr he.symm
  have htbal := stopped_balance hBF hcont hnull F x hF hx hτ hmt
  have hsbal := stopped_balance hBF hcont hnull F x hF hx hσ hmean
  have hid : (∫ ω, I ω ∂μ) = (∫ ω, Y τ ω ∂μ) +
      (∫ ω, StoppingTimeFiniteMean.realTime σ ω - StoppingTimeFiniteMean.realTime τ ω ∂μ) -
        (∫ ω, Y σ ω ∂μ) := by
    rw [integral_congr_ae he, integral_sub hs.2.2.1 ht.2.2.1,
      integral_sub hs.2.1 ht.2.1]
    linarith
  refine ⟨ht.2.2.2.2.1, hs.2.2.2.2.1, hIi, hs.2.1.sub ht.2.1, hid, ?_⟩
  rw [hid]
  exact sub_le_self _ (integral_nonneg fun ω => ((S).positive _ ω).le)

end ItoPort.CIRBetweenStopsOccupation
