import BrownianMotion.StochasticIntegral.OptionalSampling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Centering label-selected noise at actual stopping times

Bounded optional sampling for continuous martingales works in an arbitrary
filtration. A bounded factor measurable at the earlier stopping time may
therefore multiply a stopped increment without changing its zero expectation.
Finite-valued labels select one of finitely many such martingales.

The intervals may have equal endpoints, including time zero. The theorem does
not identify time truncation at the m-th switch with truncation by switch index.
It supplies the actual centered finite-interval noise needed by that later sum.
-/

noncomputable section

namespace ItoPort.ConditionalSwitchingNoise

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {𝓕 : Filtration ℝ≥0 mΩ}
  {M : ℝ≥0 → Ω → ℝ} {τ σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}

theorem stopped_integrable (hM : Martingale M 𝓕 μ)
    (hcont : ∀ ω, Continuous (fun t => M t ω))
    (hτ : IsStoppingTime 𝓕 τ) (hτT : ∀ ω, τ ω ≤ T) :
    Integrable (stoppedValue M τ) μ := by
  have he := hM.stoppedValue_ae_eq_condExp_of_le_const'
    (fun ω _ => (hcont ω).continuousAt.continuousWithinAt) hτ hτT
  exact integrable_condExp.congr he.symm

theorem conditional_stopped_increment_zero (hM : Martingale M 𝓕 μ)
    (hcont : ∀ ω, Continuous (fun t => M t ω))
    (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ)
    (hτσ : ∀ ω, τ ω ≤ σ ω) (hσT : ∀ ω, σ ω ≤ T) :
    μ[stoppedValue M σ - stoppedValue M τ | hτ.measurableSpace] =ᵐ[μ] 0 := by
  have hRC : ∀ ω, IsRightContinuous (fun t => M t ω) :=
    fun ω _ => (hcont ω).continuousAt.continuousWithinAt
  have hiσ := stopped_integrable hM hcont hσ hσT
  have hiτ := stopped_integrable hM hcont hτ (fun ω => (hτσ ω).trans (hσT ω))
  have hproj := hM.stoppedValue_min_ae_eq_condExp' hRC hσ hτ hσT
  have hmin : (fun ω => min (σ ω) (τ ω)) = τ :=
    funext fun ω => min_eq_right (hτσ ω)
  rw [hmin] at hproj
  have hmeas : StronglyMeasurable[hτ.measurableSpace] (stoppedValue M τ) :=
    stronglyMeasurable_stoppedValue
      (hM.stronglyAdapted.isStronglyProgressive_of_rightContinuous hRC) hRC hτ
  have he := condExp_sub hiσ hiτ hτ.measurableSpace
  rw [condExp_of_stronglyMeasurable hτ.measurableSpace_le hmeas hiτ] at he
  filter_upwards [he, hproj] with ω he hp
  simpa only [Pi.sub_apply, hp.symm, sub_self, Pi.zero_apply] using he

theorem weighted_stopped_increment (hM : Martingale M 𝓕 μ)
    (hcont : ∀ ω, Continuous (fun t => M t ω))
    (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ)
    (hτσ : ∀ ω, τ ω ≤ σ ω) (hσT : ∀ ω, σ ω ≤ T)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[hτ.measurableSpace] Z)
    {K : ℝ} (hK : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ K) :
    Integrable (Z * (stoppedValue M σ - stoppedValue M τ)) μ ∧
      (∫ ω, Z ω * (stoppedValue M σ ω - stoppedValue M τ ω) ∂μ) = 0 := by
  have hi := (stopped_integrable hM hcont hσ hσT).sub
    (stopped_integrable hM hcont hτ (fun ω => (hτσ ω).trans (hσT ω)))
  have hiZ : Integrable (Z * (stoppedValue M σ - stoppedValue M τ)) μ :=
    hi.bdd_smul K (hZ.mono hτ.measurableSpace_le).aestronglyMeasurable hK
  refine ⟨hiZ, ?_⟩
  have hp := condExp_stronglyMeasurable_mul_of_bound hτ.measurableSpace_le hZ hi K hK
  have hz := conditional_stopped_increment_zero hM hcont hτ hσ hτσ hσT
  have hc : μ[Z * (stoppedValue M σ - stoppedValue M τ) | hτ.measurableSpace] =ᵐ[μ] 0 := by
    filter_upwards [hp, hz] with ω hp hz
    simpa only [Pi.mul_apply, hz, Pi.zero_apply, mul_zero] using hp
  calc
    _ = ∫ ω, μ[Z * (stoppedValue M σ - stoppedValue M τ) |
        hτ.measurableSpace] ω ∂μ := (integral_condExp hτ.measurableSpace_le).symm
    _ = ∫ _, (0 : ℝ) ∂μ := integral_congr_ae hc
    _ = 0 := integral_zero _ _

/-- The actual stopped increment selected by the earlier measurable label. -/
def selectedIncrement {n : ℕ} (M : Fin n → ℝ≥0 → Ω → ℝ)
    (J : Ω → Fin n) (τ σ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  stoppedValue (M (J ω)) σ ω - stoppedValue (M (J ω)) τ ω

theorem selected_stopped_increment {n : ℕ} (M : Fin n → ℝ≥0 → Ω → ℝ)
    (hM : ∀ i, Martingale (M i) 𝓕 μ)
    (hcont : ∀ i ω, Continuous (fun t => M i t ω))
    (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ)
    (hτσ : ∀ ω, τ ω ≤ σ ω) (hσT : ∀ ω, σ ω ≤ T)
    (J : Ω → Fin n) (hJ : Measurable[hτ.measurableSpace] J) :
    Integrable (selectedIncrement M J τ σ) μ ∧
      (∫ ω, selectedIncrement M J τ σ ω ∂μ) = 0 := by
  classical
  let W : Fin n → Ω → ℝ := fun i ω =>
    (if J ω = i then (1 : ℝ) else 0) *
      (stoppedValue (M i) σ ω - stoppedValue (M i) τ ω)
  have hw (i : Fin n) : Integrable (W i) μ ∧ (∫ ω, W i ω ∂μ) = 0 := by
    apply weighted_stopped_increment (hM i) (hcont i) hτ hσ hτσ hσT (K := 1)
    · exact StronglyMeasurable.ite (hJ (measurableSet_singleton i))
        stronglyMeasurable_const stronglyMeasurable_const
    · exact ae_of_all μ fun ω => by split_ifs <;> norm_num
  have he : selectedIncrement M J τ σ = fun ω => ∑ i : Fin n, W i ω := by
    funext ω
    rw [Finset.sum_eq_single (J ω)]
    · simp only [W, ite_true, one_mul, selectedIncrement]
    · intro i _ hi
      simp only [W, ite_eq_right (Ne.symm hi), zero_mul]
    · simp
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => (hw i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hw i).1]
  simp only [fun i => (hw i).2, Finset.sum_const_zero]

end ItoPort.ConditionalSwitchingNoise
