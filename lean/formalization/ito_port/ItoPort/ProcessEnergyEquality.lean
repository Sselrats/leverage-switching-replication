import MathFin.Foundations.ItoIntegralCLM
import BrownianMotion.Gaussian.StochasticProcesses

/-!
# Zero genuine second-moment differences determine continuous paths

Every fixed-time difference is square integrable. Its zero square integral
implies a.e. equality at that time. Continuity then gives one common event
carrying equality at all times in the closed finite horizon, including T = 0.
No uncountable intersection of individually full-measure events is taken.
-/

noncomputable section

namespace ItoPort.ProcessEnergyEquality

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem eq_at_of_integral_sq_eq_zero (X Y : Ω → ℝ)
    (hmem : MemLp (fun ω => X ω - Y ω) 2 μ)
    (hz : (∫ ω, (X ω - Y ω) ^ 2 ∂μ) = 0) : X =ᵐ[μ] Y := by
  have hsq := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all μ fun ω => sq_nonneg (X ω - Y ω)) hmem.integrable_sq).mp hz
  filter_upwards [hsq] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

theorem eq_on_horizon (T : ℝ≥0) (X Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (hY : ∀ᵐ ω ∂μ, ContinuousOn (fun t => Y t ω) (Icc 0 T))
    (hmem : ∀ t ≤ T, MemLp (fun ω => X t ω - Y t ω) 2 μ)
    (hz : ∀ t ≤ T, (∫ ω, (X t ω - Y t ω) ^ 2 ∂μ) = 0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X t ω = Y t ω := by
  have hX' : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T => X t ω) := by
    filter_upwards [hX] with ω hω
    exact hω.comp_continuous continuous_subtype_val (fun t => t.property)
  have hY' : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T => Y t ω) := by
    filter_upwards [hY] with ω hω
    exact hω.comp_continuous continuous_subtype_val (fun t => t.property)
  have heq := indistinguishable_of_modification hX' hY'
    (fun t : Icc (0 : ℝ≥0) T =>
      eq_at_of_integral_sq_eq_zero (X t) (Y t) (hmem t t.property.2) (hz t t.property.2))
  filter_upwards [heq] with ω hω t ht
  exact hω ⟨t, bot_le, ht⟩

end ItoPort.ProcessEnergyEquality
