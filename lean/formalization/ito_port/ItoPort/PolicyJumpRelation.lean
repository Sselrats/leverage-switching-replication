import ItoPort.PolicyJumpVerification

/-!
# Allowed transition relations and actual switching inequalities

An almost-sure transition restriction implies the required jump bounds at
every finite truncated intervention. The relation is checked at each index,
including simultaneous and time-zero interventions.
-/

noncomputable section
namespace ItoPort.PolicyJumpRelation
open MeasureTheory
open scoped NNReal

variable {Ω Label : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem truncated_jump_le
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (X : ℝ≥0 → Ω → ℝ) (u : Label → ℝ → ℝ)
    (R : Label → Label → Prop) {cost : ℝ}
    (hpositive : ∀ t ω, 0 < X t ω)
    (hrelation : ∀ᵐ ω ∂μ, ∀ n : ℕ, τ (n + 1) ω < ⊤ → R (ι n ω) (ι (n + 1) ω))
    (hstrip : ∀ i j y, R i j → 0 < y → u j y - u i y ≤ cost) :
    ∀ T m, ∀ᵐ ω ∂μ, ∀ n ∈ SwitchingCount.truncatedEvents τ m T ω,
      SwitchingTelescoping.switchJump τ ι X u n ω ≤ cost := by
  intro T m
  filter_upwards [hrelation] with ω hω n hn
  have he := (SwitchingCount.mem_truncatedEvents τ m T ω n).mp hn
  have hnpos : 1 ≤ n := he.1
  have hnfinite : τ n ω < ⊤ := he.2.2.trans_lt (WithTop.coe_lt_top T)
  have hsucc : n - 1 + 1 = n := by omega
  have hr := hω (n - 1) (by simpa only [hsucc] using hnfinite)
  rw [hsucc] at hr
  exact hstrip _ _ _ hr (hpositive _ _)

end ItoPort.PolicyJumpRelation
