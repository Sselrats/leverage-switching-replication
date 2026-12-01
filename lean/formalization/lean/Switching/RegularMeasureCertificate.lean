import Switching.GenericCutoffBalance

/-!
# A reusable upper bound from a regular analytic certificate

This interface records the explicit analytic hypotheses used by the common
cutoff argument. In particular, original compact-test balance is not silently
extended to C1 functions: the actual cutoff balances remain a visible input.
Applications must construct both the certificate and those balances.
-/

noncomputable section
namespace Switching.RegularMeasureCertificate
open MeasureTheory Set Filter
open scoped BigOperators

variable {Label : Type*} [Fintype Label] [DecidableEq Label]

structure Certificate (F cost g : ℝ) (reward bias : Label → ℝ → ℝ) : Prop where
  regularity : ∀ i, ContDiff ℝ 1 (bias i)
  second : ∀ i, ∀ᵐ x ∂GammaMeasure.law F, DifferentiableAt ℝ (deriv (bias i)) x
  generator_integrable : ∀ i, Integrable (GeneratorIdentity.generator F (bias i)) (GammaMeasure.law F)
  reward_integrable : ∀ i, Integrable (reward i) (GammaMeasure.law F)
  bounds : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 < x →
    |deriv (bias i) x| ≤ K ∧ |bias i x| ≤ K * (1 + x)
  strip : ∀ i j x, 0 < x → |bias j x - bias i x| ≤ cost
  generator_le : ∀ i, ∀ᵐ x ∂GammaMeasure.law F,
    GeneratorIdentity.generator F (bias i) x + reward i x ≤ g

theorem Certificate.summed_balance {F cost g : ℝ} {reward bias : Label → ℝ → ℝ}
    (hc : Certificate F cost g reward bias) (hF : 1 < F)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    (hf : BalancedOccupation.Feasible F m n)
    (htests : ∀ M i, CompactBalance.labelBalance F m n i
      (fun x => SmoothCutoff.cutoff M x * bias i x) = 0) :
    (∑ i, ∫ x, GeneratorIdentity.generator F (bias i) x ∂m i) +
      (∑ e, ∫ x, OccupationGap.biasDifference bias e x ∂n e) = 0 := by
  apply GenericCutoffBalance.summed_balance (bound := cost) hF m n hf bias
    (fun i => (hc.regularity i).differentiable one_ne_zero)
    (fun i => (hc.regularity i).continuous_deriv le_rfl)
    hc.second hc.generator_integrable
  · intro i
    obtain ⟨K, hK, hbound⟩ := hc.bounds i
    exact ⟨K, hK, fun x hx => (hbound x hx).2, fun x hx => (hbound x hx).1⟩
  · intro e x hx
    exact hc.strip e.val.1 e.val.2 x hx
  · exact htests

theorem Certificate.objective_le {F cost g : ℝ} {reward bias : Label → ℝ → ℝ}
    (hc : Certificate F cost g reward bias) (hF : 1 < F)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    (hf : BalancedOccupation.Feasible F m n)
    (htests : ∀ M i, CompactBalance.labelBalance F m n i
      (fun x => SmoothCutoff.cutoff M x * bias i x) = 0) :
    OccupationGap.objective m n reward cost ≤ g := by
  have : ∀ i, IsFiniteMeasure (m i) := hf.occupation_finite
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  have hm := hf.marginal hF
  have hle := GammaOccupation.occupation_le_law m hm
  have hstrip : ∀ e : OccupationGap.Edge Label,
      ∀ᵐ x ∂n e, |OccupationGap.biasDifference bias e x| ≤ cost :=
    fun e => (hf.switching_positive e).mono fun x hx => hc.strip e.val.1 e.val.2 x hx
  apply OccupationGap.objective_le_certificate m n reward
    (fun i => GeneratorIdentity.generator F (bias i)) bias g cost
    (fun i => (hc.reward_integrable i).mono_measure (hle i))
    (fun i => (hc.generator_integrable i).mono_measure (hle i))
    (OccupationGap.difference_integrable_of_bounded n bias cost
      (fun e => ((hc.regularity e.val.2).continuous.sub
        (hc.regularity e.val.1).continuous).aestronglyMeasurable) hstrip)
    (GammaOccupation.sum_mass_eq_one hF m hm) (hc.summed_balance hF m n hf htests)
  · intro i
    filter_upwards [ae_mono (hle i) (hc.generator_le i)] with x hx
    change 0 ≤ g - reward i x - GeneratorIdentity.generator F (bias i) x
    linarith
  · intro e
    filter_upwards [hstrip e] with x hx
    exact sub_nonneg.mpr ((le_abs_self _).trans hx)

end Switching.RegularMeasureCertificate
end
