import Switching.CompactMeasureDetermination
import Switching.CompactBalanceLimit
import Switching.GammaCutoffErrors
import Switching.CompactPoissonRange
import Switching.FiniteStationaryCutoff

/-!
# Identification of the stationary probability marginal

The normalization lemmas use actual positive compact tests and finite-measure
dominated convergence to normalize the proportionality obtained from
zero-mean tests. The final identification uses a constructed Poisson
solution and the compact-test stationary equation, with no assumed density
or moment bounds on the unknown probability measure.
-/

noncomputable section
namespace Switching.GammaMarginalUniqueness
open MeasureTheory Set Filter
open scoped Topology BigOperators

def cutoffTest (N : ℕ) : CompactBalance.TestFunction where
  toFun := SmoothCutoff.cutoff N
  smooth := SmoothCutoff.cutoff_smooth N
  compact := SmoothCutoff.cutoff_hasCompactSupport N
  positive := SmoothCutoff.cutoff_support_positive N

theorem integral_cutoff_tendsto_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) :
    Tendsto (fun N => ∫ x, cutoffTest N x ∂μ) atTop (𝓝 1) := by
  have hlim : Tendsto (fun N => ∫ x, cutoffTest N x ∂μ) atTop
      (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂μ)) := by
    apply CompactBalanceLimit.integral_tendsto_of_uniform_bound
      (fun N => (cutoffTest N).smooth.continuous.aestronglyMeasurable)
      (B := 1)
    · intro N
      exact Eventually.of_forall (SmoothCutoff.cutoff_abs_le_one N)
    · filter_upwards [hpos] with x hx
      exact SmoothCutoff.tendsto_cutoff hx
  simpa using hlim

theorem exists_test_integral_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) :
    ∃ β : CompactBalance.TestFunction, 0 < ∫ x, β x ∂μ := by
  have h := (tendsto_order.1 (integral_cutoff_tendsto_one μ hpos)).1 0 zero_lt_one
  obtain ⟨N, hN⟩ := h.exists
  exact ⟨cutoffTest N, hN⟩

/-- A linear combination stays in the original test class. -/
def centeredTest (ν : Measure ℝ) (β φ : CompactBalance.TestFunction) :
    CompactBalance.TestFunction where
  toFun x := (∫ y, β y ∂ν) * φ x - (∫ y, φ y ∂ν) * β x
  smooth := (contDiff_const.mul φ.smooth).sub (contDiff_const.mul β.smooth)
  compact := φ.compact.mul_left.sub β.compact.mul_left
  positive := (tsupport_sub _ _).trans (union_subset
    (tsupport_mul_subset_right.trans φ.positive)
    (tsupport_mul_subset_right.trans β.positive))

theorem integral_centered (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    (β φ : CompactBalance.TestFunction) :
    (∫ x, centeredTest ν β φ x ∂μ) =
      (∫ x, β x ∂ν) * (∫ x, φ x ∂μ) -
        (∫ x, φ x ∂ν) * (∫ x, β x ∂μ) := by
  change (∫ x, (∫ y, β y ∂ν) * φ x - (∫ y, φ y ∂ν) * β x ∂μ) = _
  rw [integral_sub ((φ.integrable μ).const_mul _) ((β.integrable μ).const_mul _),
    integral_const_mul, integral_const_mul]

theorem integral_centered_self (ν : Measure ℝ) [IsFiniteMeasure ν]
    (β φ : CompactBalance.TestFunction) :
    (∫ x, centeredTest ν β φ x ∂ν) = 0 := by
  rw [integral_centered]
  ring

/-- Compact zero-mean tests determine a positive-state probability law.
Normalization is proved by actual cutoffs tending to one, not assumed as
an additional statement about a generalized test function. -/
theorem measure_eq_of_zero_mean_tests (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (hzero : ∀ φ : CompactBalance.TestFunction,
      (∫ x, φ x ∂ν) = 0 → (∫ x, φ x ∂μ) = 0) : μ = ν := by
  obtain ⟨β, hβ⟩ := exists_test_integral_pos ν hν
  have hprop (φ : CompactBalance.TestFunction) :
      (∫ x, β x ∂ν) * (∫ x, φ x ∂μ) =
        (∫ x, φ x ∂ν) * (∫ x, β x ∂μ) := by
    have hz := hzero (centeredTest ν β φ) (integral_centered_self ν β φ)
    rw [integral_centered] at hz
    exact sub_eq_zero.mp hz
  have hnorm : (∫ x, β x ∂ν) = ∫ x, β x ∂μ := by
    have hleft := (integral_cutoff_tendsto_one μ hμ).const_mul (∫ x, β x ∂ν)
    have hright := (integral_cutoff_tendsto_one ν hν).mul_const (∫ x, β x ∂μ)
    have heq : (fun N => (∫ x, β x ∂ν) * (∫ x, cutoffTest N x ∂μ)) =
        (fun N => (∫ x, cutoffTest N x ∂ν) * (∫ x, β x ∂μ)) := by
      funext N
      exact hprop (cutoffTest N)
    rw [heq] at hleft
    simpa only [mul_one, one_mul] using tendsto_nhds_unique hleft hright
  apply CompactMeasureDetermination.measure_eq_of_compact_tests hμ hν
  intro φ
  have hp := hprop φ
  rw [← hnorm, mul_comm (∫ x, φ x ∂ν)] at hp
  exact mul_left_cancel₀ (ne_of_gt hβ) hp

/-- Every compact zero-Gamma-mean source is annihilated by an arbitrary
positive finite stationary measure. The constructed Poisson solution is
bounded and vanishes near zero, so no density or moment assumption on the
unknown measure is used in passing to the compact cutoff limit. -/
theorem integral_zero_mean_eq_zero {F : ℝ} (hF : 1 < F)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hstationary : ∀ φ : CompactBalance.TestFunction,
      ∫ x, GeneratorIdentity.generator F φ x ∂μ = 0)
    (g : CompactBalance.TestFunction) (hmean : (∫ x, g x ∂GammaMeasure.law F) = 0) :
    (∫ x, g x ∂μ) = 0 := by
  obtain ⟨u, hu, hb, hz, hAu⟩ := CompactPoissonRange.exists_solution hF g hmean
  have heq : GeneratorIdentity.generator F u =ᵐ[μ] g :=
    hpos.mono fun x hx => hAu x hx
  have hi : Integrable (GeneratorIdentity.generator F u) μ :=
    (g.integrable μ).congr heq.symm
  rw [← integral_congr_ae heq]
  exact FiniteStationaryCutoff.integral_generator_eq_zero_of_bounded
    u hF hpos hu hb hz hi hstationary

/-- The Gamma law is the unique positive-state probability measure solving
the actual CIR compact-test stationary equation. This is a measure/PDE
uniqueness result, without any assertion about a stochastic CIR process. -/
theorem probability_eq_law {F : ℝ} (hF : 1 < F)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hstationary : ∀ φ : CompactBalance.TestFunction,
      ∫ x, GeneratorIdentity.generator F φ x ∂μ = 0) : μ = GammaMeasure.law F := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  exact measure_eq_of_zero_mean_tests μ (GammaMeasure.law F) hpos
    (GammaCutoffErrors.ae_pos_of_le_law le_rfl)
    (integral_zero_mean_eq_zero hF μ hpos hstationary)

/-- Summing the original labelwise balance and using probability
normalization identifies the occupation marginal, rather than assuming it. -/
theorem occupation_sum_eq_law {Label : Type*} [Fintype Label] [DecidableEq Label]
    {F : ℝ} (hF : 1 < F) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ)
    [∀ i, IsFiniteMeasure (m i)] [∀ e, IsFiniteMeasure (n e)]
    (hmass : (∑ i, m i) Set.univ = 1)
    (hpos : ∀ i, ∀ᵐ x ∂m i, 0 < x)
    (hbalance : CompactBalance.Satisfies F m n) : ∑ i, m i = GammaMeasure.law F := by
  have : IsProbabilityMeasure (∑ i, m i) := ⟨hmass⟩
  apply probability_eq_law hF (∑ i, m i)
  · rw [ae_finsetSum_measure_iff]
    exact fun i _ => hpos i
  · exact CompactBalance.marginal_weak_stationary F m n hbalance

end Switching.GammaMarginalUniqueness
end
