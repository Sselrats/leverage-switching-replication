import Switching.CompactBalanceLimit
import Switching.SmoothBiasApproximation
import Switching.CutoffOccupation

/-!
# Extending compact C2 balance to the actual clipped biases

The test sequence is explicitly constructed by smoothing the positive part
inside the actual bias integral, then multiplying by a fixed smooth cutoff.
Its values converge everywhere, its generators converge off the single
clipping point, and both have proved uniform bounds on a fixed compact set.
Dominated convergence therefore extends the original C2 balance to the
compact C1,1 bias. No approximation or convergence hypothesis is assumed.

Combining this with cutoff removal gives the concrete finite-menu measure
certificate from C2 compact-test balance and a supplied Gamma marginal.
Stationary-measure uniqueness and the stochastic policy interpretation are
still separate obligations.
-/

noncomputable section
namespace Switching.CompactBalanceExtension
open MeasureTheory Set Filter
open scoped BigOperators Topology
open GeneratorIdentity

def biasTest {F : ℝ} (hF : 1 < F) (M J : ℕ) (eta a b c : ℝ) :
    CompactBalance.TestFunction :=
  CompactBalanceLimit.cutoffTest J (SmoothBiasApproximation.value M F eta a b c)
    (SmoothBiasApproximation.value_contDiffOn_two hF M eta a b c)

theorem second_deriv_tendsto_ae {F eta a b : ℝ} {μ : Measure ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b)
    (hm : a = b ∨ eta < (a + b) / 2) (hμ : μ ≪ volume.restrict (Ioi 0)) (c : ℝ) :
    ∀ᵐ x ∂μ, Tendsto (fun M => deriv (deriv (SmoothBiasApproximation.value M F eta a b c)) x)
      atTop (𝓝 (deriv (deriv (fun y => value F eta a b y + c)) x)) := by
  by_cases heq : a = b
  · subst b
    exact Eventually.of_forall (SmoothBiasApproximation.second_deriv_tendsto_self F eta a c)
  · obtain ⟨z, _, hz⟩ := exists_unique_positive_edge_zero hF heta
      (lt_of_le_of_ne hab heq) (hm.resolve_left heq)
    apply hμ.ae_le
    filter_upwards [(volume.restrict (Ioi (0 : ℝ))).ae_ne z] with x hx
    exact SmoothBiasApproximation.second_deriv_tendsto hF (fun he => hx ((hz x).mp he)) c

theorem generator_tendsto_ae {F eta a b : ℝ} {μ : Measure ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b)
    (hm : a = b ∨ eta < (a + b) / 2) (hμ : μ ≪ volume.restrict (Ioi 0)) (c : ℝ) (J : ℕ) :
    ∀ᵐ x ∂μ, Tendsto (fun M => generator F (biasTest hF M J eta a b c) x)
      atTop (𝓝 (generator F (fun y => SmoothCutoff.cutoff J y * (value F eta a b y + c)) x)) := by
  filter_upwards [hμ.ae_le (ae_restrict_mem measurableSet_Ioi),
    CutoffGenerator.shifted_value_twice_differentiable_ae hF heta hab hm hμ c,
    second_deriv_tendsto_ae hF heta hab hm hμ c] with x hx hsecond hlimit
  exact CompactBalanceLimit.cutoff_generator_tendsto F J
    (fun M => (SmoothBiasApproximation.value_C1 hF M eta a b c).1)
    (GeneratorIntegrability.shifted_value_C1 hF eta a b c).1
    (fun M => (SmoothBiasApproximation.second_hasDerivAt hF hx M eta a b c).differentiableAt)
    hsecond (SmoothBiasApproximation.value_tendsto hF eta a b c x)
    (SmoothBiasApproximation.deriv_tendsto hF eta a b c x) hlimit

/-- Original compact C2 balance now applies to the actual compact cutoff bias.
Only absolute continuity of the occupation component is used in this extension. -/
theorem cutoff_bias_balance {Label : Type*} [Fintype Label] [DecidableEq Label]
    {F eta a b : ℝ} (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    [∀ i, IsFiniteMeasure (m i)] [∀ e, IsFiniteMeasure (n e)]
    (hbalance : CompactBalance.Satisfies F m n) (i : Label)
    (hF : 1 < F) (heta : 0 < eta) (hab : a ≤ b)
    (hm : a = b ∨ eta < (a + b) / 2) (hμ : m i ≪ volume.restrict (Ioi 0)) (c : ℝ) (J : ℕ) :
    CompactBalance.labelBalance F m n i
      (fun x => SmoothCutoff.cutoff J x * (value F eta a b x + c)) = 0 := by
  obtain ⟨K, hK, hbound⟩ := SmoothBiasApproximation.exists_compact_bound hF
    (div_pos zero_lt_one (SmoothCutoff.scale_pos J)) eta a b c (2 * SmoothCutoff.scale J)
  obtain ⟨C, _, hC⟩ := CompactBalanceLimit.cutoff_generator_uniform_bound F J
    (fun M => (SmoothBiasApproximation.value_C1 hF M eta a b c).1)
    (fun M => SmoothBiasApproximation.value_contDiffOn_two hF M eta a b c) hbound
  apply CompactBalanceLimit.labelBalance_of_test_limits F m n hbalance i
    (fun M => biasTest hF M J eta a b c) _ K C
  · exact CompactBalanceLimit.cutoff_value_uniform_bound J hK
      (fun M x hx => (hbound M x hx).1)
  · intro x
    exact CompactBalanceLimit.cutoff_tendsto_of_pos J
      (fun y _ => SmoothBiasApproximation.value_tendsto hF eta a b c y) x
  · intro M
    exact Eventually.of_forall (hC M)
  · exact generator_tendsto_ae hF heta hab hm hμ c J

open MenuOccupationCertificate

theorem certificate_cutoff_balance
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (occupation : Fin (N + 1) → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (switching : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    [∀ e, IsFiniteMeasure (switching e)]
    (hbalance : CompactBalance.Satisfies F occupation switching)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (J : ℕ) (i : Fin (N + 1)) :
    CompactBalance.labelBalance F occupation switching i
      (fun x => SmoothCutoff.cutoff J x * certificate F eta cost level i x) = 0 := by
  have : ∀ i, IsFiniteMeasure (occupation i) :=
    GammaOccupation.occupation_isFiniteMeasure hF occupation hmarginal
  obtain ⟨hab, hm⟩ := anchor_conditions horder hpremium i
  exact cutoff_bias_balance occupation switching hbalance i hF heta hab hm
    (occupation_absolutelyContinuous occupation hmarginal i) _ J

theorem summed_balance_of_compactBalance
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (occupation : Fin (N + 1) → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (switching : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    [∀ e, IsFiniteMeasure (switching e)]
    (hsupport : ∀ e, ∀ᵐ x ∂switching e, 0 < x)
    (hbalance : CompactBalance.Satisfies F occupation switching)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost) :
    (∑ i : Fin (N + 1), ∫ x, generator F (certificate F eta cost level i) x ∂occupation i) +
      (∑ e, ∫ x, OccupationGap.biasDifference
        (fun i : Fin (N + 1) => certificate F eta cost level i) e x ∂switching e) = 0 :=
  CutoffOccupation.summed_balance_of_cutoff_tests occupation hmarginal switching hsupport
    hF heta horder hpremium hcost
    (certificate_cutoff_balance occupation hmarginal switching hbalance hF heta horder hpremium)

/-- The concrete menu upper bound requires the original C2 test balance only:
neither a C1,1 test extension nor any cutoff convergence is an input. -/
theorem objective_le_anchor_of_compactBalance
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (occupation : Fin (N + 1) → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (switching : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    [∀ e, IsFiniteMeasure (switching e)]
    (hsupport : ∀ e, ∀ᵐ x ∂switching e, 0 < x)
    (hbalance : CompactBalance.Satisfies F occupation switching)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost) :
    OccupationGap.objective occupation switching
      (fun i : Fin (N + 1) => reward eta (level i)) cost ≤ PairCost.meanReward eta (level 0) :=
  objective_le_anchor occupation hmarginal switching
    (fun e => (hsupport e).mono fun _ hx => hx.le) hF heta horder hpremium hcost
    (summed_balance_of_compactBalance occupation hmarginal switching hsupport hbalance
      hF heta horder hpremium hcost)

end Switching.CompactBalanceExtension
end
