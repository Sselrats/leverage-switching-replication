import Switching.GammaMarginalUniqueness
import Switching.StationaryAnchor
import Switching.ZeroOccupationFlows

/-!
# The original normalized compact-balanced measure problem

Feasibility contains only finite positive-state occupation and switching
measures, total occupation mass one, and the original C2 compact-test
balance. The Gamma marginal and all state moment inputs are consequences.

Above the finite-menu threshold, the actual anchor occupation attains the
maximum, and equality is equivalent to actual AE complementary slackness
for the constructed certificate. These are statements about the measure
problem; stochastic policy realization and long-run rewards are separate.
-/

noncomputable section
namespace Switching.BalancedOccupation
open MeasureTheory Set Filter
open scoped BigOperators

variable {Label : Type*} [Fintype Label] [DecidableEq Label]

structure Feasible (F : ℝ) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ) : Prop where
  occupation_finite : ∀ i, IsFiniteMeasure (m i)
  switching_finite : ∀ e, IsFiniteMeasure (n e)
  mass_one : (∑ i, m i) univ = 1
  occupation_positive : ∀ i, ∀ᵐ x ∂m i, 0 < x
  switching_positive : ∀ e, ∀ᵐ x ∂n e, 0 < x
  balance : CompactBalance.Satisfies F m n

theorem Feasible.marginal {F : ℝ} {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hf : Feasible F m n) (hF : 1 < F) :
    ∑ i, m i = GammaMeasure.law F := by
  have : ∀ i, IsFiniteMeasure (m i) := hf.occupation_finite
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  exact GammaMarginalUniqueness.occupation_sum_eq_law hF m n hf.mass_one
    hf.occupation_positive hf.balance

theorem Feasible.integrable_id {F : ℝ} {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hf : Feasible F m n) (hF : 1 < F)
    (i : Label) : Integrable (fun x : ℝ => x) (m i) :=
  GammaOccupation.integrable_id hF m (hf.marginal hF) i

theorem Feasible.first_moment {F : ℝ} {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hf : Feasible F m n) (hF : 1 < F) :
    (∑ i, ∫ x, x ∂m i) = 1 :=
  GammaOccupation.sum_firstMoment_eq_one hF m (hf.marginal hF)

theorem Feasible.absolutelyContinuous {F : ℝ} {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hf : Feasible F m n) (hF : 1 < F)
    (i : Label) : m i ≪ volume.restrict (Ioi 0) :=
  MenuOccupationCertificate.occupation_absolutelyContinuous m (hf.marginal hF) i

/-- The previous Gamma-marginal class is exactly the original normalized
compact-balanced class; it is no longer an additional hypothesis. -/
theorem feasible_iff_gamma {N : ℕ} {F : ℝ} (hF : 1 < F)
    (m : Fin (N + 1) → Measure ℝ) (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ) :
    Feasible F m n ↔ StationaryAnchor.GammaFeasible F m n := by
  constructor
  · intro hf
    exact ⟨hf.marginal hF, hf.switching_finite, hf.switching_positive, hf.balance⟩
  · rintro ⟨hmarg, hn, hpos, hbalance⟩
    have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
    exact ⟨GammaOccupation.occupation_isFiniteMeasure hF m hmarg, hn,
      by rw [hmarg]; exact measure_univ,
      GammaOccupation.state_pos_ae m hmarg, hpos, hbalance⟩

theorem anchor_feasible (N : ℕ) {F : ℝ} (hF : 1 < F) :
    Feasible F (StationaryAnchor.occupation N F) (StationaryAnchor.switching N) :=
  (feasible_iff_gamma hF _ _).2 (StationaryAnchor.feasible N hF)

theorem objective_le_anchor
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (m : Fin (N + 1) → Measure ℝ) (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    (hf : Feasible F m n) :
    OccupationGap.objective m n (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost ≤
      PairCost.meanReward eta (level 0) := by
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  exact CompactBalanceExtension.objective_le_anchor_of_compactBalance m (hf.marginal hF) n
    hf.switching_positive hf.balance hF heta horder hpremium hcost

/-- The maximum of the original normalized measure problem is achieved
by permanent anchor occupation when the cost is above the path threshold. -/
theorem anchor_isGreatest
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost) :
    IsGreatest {g : ℝ | ∃ (m : Fin (N + 1) → Measure ℝ)
      (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ), Feasible F m n ∧
        OccupationGap.objective m n
          (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost = g}
      (PairCost.meanReward eta (level 0)) := by
  refine ⟨⟨StationaryAnchor.occupation N F, StationaryAnchor.switching N,
    anchor_feasible N hF, StationaryAnchor.objective_eq_anchor N hF eta cost level⟩, ?_⟩
  rintro g ⟨m, n, hf, rfl⟩
  exact objective_le_anchor hF heta horder hpremium hcost m n hf

/-- Above the threshold, vanishing of the two actual residual families
characterizes all optimal feasible measure vectors. -/
theorem objective_eq_iff_complementary_slackness
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (m : Fin (N + 1) → Measure ℝ) (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    (hf : Feasible F m n) :
    let R := fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)
    let h := fun i : Fin (N + 1) => MenuOccupationCertificate.certificate F eta cost level i
    let A := fun i : Fin (N + 1) => GeneratorIdentity.generator F (h i)
    OccupationGap.objective m n R cost = PairCost.meanReward eta (level 0) ↔
      (∀ i, OccupationGap.runningResidual R A (PairCost.meanReward eta (level 0)) i =ᵐ[m i] 0) ∧
      (∀ e, OccupationGap.switchingSlack h cost e =ᵐ[n e] 0) := by
  have : ∀ i, IsFiniteMeasure (m i) := hf.occupation_finite
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  have hmarg := hf.marginal hF
  have hpos : ∀ e, ∀ᵐ x ∂n e, 0 ≤ x :=
    fun e => (hf.switching_positive e).mono fun _ hx => hx.le
  apply OccupationGap.objective_eq_iff_complementary_slackness m n _ _ _ _ cost
    (MenuOccupationCertificate.running_reward_integrable hF m hmarg)
    (MenuOccupationCertificate.certificate_generator_integrable m hmarg hF heta horder hpremium)
    (MenuOccupationCertificate.switching_difference_integrable n hpos hF heta horder hpremium hcost)
    (GammaOccupation.sum_mass_eq_one hF m hmarg)
    (CompactBalanceExtension.summed_balance_of_compactBalance m hmarg n
      hf.switching_positive hf.balance hF heta horder hpremium hcost)
  · intro i
    filter_upwards [MenuOccupationCertificate.certificate_generator_le_ae
      m hmarg hF heta horder hpremium i] with x hx
    unfold OccupationGap.runningResidual
    linarith
  · intro e
    filter_upwards [hpos e] with x hx
    exact sub_nonneg.mpr (MenuOccupationCertificate.certificate_strip
      hF heta horder hpremium hcost
      (show e.val.1.val ≤ N by have := e.val.1.isLt; omega)
      (show e.val.2.val ≤ N by have := e.val.2.isLt; omega) hx)

end Switching.BalancedOccupation
end
