import Switching.GammaOccupation
import Switching.FiniteMenuThreshold
import Switching.GeneratorIntegrability

/-!
# The concrete finite-menu certificate for a measure objective

The certificate uses the actual integral biases, recursive path potentials,
and derivative-based CIR differential operator. The Gamma marginal supplies
occupation finiteness and state integrability; finite switching measures
and the concrete strip supply integrability of bias differences.

The marginal identity, support of switching measures, and summed balance
remain explicit measure-level inputs. This is not a construction of policy
occupation flows or an Itô verification theorem for CIR sample paths.
-/

noncomputable section

namespace Switching.MenuOccupationCertificate

open MeasureTheory Set Filter
open scoped BigOperators

def certificate (F eta cost : ℝ) (level : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  GeneratorIdentity.value F eta (level 0) (level i) x +
    2 * PathCertificate.potential (FiniteMenuThreshold.costs F eta level) (cost / 2) i

theorem certificate_continuous {F : ℝ} (hF : 1 < F) (eta cost : ℝ)
    (level : ℕ → ℝ) (i : ℕ) : Continuous (certificate F eta cost level i) :=
  ((GeneratorIdentity.value_C1 hF eta (level 0) (level i)).1.continuous).add continuous_const

theorem anchor_conditions {level : ℕ → ℝ} {N : ℕ} {eta : ℝ}
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (i : Fin (N + 1)) :
    level 0 ≤ level i ∧ (level 0 = level i ∨ eta < (level 0 + level i) / 2) := by
  by_cases hi : i.val = 0
  · simp [hi]
  · exact ⟨(horder 0 i (by omega) (by have := i.isLt; omega)).le,
      Or.inr (AnalyticMenuCertificate.midpoint_above_eta horder hpremium
        (by omega) (by have := i.isLt; omega))⟩

/-- Domination by the actual Gamma marginal transfers Lebesgue-a.e. results. -/
theorem occupation_absolutelyContinuous {Label : Type*} [Fintype Label] {F : ℝ}
    (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F) (i : Label) :
    occupation i ≪ volume.restrict (Ioi 0) :=
  (GammaOccupation.occupation_le_law occupation hmarginal i).absolutelyContinuous.trans
    (withDensity_absolutelyContinuous _ _)

theorem certificate_strip {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    certificate F eta cost level b x - certificate F eta cost level a x ≤ cost :=
  FiniteMenuThreshold.concrete_bias_strip_of_threshold
    (fun x => -((level 0) ^ 2 / 2) * x) hF heta horder hpremium hcost ha hb hx

theorem certificate_difference_abs_le {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    |certificate F eta cost level b x - certificate F eta cost level a x| ≤ cost := by
  apply abs_le.mpr
  constructor
  · have h := certificate_strip hF heta horder hpremium hcost hb ha hx
    linarith
  · exact certificate_strip hF heta horder hpremium hcost ha hb hx

/-- Bounded differences are integrable without moments of switching states. -/
theorem switching_difference_integrable
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (switching : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    [∀ e, IsFiniteMeasure (switching e)]
    (hsupport : ∀ e, ∀ᵐ x ∂switching e, 0 ≤ x)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost) :
    ∀ e, Integrable
      (OccupationGap.biasDifference (fun i : Fin (N + 1) => certificate F eta cost level i) e)
      (switching e) := by
  apply OccupationGap.difference_integrable_of_bounded switching _ cost
  · intro e
    exact ((certificate_continuous hF eta cost level e.val.2).sub
      (certificate_continuous hF eta cost level e.val.1)).aestronglyMeasurable
  · intro e
    filter_upwards [hsupport e] with x hx
    exact certificate_difference_abs_le hF heta horder hpremium hcost
      (by have := e.val.1.isLt; omega) (by have := e.val.2.isLt; omega) hx

theorem running_reward_integrable
    {level : ℕ → ℝ} {N : ℕ} {F eta : ℝ} (hF : 1 < F)
    (occupation : Fin (N + 1) → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F) (i : Fin (N + 1)) :
    Integrable (GeneratorIdentity.reward eta (level i)) (occupation i) := by
  have : IsFiniteMeasure (occupation i) :=
    GammaOccupation.occupation_isFiniteMeasure hF occupation hmarginal i
  exact GeneratorIntegrability.reward_integrable
    (GammaOccupation.integrable_id hF occupation hmarginal i) eta (level i)

theorem certificate_generator_integrable
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (occupation : Fin (N + 1) → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (i : Fin (N + 1)) :
    Integrable (GeneratorIdentity.generator F (certificate F eta cost level i)) (occupation i) := by
  have : IsFiniteMeasure (occupation i) :=
    GammaOccupation.occupation_isFiniteMeasure hF occupation hmarginal i
  obtain ⟨hab, hm⟩ := anchor_conditions horder hpremium i
  exact GeneratorIntegrability.shifted_value_generator_integrable hF heta hab hm
    (GammaOccupation.integrable_id hF occupation hmarginal i)
    (occupation_absolutelyContinuous occupation hmarginal i) _

theorem certificate_generator_le_ae
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (occupation : Fin (N + 1) → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (i : Fin (N + 1)) :
    ∀ᵐ x ∂occupation i,
      GeneratorIdentity.generator F (certificate F eta cost level i) x +
        GeneratorIdentity.reward eta (level i) x ≤ PairCost.meanReward eta (level 0) := by
  obtain ⟨hab, hm⟩ := anchor_conditions horder hpremium i
  exact GeneratorIntegrability.shifted_value_generator_le_ae hF heta hab hm
    (occupation_absolutelyContinuous occupation hmarginal i) _

/-- The exact path threshold yields a concrete upper certificate for every
measure vector with the specified Gamma marginal and summed balance.
All reward/generator/difference integrability and both slack inequalities
are derived from the explicit formulas. -/
theorem objective_le_anchor
    {level : ℕ → ℝ} {N : ℕ} {F eta cost : ℝ}
    (occupation : Fin (N + 1) → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (switching : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    [∀ e, IsFiniteMeasure (switching e)]
    (hsupport : ∀ e, ∀ᵐ x ∂switching e, 0 ≤ x)
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (hbalance :
      (∑ i : Fin (N + 1), ∫ x,
        GeneratorIdentity.generator F (certificate F eta cost level i) x ∂occupation i) +
      (∑ e, ∫ x, OccupationGap.biasDifference
        (fun i : Fin (N + 1) => certificate F eta cost level i) e x ∂switching e) = 0) :
    OccupationGap.objective occupation switching
      (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost ≤
      PairCost.meanReward eta (level 0) := by
  have : ∀ i, IsFiniteMeasure (occupation i) :=
    GammaOccupation.occupation_isFiniteMeasure hF occupation hmarginal
  apply OccupationGap.objective_le_certificate occupation switching
    (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i))
    (fun i : Fin (N + 1) => GeneratorIdentity.generator F (certificate F eta cost level i))
    (fun i : Fin (N + 1) => certificate F eta cost level i)
    (PairCost.meanReward eta (level 0)) cost
    (running_reward_integrable hF occupation hmarginal)
    (certificate_generator_integrable occupation hmarginal hF heta horder hpremium)
    (switching_difference_integrable switching hsupport hF heta horder hpremium hcost)
    (GammaOccupation.sum_mass_eq_one hF occupation hmarginal) hbalance
  · intro i
    filter_upwards [certificate_generator_le_ae occupation hmarginal hF heta horder hpremium i]
      with x hx
    unfold OccupationGap.runningResidual
    linarith
  · intro e
    filter_upwards [hsupport e] with x hx
    have h := certificate_strip hF heta horder hpremium hcost
      (show e.val.1.val ≤ N by have := e.val.1.isLt; omega)
      (show e.val.2.val ≤ N by have := e.val.2.isLt; omega) hx
    exact sub_nonneg.mpr h

end Switching.MenuOccupationCertificate
