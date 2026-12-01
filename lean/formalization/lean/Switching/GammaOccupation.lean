import Switching.GammaMeasure
import Switching.OccupationPremium
import Switching.OccupationGap

/-!
# Occupation measures with the explicit Gamma marginal

For a finite menu, the equation `sum occupation = GammaMeasure.law F`
implies componentwise finiteness, integrability of the state, positivity
almost everywhere, total mass one, and total first moment one. These facts
discharge the measure hypotheses in the premium objective and gap identity.

The marginal equation is an explicit hypothesis. This file does not derive
it from CIR invariance, construct occupation measures for policies, or prove
the supplied summed generator balance. It identifies only deterministic
integral objectives, not stochastic long-run rewards.
-/

noncomputable section

namespace Switching.GammaOccupation

open MeasureTheory Set Filter
open scoped BigOperators

variable {Label : Type*} [Fintype Label]

theorem occupation_le_law {F : ℝ} (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F) (i : Label) :
    occupation i ≤ GammaMeasure.law F := by
  rw [← hmarginal]
  apply Measure.le_iff.2
  intro s _
  rw [Measure.finsetSum_apply]
  exact Finset.single_le_sum (fun j _ => (show 0 ≤ occupation j s from bot_le))
    (Finset.mem_univ i)

theorem occupation_isFiniteMeasure {F : ℝ} (hF : 1 < F)
    (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F) (i : Label) :
    IsFiniteMeasure (occupation i) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  exact isFiniteMeasure_of_le (GammaMeasure.law F) (occupation_le_law occupation hmarginal i)

theorem integrable_id {F : ℝ} (hF : 1 < F) (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F) (i : Label) :
    Integrable (fun x : ℝ => x) (occupation i) :=
  (GammaMeasure.integrable_id_law hF).mono_measure (occupation_le_law occupation hmarginal i)

/-- Positivity is inherited from support of the supplied marginal. -/
theorem state_pos_ae {F : ℝ} (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F) (i : Label) :
    ∀ᵐ x ∂occupation i, 0 < x := by
  have hpos : ∀ᵐ x ∂GammaMeasure.law F, 0 < x := by
    rw [ae_iff]
    simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using GammaMeasure.law_nonpositive F
  exact ae_mono (occupation_le_law occupation hmarginal i) hpos

theorem state_nonneg_ae {F : ℝ} (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F) (i : Label) :
    ∀ᵐ x ∂occupation i, 0 ≤ x :=
  (state_pos_ae occupation hmarginal i).mono fun _ hx => hx.le

theorem sum_mass_eq_one {F : ℝ} (hF : 1 < F) (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F) :
    (∑ i, (occupation i).real univ) = 1 := by
  have : ∀ i, IsFiniteMeasure (occupation i) := occupation_isFiniteMeasure hF occupation hmarginal
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have h := integral_finsetSum_measure (μ := occupation) (s := Finset.univ)
    (f := fun _ : ℝ => (1 : ℝ)) (fun _ _ => integrable_const 1)
  rw [hmarginal] at h
  simpa using h.symm

theorem sum_firstMoment_eq_one {F : ℝ} (hF : 1 < F) (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F) :
    (∑ i, ∫ x, x ∂occupation i) = 1 := by
  rw [← integral_finsetSum_measure (fun i _ => integrable_id hF occupation hmarginal i),
    hmarginal, GammaMeasure.integral_id_law hF]

theorem reward_integrable {F : ℝ} (hF : 1 < F) (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (leverage fee : Label → ℝ) (premium : ℝ) (i : Label) :
    Integrable (OccupationPremium.reward leverage fee id premium i) (occupation i) := by
  have : ∀ i, IsFiniteMeasure (occupation i) := occupation_isFiniteMeasure hF occupation hmarginal
  exact OccupationPremium.reward_integrable occupation leverage fee id
    (integrable_id hF occupation hmarginal) premium i

omit [Fintype Label] in
/-- The constant-holding reward is computed against the actual probability law. -/
theorem integral_reward_law {F : ℝ} (hF : 1 < F)
    (leverage fee : Label → ℝ) (premium : ℝ) (i : Label) :
    (∫ x, OccupationPremium.reward leverage fee id premium i x ∂GammaMeasure.law F) =
      leverage i * premium - fee i - leverage i ^ 2 / 2 := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have h := OccupationPremium.integral_reward (fun _ : Label => GammaMeasure.law F)
    leverage fee id (fun _ => GammaMeasure.integrable_id_law hF) premium i
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, id_eq,
    GammaMeasure.integral_id_law hF, mul_one] using h

omit [Fintype Label] in
theorem integral_holding_reward {F : ℝ} (hF : 1 < F) (eta leverage : ℝ) :
    (∫ x, eta * leverage - leverage ^ 2 * x / 2 ∂GammaMeasure.law F) =
      eta * leverage - leverage ^ 2 / 2 := by
  have h := integral_reward_law hF (fun _ : Unit => leverage) (fun _ => 0) eta ()
  have heq : (fun x : ℝ => eta * leverage - leverage ^ 2 * x / 2) =
      OccupationPremium.reward (fun _ : Unit => leverage) (fun _ => 0) id eta () := by
    funext x
    unfold OccupationPremium.reward
    simp only [id_eq]
    ring
  rw [heq]
  simpa only [sub_zero, mul_comm leverage eta] using h

theorem meanLeverage_mem_Icc {F : ℝ} (hF : 1 < F) (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (leverage : Label → ℝ) (lower upper : ℝ)
    (hlabels : ∀ i, lower ≤ leverage i ∧ leverage i ≤ upper) :
    OccupationPremium.meanLeverage occupation leverage ∈ Icc lower upper := by
  have : ∀ i, IsFiniteMeasure (occupation i) := occupation_isFiniteMeasure hF occupation hmarginal
  exact OccupationPremium.meanLeverage_mem_Icc occupation leverage lower upper
    (sum_mass_eq_one hF occupation hmarginal) hlabels

theorem gain_affine {F : ℝ} (hF : 1 < F) (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (leverage fee : Label → ℝ) (cost switchRate nominal premium : ℝ) :
    OccupationPremium.gain occupation leverage fee id cost switchRate premium =
      OccupationPremium.gain occupation leverage fee id cost switchRate nominal +
        OccupationPremium.meanLeverage occupation leverage * (premium - nominal) := by
  have : ∀ i, IsFiniteMeasure (occupation i) := occupation_isFiniteMeasure hF occupation hmarginal
  exact OccupationPremium.gain_affine occupation leverage fee id
    (integrable_id hF occupation hmarginal) cost switchRate nominal premium

theorem gain_le_reward_bound {F : ℝ} (hF : 1 < F) (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (leverage fee : Label → ℝ) {cost switchRate premium bound : ℝ}
    (hcost : 0 ≤ cost) (hrate : 0 ≤ switchRate)
    (hbound : ∀ i, leverage i * premium - fee i ≤ bound) :
    OccupationPremium.gain occupation leverage fee id cost switchRate premium ≤ bound := by
  have : ∀ i, IsFiniteMeasure (occupation i) := occupation_isFiniteMeasure hF occupation hmarginal
  exact OccupationPremium.gain_le_reward_bound occupation leverage fee id
    (integrable_id hF occupation hmarginal) (state_nonneg_ae occupation hmarginal)
    (sum_mass_eq_one hF occupation hmarginal) hcost hrate hbound

theorem gain_le_sum_abs_rewards {F : ℝ} (hF : 1 < F) (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (leverage fee : Label → ℝ) {cost switchRate premium : ℝ}
    (hcost : 0 ≤ cost) (hrate : 0 ≤ switchRate) :
    OccupationPremium.gain occupation leverage fee id cost switchRate premium ≤
      ∑ i, |leverage i * premium - fee i| := by
  have : ∀ i, IsFiniteMeasure (occupation i) := occupation_isFiniteMeasure hF occupation hmarginal
  exact OccupationPremium.gain_le_sum_abs_rewards occupation leverage fee id
    (integrable_id hF occupation hmarginal) (state_nonneg_ae occupation hmarginal)
    (sum_mass_eq_one hF occupation hmarginal) hcost hrate

/-- The policy family remains fixed as the premium varies. Only its actual
Gamma marginal and nonnegative switching costs are needed for convexity. -/
theorem value_convex {Policy : Type*} [Nonempty Policy] {F : ℝ} (hF : 1 < F)
    (occupation : Policy → Label → Measure ℝ)
    (hmarginal : ∀ p, ∑ i, occupation p i = GammaMeasure.law F)
    (leverage fee : Label → ℝ) {cost : ℝ} (switchRate : Policy → ℝ)
    (hcost : 0 ≤ cost) (hrate : ∀ p, 0 ≤ switchRate p) :
    ConvexOn ℝ univ (OccupationPremium.value occupation leverage fee id cost switchRate) := by
  have : ∀ p i, IsFiniteMeasure (occupation p i) :=
    fun p => occupation_isFiniteMeasure hF (occupation p) (hmarginal p)
  exact OccupationPremium.value_convex occupation leverage fee id
    (fun p => integrable_id hF (occupation p) (hmarginal p))
    (fun p => state_nonneg_ae (occupation p) (hmarginal p))
    (fun p => sum_mass_eq_one hF (occupation p) (hmarginal p)) switchRate hcost hrate

/-- The normalized marginal supplies occupation finiteness, running-reward
integrability, and normalization in the gap identity. Generator integrability,
switching-difference integrability, and the summed balance remain explicit. -/
theorem gap_identity [DecidableEq Label] {F : ℝ} (hF : 1 < F)
    (occupation : Label → Measure ℝ)
    (hmarginal : ∑ i, occupation i = GammaMeasure.law F)
    (switching : OccupationGap.Edge Label → Measure ℝ)
    [∀ e, IsFiniteMeasure (switching e)]
    (leverage fee : Label → ℝ) (premium : ℝ) (A h : Label → ℝ → ℝ) (g cost : ℝ)
    (hA : ∀ i, Integrable (A i) (occupation i))
    (hdiff : ∀ e, Integrable (OccupationGap.biasDifference h e) (switching e))
    (hbalance : (∑ i, ∫ x, A i x ∂occupation i) +
      (∑ e, ∫ x, OccupationGap.biasDifference h e x ∂switching e) = 0) :
    g - OccupationGap.objective occupation switching
      (OccupationPremium.reward leverage fee id premium) cost =
      OccupationGap.runningGap occupation (OccupationPremium.reward leverage fee id premium) A g +
        OccupationGap.switchingGap switching h cost := by
  have : ∀ i, IsFiniteMeasure (occupation i) := occupation_isFiniteMeasure hF occupation hmarginal
  exact OccupationGap.gap_identity occupation switching
    (OccupationPremium.reward leverage fee id premium) A h g cost
    (reward_integrable hF occupation hmarginal leverage fee premium) hA hdiff
    (sum_mass_eq_one hF occupation hmarginal) hbalance

end Switching.GammaOccupation

end
