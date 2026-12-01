import Switching.Premium
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Premium dependence of an occupation-measure objective

This file expands the actual measure objective in v5.5, Section 5.1 and
Supplement S7 Theorem `thm:affine`. The measures are fixed while the premium varies. We
derive, rather than define, the affine dependence of its integrals.

The existence of these measures for a CIR policy, their invariance under
premium changes, the balance equation, and the equality between this
objective and stochastic long-run gain remain external obligations.
-/

namespace Switching.OccupationPremium

open MeasureTheory Set
open scoped BigOperators

noncomputable section

variable {Label State : Type*} [Fintype Label] [MeasurableSpace State]

/-- The affine-in-variance running reward in physical units. -/
def reward (leverage fee : Label → ℝ) (variance : State → ℝ)
    (premium : ℝ) (i : Label) (x : State) : ℝ :=
  leverage i * premium - fee i - leverage i ^ 2 / 2 * variance x

/-- Occupation objective, with finite total switching rate supplied separately. -/
def gain (occupation : Label → Measure State) (leverage fee : Label → ℝ)
    (variance : State → ℝ) (cost switchRate premium : ℝ) : ℝ :=
  (∑ i, ∫ x, reward leverage fee variance premium i x ∂occupation i) - cost * switchRate

def meanLeverage (occupation : Label → Measure State) (leverage : Label → ℝ) : ℝ :=
  ∑ i, (occupation i).real univ * leverage i

omit [Fintype Label] in
theorem reward_integrable (occupation : Label → Measure State)
    [∀ i, IsFiniteMeasure (occupation i)] (leverage fee : Label → ℝ)
    (variance : State → ℝ) (hvariance : ∀ i, Integrable variance (occupation i))
    (premium : ℝ) (i : Label) :
    Integrable (reward leverage fee variance premium i) (occupation i) := by
  exact (integrable_const (leverage i * premium - fee i)).sub
    ((hvariance i).const_mul (leverage i ^ 2 / 2))

omit [Fintype Label] in
/-- The actual Bochner integral separates into its mass and first-moment terms. -/
theorem integral_reward (occupation : Label → Measure State)
    [∀ i, IsFiniteMeasure (occupation i)] (leverage fee : Label → ℝ)
    (variance : State → ℝ) (hvariance : ∀ i, Integrable variance (occupation i))
    (premium : ℝ) (i : Label) :
    (∫ x, reward leverage fee variance premium i x ∂occupation i) =
      (occupation i).real univ * (leverage i * premium - fee i) -
        leverage i ^ 2 / 2 * ∫ x, variance x ∂occupation i := by
  unfold reward
  rw [integral_sub (integrable_const _) ((hvariance i).const_mul _),
    integral_const, integral_const_mul]
  rfl

/-- Premium variation changes only the mass-weighted leverage term. -/
theorem gain_affine (occupation : Label → Measure State)
    [∀ i, IsFiniteMeasure (occupation i)] (leverage fee : Label → ℝ)
    (variance : State → ℝ) (hvariance : ∀ i, Integrable variance (occupation i))
    (cost switchRate nominal premium : ℝ) :
    gain occupation leverage fee variance cost switchRate premium =
      gain occupation leverage fee variance cost switchRate nominal +
        meanLeverage occupation leverage * (premium - nominal) := by
  have hterm : ∀ i,
      (∫ x, reward leverage fee variance premium i x ∂occupation i) =
      (∫ x, reward leverage fee variance nominal i x ∂occupation i) +
        ((occupation i).real univ * leverage i) * (premium - nominal) := by
    intro i
    rw [integral_reward occupation leverage fee variance hvariance premium i,
      integral_reward occupation leverage fee variance hvariance nominal i]
    ring
  unfold gain meanLeverage
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- Occupation normalization supplies the slope interval used in Premium. -/
theorem meanLeverage_mem_Icc (occupation : Label → Measure State)
    [∀ i, IsFiniteMeasure (occupation i)]
    (leverage : Label → ℝ) (lower upper : ℝ)
    (hmass : ∑ i, (occupation i).real univ = 1)
    (hlabels : ∀ i, lower ≤ leverage i ∧ leverage i ≤ upper) :
    meanLeverage occupation leverage ∈ Icc lower upper := by
  exact Premium.weighted_leverage_mem_Icc Finset.univ
    (fun i => (occupation i).real univ) leverage lower upper
    (fun _ _ => measureReal_nonneg) hmass (fun i _ => hlabels i)

/-- Nonnegative variance and switching costs give a policy-uniform reward bound. -/
theorem gain_le_reward_bound (occupation : Label → Measure State)
    [∀ i, IsFiniteMeasure (occupation i)] (leverage fee : Label → ℝ)
    (variance : State → ℝ) (hvariance : ∀ i, Integrable variance (occupation i))
    (hnonneg : ∀ i, ∀ᵐ x ∂occupation i, 0 ≤ variance x)
    (hmass : ∑ i, (occupation i).real univ = 1)
    {cost switchRate premium bound : ℝ} (hcost : 0 ≤ cost) (hrate : 0 ≤ switchRate)
    (hbound : ∀ i, leverage i * premium - fee i ≤ bound) :
    gain occupation leverage fee variance cost switchRate premium ≤ bound := by
  have hi : ∀ i, (∫ x, reward leverage fee variance premium i x ∂occupation i) ≤
      (occupation i).real univ * bound := by
    intro i
    rw [integral_reward occupation leverage fee variance hvariance premium i]
    have hmoment : 0 ≤ ∫ x, variance x ∂occupation i := integral_nonneg_of_ae (hnonneg i)
    have hquad : 0 ≤ leverage i ^ 2 / 2 := by positivity
    have hproduct := mul_nonneg hquad hmoment
    have hb := mul_le_mul_of_nonneg_left (hbound i)
      (measureReal_nonneg (μ := occupation i) (s := univ))
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.sum_mul, hmass, one_mul] at hsum
  unfold gain
  have hc := mul_nonneg hcost hrate
  linarith

/-- A finite explicit upper bound, independent of occupation and switching flows. -/
theorem gain_le_sum_abs_rewards (occupation : Label → Measure State)
    [∀ i, IsFiniteMeasure (occupation i)] (leverage fee : Label → ℝ)
    (variance : State → ℝ) (hvariance : ∀ i, Integrable variance (occupation i))
    (hnonneg : ∀ i, ∀ᵐ x ∂occupation i, 0 ≤ variance x)
    (hmass : ∑ i, (occupation i).real univ = 1)
    {cost switchRate premium : ℝ} (hcost : 0 ≤ cost) (hrate : 0 ≤ switchRate) :
    gain occupation leverage fee variance cost switchRate premium ≤
      ∑ i, |leverage i * premium - fee i| := by
  apply gain_le_reward_bound occupation leverage fee variance hvariance hnonneg hmass hcost hrate
  intro i
  exact (le_abs_self _).trans (Finset.single_le_sum
    (fun j _ => abs_nonneg (leverage j * premium - fee j)) (Finset.mem_univ i))

/-- An occupation objective is an instance of the existing affine-policy model. -/
theorem gain_eq_policyGain {Policy : Type*}
    (occupation : Policy → Label → Measure State)
    [∀ p i, IsFiniteMeasure (occupation p i)]
    (leverage fee : Label → ℝ) (variance : State → ℝ)
    (hvariance : ∀ p i, Integrable variance (occupation p i))
    (cost : ℝ) (switchRate : Policy → ℝ) (policy : Policy) (premium : ℝ) :
    gain (occupation policy) leverage fee variance cost (switchRate policy) premium =
      Premium.policyGain
        (fun p => gain (occupation p) leverage fee variance cost (switchRate p) 0)
        (fun p => meanLeverage (occupation p) leverage) policy premium := by
  simpa [Premium.policyGain] using gain_affine (occupation policy) leverage fee variance
    (hvariance policy) cost (switchRate policy) 0 premium

/-- The finite-value assumption of the envelope theorem follows for this objective. -/
theorem policyGain_bddAbove {Policy : Type*}
    (occupation : Policy → Label → Measure State)
    [∀ p i, IsFiniteMeasure (occupation p i)]
    (leverage fee : Label → ℝ) (variance : State → ℝ)
    (hvariance : ∀ p i, Integrable variance (occupation p i))
    (hnonneg : ∀ p i, ∀ᵐ x ∂occupation p i, 0 ≤ variance x)
    (hmass : ∀ p, ∑ i, (occupation p i).real univ = 1)
    {cost : ℝ} (switchRate : Policy → ℝ)
    (hcost : 0 ≤ cost) (hrate : ∀ p, 0 ≤ switchRate p) (premium : ℝ) :
    BddAbove (Set.range fun p => Premium.policyGain
      (fun p => gain (occupation p) leverage fee variance cost (switchRate p) 0)
      (fun p => meanLeverage (occupation p) leverage) p premium) := by
  refine ⟨∑ i, |leverage i * premium - fee i|, ?_⟩
  rintro _ ⟨policy, rfl⟩
  change Premium.policyGain _ _ policy premium ≤ _
  rw [← gain_eq_policyGain occupation leverage fee variance hvariance cost switchRate policy premium]
  exact gain_le_sum_abs_rewards (occupation policy) leverage fee variance
    (hvariance policy) (hnonneg policy) (hmass policy) hcost (hrate policy)

/-- Convexity of the supremum now follows from measure assumptions on the objective. -/
theorem occupation_envelope_convex {Policy : Type*} [Nonempty Policy]
    (occupation : Policy → Label → Measure State)
    [∀ p i, IsFiniteMeasure (occupation p i)]
    (leverage fee : Label → ℝ) (variance : State → ℝ)
    (hvariance : ∀ p i, Integrable variance (occupation p i))
    (hnonneg : ∀ p i, ∀ᵐ x ∂occupation p i, 0 ≤ variance x)
    (hmass : ∀ p, ∑ i, (occupation p i).real univ = 1)
    {cost : ℝ} (switchRate : Policy → ℝ)
    (hcost : 0 ≤ cost) (hrate : ∀ p, 0 ≤ switchRate p) :
    ConvexOn ℝ Set.univ (Premium.envelope
      (fun p => gain (occupation p) leverage fee variance cost (switchRate p) 0)
      (fun p => meanLeverage (occupation p) leverage)) := by
  apply Premium.envelope_convex
  exact policyGain_bddAbove occupation leverage fee variance hvariance hnonneg hmass
    switchRate hcost hrate

/-- The supremum of the actual integral objectives over the supplied class. -/
def value {Policy : Type*} (occupation : Policy → Label → Measure State)
    (leverage fee : Label → ℝ) (variance : State → ℝ)
    (cost : ℝ) (switchRate : Policy → ℝ) (premium : ℝ) : ℝ :=
  sSup (Set.range fun p => gain (occupation p) leverage fee variance cost (switchRate p) premium)

theorem value_eq_envelope {Policy : Type*}
    (occupation : Policy → Label → Measure State)
    [∀ p i, IsFiniteMeasure (occupation p i)]
    (leverage fee : Label → ℝ) (variance : State → ℝ)
    (hvariance : ∀ p i, Integrable variance (occupation p i))
    (cost : ℝ) (switchRate : Policy → ℝ) :
    value occupation leverage fee variance cost switchRate = Premium.envelope
      (fun p => gain (occupation p) leverage fee variance cost (switchRate p) 0)
      (fun p => meanLeverage (occupation p) leverage) := by
  funext premium
  unfold value Premium.envelope
  congr 1
  apply congrArg Set.range
  funext p
  exact gain_eq_policyGain occupation leverage fee variance hvariance cost switchRate p premium

theorem value_convex {Policy : Type*} [Nonempty Policy]
    (occupation : Policy → Label → Measure State)
    [∀ p i, IsFiniteMeasure (occupation p i)]
    (leverage fee : Label → ℝ) (variance : State → ℝ)
    (hvariance : ∀ p i, Integrable variance (occupation p i))
    (hnonneg : ∀ p i, ∀ᵐ x ∂occupation p i, 0 ≤ variance x)
    (hmass : ∀ p, ∑ i, (occupation p i).real univ = 1)
    {cost : ℝ} (switchRate : Policy → ℝ)
    (hcost : 0 ≤ cost) (hrate : ∀ p, 0 ≤ switchRate p) :
    ConvexOn ℝ Set.univ (value occupation leverage fee variance cost switchRate) := by
  rw [value_eq_envelope occupation leverage fee variance hvariance cost switchRate]
  exact occupation_envelope_convex occupation leverage fee variance hvariance hnonneg hmass
    switchRate hcost hrate

/-- An optimizer of the integral objective supplies the supporting slope
used by the endpoint and quadratic-regret theorems. -/
theorem optimal_isSupportingSlope {Policy : Type*}
    (occupation : Policy → Label → Measure State)
    [∀ p i, IsFiniteMeasure (occupation p i)]
    (leverage fee : Label → ℝ) (variance : State → ℝ)
    (hvariance : ∀ p i, Integrable variance (occupation p i))
    (hnonneg : ∀ p i, ∀ᵐ x ∂occupation p i, 0 ≤ variance x)
    (hmass : ∀ p, ∑ i, (occupation p i).real univ = 1)
    {cost : ℝ} (switchRate : Policy → ℝ)
    (hcost : 0 ≤ cost) (hrate : ∀ p, 0 ≤ switchRate p)
    (policy : Policy) (nominal : ℝ)
    (hoptimal : gain (occupation policy) leverage fee variance cost (switchRate policy) nominal =
      value occupation leverage fee variance cost switchRate nominal) :
    Premium.IsSupportingSlope (value occupation leverage fee variance cost switchRate)
      nominal (meanLeverage (occupation policy) leverage) := by
  rw [value_eq_envelope occupation leverage fee variance hvariance cost switchRate] at hoptimal ⊢
  rw [gain_eq_policyGain occupation leverage fee variance hvariance cost switchRate policy nominal]
    at hoptimal
  exact Premium.optimizer_isSupportingSlope _ _
    (policyGain_bddAbove occupation leverage fee variance hvariance hnonneg hmass
      switchRate hcost hrate) policy nominal hoptimal

theorem gain_gap_eq_regret {Policy : Type*}
    (occupation : Policy → Label → Measure State)
    [∀ p i, IsFiniteMeasure (occupation p i)]
    (leverage fee : Label → ℝ) (variance : State → ℝ)
    (hvariance : ∀ p i, Integrable variance (occupation p i))
    (cost : ℝ) (switchRate : Policy → ℝ) (policy : Policy) (nominal premium : ℝ) :
    value occupation leverage fee variance cost switchRate premium -
      gain (occupation policy) leverage fee variance cost (switchRate policy) premium =
    Premium.regret (value occupation leverage fee variance cost switchRate)
      (gain (occupation policy) leverage fee variance cost (switchRate policy) nominal)
      (meanLeverage (occupation policy) leverage) nominal premium := by
  rw [gain_affine (occupation policy) leverage fee variance (hvariance policy)
    cost (switchRate policy) nominal premium]
  unfold Premium.regret
  ring

end

end Switching.OccupationPremium
