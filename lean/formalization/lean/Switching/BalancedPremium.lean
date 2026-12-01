import Switching.BalancedOccupation
import Switching.GammaOccupation

/-!
# Premium sensitivity of the original balanced measure problem

The policy index in this file is the subtype of actual finite occupation and
switching vectors satisfying normalized compact-test balance. Its definition
contains no premium, leverage, fee, or switching cost. The Gamma marginal is
derived from balance, not supplied as an extra admissibility assumption.

For nonnegative switching cost, the actual integral supremum is finite and
convex for every real premium. An attained nominal optimizing vector supplies
a supporting slope. Endpoint regret bounds also apply to nonoptimal vectors.
Leverages and fees may be arbitrary real numbers; slope enclosures explicitly
require the corresponding labelwise bounds. These are results about the
measure problem, without an identification with stochastic policy values.
-/

noncomputable section
namespace Switching.BalancedPremium
open MeasureTheory Set
open scoped BigOperators

/-- A premium-independent class of actual normalized balanced measure vectors. -/
abbrev Policy (F : ℝ) (N : ℕ) :=
  {v : (Fin (N + 1) → Measure ℝ) ×
      (OccupationGap.Edge (Fin (N + 1)) → Measure ℝ) //
    BalancedOccupation.Feasible F v.1 v.2}

variable {F : ℝ} {N : ℕ}

def occupation (p : Policy F N) : Fin (N + 1) → Measure ℝ := p.val.1

def switching (p : Policy F N) : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ := p.val.2

instance occupation_finite (p : Policy F N) (i : Fin (N + 1)) :
    IsFiniteMeasure (occupation p i) := p.property.occupation_finite i

instance switching_finite (p : Policy F N) (e : OccupationGap.Edge (Fin (N + 1))) :
    IsFiniteMeasure (switching p e) := p.property.switching_finite e

def switchRate (p : Policy F N) : ℝ := ∑ e, (switching p e).real univ

def meanLeverage (p : Policy F N) (leverage : Fin (N + 1) → ℝ) : ℝ :=
  OccupationPremium.meanLeverage (occupation p) leverage

/-- The objective is the actual occupation integral minus switching mass cost. -/
def gain (leverage fee : Fin (N + 1) → ℝ) (cost : ℝ) (p : Policy F N)
    (premium : ℝ) : ℝ :=
  OccupationGap.objective (occupation p) (switching p)
    (OccupationPremium.reward leverage fee id premium) cost

def value (F : ℝ) (N : ℕ) (leverage fee : Fin (N + 1) → ℝ) (cost premium : ℝ) : ℝ :=
  sSup (Set.range fun p : Policy F N => gain leverage fee cost p premium)

/-- The actual zero-switch anchor vector witnesses nonemptiness. -/
def anchor (N : ℕ) (hF : 1 < F) : Policy F N :=
  ⟨(StationaryAnchor.occupation N F, StationaryAnchor.switching N),
    BalancedOccupation.anchor_feasible N hF⟩

theorem policy_nonempty (N : ℕ) (hF : 1 < F) : Nonempty (Policy F N) := ⟨anchor N hF⟩

theorem marginal (hF : 1 < F) (p : Policy F N) :
    ∑ i, occupation p i = GammaMeasure.law F := p.property.marginal hF

theorem switchRate_nonneg (p : Policy F N) : 0 ≤ switchRate p :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

theorem reward_integrable (hF : 1 < F) (p : Policy F N)
    (leverage fee : Fin (N + 1) → ℝ) (premium : ℝ) (i : Fin (N + 1)) :
    Integrable (OccupationPremium.reward leverage fee id premium i) (occupation p i) :=
  GammaOccupation.reward_integrable hF (occupation p) (marginal hF p) leverage fee premium i

theorem gain_eq_occupationGain (leverage fee : Fin (N + 1) → ℝ) (cost : ℝ)
    (p : Policy F N) (premium : ℝ) :
    gain leverage fee cost p premium =
      OccupationPremium.gain (occupation p) leverage fee id cost (switchRate p) premium := rfl

theorem value_eq_occupationValue (leverage fee : Fin (N + 1) → ℝ) (cost : ℝ) :
    value F N leverage fee cost =
      OccupationPremium.value (occupation (F := F) (N := N)) leverage fee id cost switchRate := rfl

/-- The subtype supremum ranges over exactly the original feasible vectors. -/
theorem gain_range_eq_objectives (leverage fee : Fin (N + 1) → ℝ) (cost premium : ℝ) :
    Set.range (fun p : Policy F N => gain leverage fee cost p premium) =
      {g | ∃ m n, BalancedOccupation.Feasible F m n ∧
        OccupationGap.objective m n
          (OccupationPremium.reward leverage fee id premium) cost = g} := by
  ext g
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨occupation p, switching p, p.property, rfl⟩
  · rintro ⟨m, n, hf, rfl⟩
    exact ⟨⟨(m, n), hf⟩, rfl⟩

theorem gain_affine (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ) (cost : ℝ)
    (p : Policy F N) (nominal premium : ℝ) :
    gain leverage fee cost p premium = gain leverage fee cost p nominal +
      meanLeverage p leverage * (premium - nominal) :=
  GammaOccupation.gain_affine hF (occupation p) (marginal hF p)
    leverage fee cost (switchRate p) nominal premium

theorem meanLeverage_mem_Icc (hF : 1 < F) (p : Policy F N)
    (leverage : Fin (N + 1) → ℝ) (lower upper : ℝ)
    (hlabels : ∀ i, lower ≤ leverage i ∧ leverage i ≤ upper) :
    meanLeverage p leverage ∈ Icc lower upper :=
  GammaOccupation.meanLeverage_mem_Icc hF (occupation p) (marginal hF p)
    leverage lower upper hlabels

theorem gain_le_reward_bound (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost premium bound : ℝ} (hcost : 0 ≤ cost)
    (hbound : ∀ i, leverage i * premium - fee i ≤ bound) (p : Policy F N) :
    gain leverage fee cost p premium ≤ bound :=
  GammaOccupation.gain_le_reward_bound hF (occupation p) (marginal hF p)
    leverage fee hcost (switchRate_nonneg p) hbound

theorem gain_le_sum_abs_rewards (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost : ℝ} (hcost : 0 ≤ cost) (p : Policy F N) (premium : ℝ) :
    gain leverage fee cost p premium ≤ ∑ i, |leverage i * premium - fee i| :=
  GammaOccupation.gain_le_sum_abs_rewards hF (occupation p) (marginal hF p)
    leverage fee hcost (switchRate_nonneg p)

theorem gain_range_bddAbove (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost : ℝ} (hcost : 0 ≤ cost) (premium : ℝ) :
    BddAbove (Set.range fun p : Policy F N => gain leverage fee cost p premium) := by
  refine ⟨∑ i, |leverage i * premium - fee i|, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact gain_le_sum_abs_rewards hF leverage fee hcost p premium

theorem gain_le_value (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost : ℝ} (hcost : 0 ≤ cost) (p : Policy F N) (premium : ℝ) :
    gain leverage fee cost p premium ≤ value F N leverage fee cost premium :=
  le_csSup (gain_range_bddAbove hF leverage fee hcost premium) (Set.mem_range_self p)

theorem value_le_sum_abs_rewards (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost : ℝ} (hcost : 0 ≤ cost) (premium : ℝ) :
    value F N leverage fee cost premium ≤ ∑ i, |leverage i * premium - fee i| := by
  have : Nonempty (Policy F N) := policy_nonempty N hF
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p, rfl⟩
  exact gain_le_sum_abs_rewards hF leverage fee hcost p premium

theorem anchor_gain (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    (cost premium : ℝ) :
    gain leverage fee cost (anchor N hF) premium =
      leverage 0 * premium - fee 0 - leverage 0 ^ 2 / 2 := by
  unfold gain OccupationGap.objective occupation switching anchor
  simp only [StationaryAnchor.switching, measureReal_zero_apply,
    Finset.sum_const_zero, mul_zero, sub_zero]
  have heq : ∀ i : Fin (N + 1),
      (∫ x, OccupationPremium.reward leverage fee id premium i x
        ∂StationaryAnchor.occupation N F i) =
        if i = 0 then leverage 0 * premium - fee 0 - leverage 0 ^ 2 / 2 else 0 := by
    intro i
    by_cases hi : i = 0
    · subst i
      simpa only [StationaryAnchor.occupation, ite_true] using
        GammaOccupation.integral_reward_law hF leverage fee premium (0 : Fin (N + 1))
    · simp only [StationaryAnchor.occupation, hi, ite_false, integral_zero_measure]
  simp only [heq]
  simp

/-- Both sides are explicit finite real numbers, with no attainment premise. -/
theorem value_bounds (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost : ℝ} (hcost : 0 ≤ cost) (premium : ℝ) :
    leverage 0 * premium - fee 0 - leverage 0 ^ 2 / 2 ≤ value F N leverage fee cost premium ∧
      value F N leverage fee cost premium ≤ ∑ i, |leverage i * premium - fee i| := by
  refine ⟨?_, value_le_sum_abs_rewards hF leverage fee hcost premium⟩
  rw [← anchor_gain hF leverage fee cost premium]
  exact gain_le_value hF leverage fee hcost (anchor N hF) premium

/-- Convexity is for the actual original compact-balanced measure class. -/
theorem value_convex (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost : ℝ} (hcost : 0 ≤ cost) : ConvexOn ℝ univ (value F N leverage fee cost) := by
  have : Nonempty (Policy F N) := policy_nonempty N hF
  rw [value_eq_occupationValue]
  exact GammaOccupation.value_convex hF occupation (marginal hF)
    leverage fee switchRate hcost switchRate_nonneg

theorem optimizer_isSupportingSlope (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost : ℝ} (hcost : 0 ≤ cost) (p : Policy F N) (nominal : ℝ)
    (hoptimal : gain leverage fee cost p nominal = value F N leverage fee cost nominal) :
    Premium.IsSupportingSlope (value F N leverage fee cost) nominal (meanLeverage p leverage) := by
  intro premium
  rw [← hoptimal, ← gain_affine hF leverage fee cost p nominal premium]
  exact gain_le_value hF leverage fee hcost p premium

/-- Deployment regret compares the actual supremum with the same fixed vector. -/
def regret (leverage fee : Fin (N + 1) → ℝ) (cost : ℝ) (p : Policy F N)
    (premium : ℝ) : ℝ := value F N leverage fee cost premium - gain leverage fee cost p premium

theorem regret_eq (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    (cost : ℝ) (p : Policy F N) (nominal : ℝ) :
    regret leverage fee cost p = Premium.regret (value F N leverage fee cost)
      (gain leverage fee cost p nominal) (meanLeverage p leverage) nominal := by
  funext premium
  unfold regret Premium.regret
  rw [gain_affine hF leverage fee cost p nominal premium]
  ring

theorem regret_nonneg (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost : ℝ} (hcost : 0 ≤ cost) (p : Policy F N) (premium : ℝ) :
    0 ≤ regret leverage fee cost p premium :=
  sub_nonneg.mpr (gain_le_value hF leverage fee hcost p premium)

theorem regret_convex (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost : ℝ} (hcost : 0 ≤ cost) (p : Policy F N) :
    ConvexOn ℝ univ (regret leverage fee cost p) := by
  rw [regret_eq hF leverage fee cost p 0]
  exact Premium.regret_convex (value_convex hF leverage fee hcost) _ _ _

theorem regret_sSup_interval_eq_max (hF : 1 < F) (leverage fee : Fin (N + 1) → ℝ)
    {cost : ℝ} (hcost : 0 ≤ cost) (p : Policy F N)
    {lower upper : ℝ} (hinterval : lower ≤ upper) :
    sSup (regret leverage fee cost p '' Icc lower upper) =
      max (regret leverage fee cost p lower) (regret leverage fee cost p upper) :=
  Premium.convex_sSup_interval_eq_max hinterval
    ((regret_convex hF leverage fee hcost p).subset (subset_univ _) (convex_Icc _ _))

/-- The nominal premium can lie outside the certified interval and the fixed
vector need not be optimal. Labelwise leverage bounds suffice for the slope. -/
theorem regret_sSup_le_endpoint_enclosures (hF : 1 < F)
    (leverage fee : Fin (N + 1) → ℝ) {cost : ℝ} (hcost : 0 ≤ cost) (p : Policy F N)
    {lower upper nominal lowerValueUpper upperValueUpper nominalLower lowerSlope upperSlope : ℝ}
    (hinterval : lower ≤ upper)
    (hvalueLower : value F N leverage fee cost lower ≤ lowerValueUpper)
    (hvalueUpper : value F N leverage fee cost upper ≤ upperValueUpper)
    (hnominal : nominalLower ≤ gain leverage fee cost p nominal)
    (hlabels : ∀ i, lowerSlope ≤ leverage i ∧ leverage i ≤ upperSlope) :
    sSup (regret leverage fee cost p '' Icc lower upper) ≤
      max (lowerValueUpper - nominalLower -
        min (lowerSlope * (lower - nominal)) (upperSlope * (lower - nominal)))
        (upperValueUpper - nominalLower -
        min (lowerSlope * (upper - nominal)) (upperSlope * (upper - nominal))) := by
  rw [regret_eq hF leverage fee cost p nominal]
  have hs := meanLeverage_mem_Icc hF p leverage lowerSlope upperSlope hlabels
  exact Premium.regret_sSup_le_endpoint_enclosures hinterval
    ((value_convex hF leverage fee hcost).subset (subset_univ _) (convex_Icc _ _))
    hvalueLower hvalueUpper hnominal hs.1 hs.2

end Switching.BalancedPremium
end
