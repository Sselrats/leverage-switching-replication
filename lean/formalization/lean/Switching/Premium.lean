import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic premium sensitivity

This file formalizes the affine-envelope, supporting-line, and regret-identity
parts of Theorem `thm:affine`, and Corollary `cor:endpoints`, in
`paper_switching_frequency_v5.5_supplement.tex`, Section S7. `OccupationPremium` derives this affine
model from integrals; `PremiumCurvature` proves the derivative-Lipschitz
quadratic remainder bound.

The policy class is an arbitrary nonempty type. A policy gain is *defined* by
an intercept and a premium slope. Its stochastic representation, invariance
of occupation/switching flows, and admissibility under the CIR model are not
asserted here. The envelope theorem explicitly requires pointwise boundedness
above; a separate lemma derives it from a bound at one nominal premium and
uniform slope bounds. The selected-subgradient theorem explicitly requires
nominal attainment.

Endpoint regret bounds allow a nominally suboptimal candidate and a nominal
premium anywhere on the real line, including outside the certified interval.
-/

namespace Switching.Premium

open Set
open scoped BigOperators

variable {Policy : Type*}

/-- The gain of a fixed policy, with its policy-dependent affine coefficients. -/
def policyGain (intercept slope : Policy → ℝ) (policy : Policy) (premium : ℝ) : ℝ :=
  intercept policy + slope policy * premium

/-- A real-valued supremum. Results about it require nonemptiness and boundedness. -/
noncomputable def envelope (intercept slope : Policy → ℝ) (premium : ℝ) : ℝ :=
  sSup (Set.range fun policy => policyGain intercept slope policy premium)

/-- Regret written using the deployed policy's gain at a nominal premium. -/
def regret (value : ℝ → ℝ) (nominalGain leverage nominalPremium premium : ℝ) : ℝ :=
  value premium - nominalGain - leverage * (premium - nominalPremium)

/-- The usual supporting-line characterization of a real convex subgradient. -/
def IsSupportingSlope (value : ℝ → ℝ) (nominalPremium leverage : ℝ) : Prop :=
  ∀ premium, value nominalPremium + leverage * (premium - nominalPremium) ≤ value premium

/-- The occupation-weight algebra behind the mean-leverage enclosure.
The nonnegative weights and their normalization are explicit hypotheses. -/
theorem weighted_leverage_mem_Icc {Label : Type*} (labels : Finset Label)
    (weight leverage : Label → ℝ) (lower upper : ℝ)
    (hweight : ∀ label ∈ labels, 0 ≤ weight label)
    (hmass : ∑ label ∈ labels, weight label = 1)
    (hlabels : ∀ label ∈ labels, lower ≤ leverage label ∧ leverage label ≤ upper) :
    (∑ label ∈ labels, weight label * leverage label) ∈ Icc lower upper := by
  constructor
  · calc
      lower = (∑ label ∈ labels, weight label) * lower := by rw [hmass, one_mul]
      _ = ∑ label ∈ labels, weight label * lower := by rw [Finset.sum_mul]
      _ ≤ ∑ label ∈ labels, weight label * leverage label := by
        apply Finset.sum_le_sum
        intro label hlabel
        exact mul_le_mul_of_nonneg_left (hlabels label hlabel).1 (hweight label hlabel)
  · calc
      (∑ label ∈ labels, weight label * leverage label) ≤
          ∑ label ∈ labels, weight label * upper := by
        apply Finset.sum_le_sum
        intro label hlabel
        exact mul_le_mul_of_nonneg_left (hlabels label hlabel).2 (hweight label hlabel)
      _ = (∑ label ∈ labels, weight label) * upper := by rw [Finset.sum_mul]
      _ = upper := by rw [hmass, one_mul]

theorem policyGain_at_nominal (intercept slope : Policy → ℝ)
    (policy : Policy) (nominalPremium premium : ℝ) :
    policyGain intercept slope policy premium =
      policyGain intercept slope policy nominalPremium +
        slope policy * (premium - nominalPremium) := by
  unfold policyGain
  ring

theorem policyGain_convexCombination (intercept slope : Policy → ℝ)
    (policy : Policy) (x y a b : ℝ) (hab : a + b = 1) :
    policyGain intercept slope policy (a * x + b * y) =
      a * policyGain intercept slope policy x + b * policyGain intercept slope policy y := by
  unfold policyGain
  nlinarith [congrArg (fun t : ℝ => t * intercept policy) hab]

theorem policyGain_le_envelope (intercept slope : Policy → ℝ)
    (premium : ℝ)
    (hbounded : BddAbove (Set.range fun policy => policyGain intercept slope policy premium))
    (policy : Policy) :
    policyGain intercept slope policy premium ≤ envelope intercept slope premium := by
  exact le_csSup hbounded (Set.mem_range_self policy)

/-- The two endpoint products enclose multiplication by any slope in the interval.
No sign restriction is imposed on the premium increment. -/
theorem min_mul_le_mul {lower leverage upper : ℝ}
    (hlower : lower ≤ leverage) (hupper : leverage ≤ upper) (delta : ℝ) :
    min (lower * delta) (upper * delta) ≤ leverage * delta := by
  by_cases hdelta : 0 ≤ delta
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hlower hdelta)
  · exact (min_le_right _ _).trans
      (mul_le_mul_of_nonpos_right hupper (le_of_not_ge hdelta))

theorem mul_le_max_mul {lower leverage upper : ℝ}
    (hlower : lower ≤ leverage) (hupper : leverage ≤ upper) (delta : ℝ) :
    leverage * delta ≤ max (lower * delta) (upper * delta) := by
  by_cases hdelta : 0 ≤ delta
  · exact (mul_le_mul_of_nonneg_right hupper hdelta).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right hlower (le_of_not_ge hdelta)).trans
      (le_max_left _ _)

/-- A common finite upper bound at one premium, together with bounded slopes,
implies a finite upper bound at every premium. -/
theorem envelope_bddAbove_of_nominal (intercept slope : Policy → ℝ)
    (nominalPremium nominalUpper lowerSlope upperSlope : ℝ)
    (hnominal : ∀ policy, policyGain intercept slope policy nominalPremium ≤ nominalUpper)
    (hslopes : ∀ policy, lowerSlope ≤ slope policy ∧ slope policy ≤ upperSlope)
    (premium : ℝ) :
    BddAbove (Set.range fun policy => policyGain intercept slope policy premium) := by
  refine ⟨nominalUpper + max (lowerSlope * (premium - nominalPremium))
    (upperSlope * (premium - nominalPremium)), ?_⟩
  rintro _ ⟨policy, rfl⟩
  change policyGain intercept slope policy premium ≤ _
  rw [policyGain_at_nominal intercept slope policy nominalPremium premium]
  exact add_le_add (hnominal policy)
    (mul_le_max_mul (hslopes policy).1 (hslopes policy).2 _)

/-- The finite real supremum over the common policy class is convex.
Attainment is not required for this result. -/
theorem envelope_convex [Nonempty Policy] (intercept slope : Policy → ℝ)
    (hbounded : ∀ premium,
      BddAbove (Set.range fun policy => policyGain intercept slope policy premium)) :
    ConvexOn ℝ Set.univ (envelope intercept slope) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change envelope intercept slope (a * x + b * y) ≤
    a * envelope intercept slope x + b * envelope intercept slope y
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨policy, rfl⟩
  change policyGain intercept slope policy (a * x + b * y) ≤ _
  rw [policyGain_convexCombination intercept slope policy x y a b hab]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (policyGain_le_envelope intercept slope x (hbounded x) policy) ha)
    (mul_le_mul_of_nonneg_left
      (policyGain_le_envelope intercept slope y (hbounded y) policy) hb)

/-- An attained nominal optimizer supplies a global supporting line. -/
theorem optimizer_isSupportingSlope (intercept slope : Policy → ℝ)
    (hbounded : ∀ premium,
      BddAbove (Set.range fun policy => policyGain intercept slope policy premium))
    (policy : Policy) (nominalPremium : ℝ)
    (hoptimal : policyGain intercept slope policy nominalPremium =
      envelope intercept slope nominalPremium) :
    IsSupportingSlope (envelope intercept slope) nominalPremium (slope policy) := by
  intro premium
  rw [← hoptimal, ← policyGain_at_nominal]
  exact policyGain_le_envelope intercept slope premium (hbounded premium) policy

theorem regret_eq_policyGap (value : ℝ → ℝ) (intercept slope : Policy → ℝ)
    (policy : Policy) (nominalPremium premium : ℝ) :
    regret value (policyGain intercept slope policy nominalPremium)
      (slope policy) nominalPremium premium =
        value premium - policyGain intercept slope policy premium := by
  rw [policyGain_at_nominal intercept slope policy nominalPremium premium]
  unfold regret
  ring

/-- The nominal gap is retained for a candidate that is not a nominal optimizer. -/
theorem regret_eq_nominalGap_add_remainder (value : ℝ → ℝ)
    (nominalGain leverage nominalPremium premium : ℝ) :
    regret value nominalGain leverage nominalPremium premium =
      (value nominalPremium - nominalGain) +
        (value premium - value nominalPremium - leverage * (premium - nominalPremium)) := by
  unfold regret
  ring

/-- At an attained nominal optimum, regret is exactly the selected Bregman remainder. -/
theorem optimizer_regret_bregman (value : ℝ → ℝ)
    (nominalGain leverage nominalPremium premium : ℝ)
    (hoptimal : nominalGain = value nominalPremium) :
    regret value nominalGain leverage nominalPremium premium =
      value premium - value nominalPremium - leverage * (premium - nominalPremium) := by
  simp [regret, hoptimal]

theorem regret_nonneg_of_support (value : ℝ → ℝ)
    (nominalPremium leverage : ℝ)
    (hsupport : IsSupportingSlope value nominalPremium leverage) (premium : ℝ) :
    0 ≤ regret value (value nominalPremium) leverage nominalPremium premium := by
  have h := hsupport premium
  unfold regret
  linarith

theorem policy_regret_nonneg (intercept slope : Policy → ℝ)
    (hbounded : ∀ premium,
      BddAbove (Set.range fun policy => policyGain intercept slope policy premium))
    (policy : Policy) (nominalPremium premium : ℝ) :
    0 ≤ regret (envelope intercept slope)
      (policyGain intercept slope policy nominalPremium) (slope policy)
      nominalPremium premium := by
  rw [regret_eq_policyGap]
  exact sub_nonneg.mpr (policyGain_le_envelope intercept slope premium (hbounded premium) policy)

/-- Subtracting the deployed affine gain preserves convexity on the same domain. -/
theorem regret_convex {domain : Set ℝ} {value : ℝ → ℝ}
    (hconvex : ConvexOn ℝ domain value) (nominalGain leverage nominalPremium : ℝ) :
    ConvexOn ℝ domain (regret value nominalGain leverage nominalPremium) := by
  refine ⟨hconvex.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hconvex.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold regret
  nlinarith [congrArg (fun t : ℝ => t * nominalGain) hab,
    congrArg (fun t : ℝ => t * (leverage * nominalPremium)) hab]

/-- A convex real function on a nonempty closed interval is bounded by its endpoint maximum. -/
theorem convex_le_endpoint_max {value : ℝ → ℝ} {lower upper : ℝ}
    (hinterval : lower ≤ upper) (hconvex : ConvexOn ℝ (Icc lower upper) value)
    {premium : ℝ} (hpremium : premium ∈ Icc lower upper) :
    value premium ≤ max (value lower) (value upper) := by
  rcases lt_or_eq_of_le hinterval with hstrict | rfl
  · let a := (upper - premium) / (upper - lower)
    let b := (premium - lower) / (upper - lower)
    have hden : 0 < upper - lower := sub_pos.mpr hstrict
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hpremium.2) hden.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hpremium.1) hden.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [ne_of_gt hden]
      ring
    have hcombination : a * lower + b * upper = premium := by
      dsimp [a, b]
      field_simp [ne_of_gt hden]
      ring
    have h := hconvex.2 (show lower ∈ Icc lower upper from ⟨le_rfl, hinterval⟩)
      (show upper ∈ Icc lower upper from ⟨hinterval, le_rfl⟩) ha hb hab
    simp only [smul_eq_mul] at h
    rw [hcombination] at h
    calc
      value premium ≤ a * value lower + b * value upper := h
      _ ≤ a * max (value lower) (value upper) + b * max (value lower) (value upper) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max (value lower) (value upper) := by rw [← add_mul, hab, one_mul]
  · have heq : premium = lower := le_antisymm hpremium.2 hpremium.1
    simp [heq]

/-- The endpoint maximum is attained, so the bound gives the exact supremum. -/
theorem convex_sSup_interval_eq_max {value : ℝ → ℝ} {lower upper : ℝ}
    (hinterval : lower ≤ upper) (hconvex : ConvexOn ℝ (Icc lower upper) value) :
    sSup (value '' Icc lower upper) = max (value lower) (value upper) := by
  have hlower : lower ∈ Icc lower upper := ⟨le_rfl, hinterval⟩
  have hupper : upper ∈ Icc lower upper := ⟨hinterval, le_rfl⟩
  have hnonempty : (value '' Icc lower upper).Nonempty :=
    ⟨value lower, mem_image_of_mem value hlower⟩
  have hbound : ∀ y ∈ value '' Icc lower upper, y ≤ max (value lower) (value upper) := by
    rintro _ ⟨premium, hpremium, rfl⟩
    exact convex_le_endpoint_max hinterval hconvex hpremium
  have hbounded : BddAbove (value '' Icc lower upper) := ⟨_, hbound⟩
  apply le_antisymm
  · exact csSup_le hnonempty hbound
  · exact max_le (le_csSup hbounded (mem_image_of_mem value hlower))
      (le_csSup hbounded (mem_image_of_mem value hupper))

/-- Corollary `cor:endpoints`: the worst regret equals the endpoint maximum.
The nominal premium is not assumed to lie in the interval. -/
theorem regret_sSup_interval_eq_max {value : ℝ → ℝ} {lower upper : ℝ}
    (hinterval : lower ≤ upper) (hconvex : ConvexOn ℝ (Icc lower upper) value)
    (nominalGain leverage nominalPremium : ℝ) :
    sSup (regret value nominalGain leverage nominalPremium '' Icc lower upper) =
      max (value lower - nominalGain - leverage * (lower - nominalPremium))
        (value upper - nominalGain - leverage * (upper - nominalPremium)) := by
  exact convex_sSup_interval_eq_max hinterval
    (regret_convex hconvex nominalGain leverage nominalPremium)

/-- A single endpoint bound with uncertain gain and slope. -/
theorem regret_le_enclosure {value : ℝ → ℝ}
    {nominalGain leverage nominalPremium premium endpointUpper nominalLower lowerSlope upperSlope : ℝ}
    (hvalue : value premium ≤ endpointUpper) (hnominal : nominalLower ≤ nominalGain)
    (hlower : lowerSlope ≤ leverage) (hupper : leverage ≤ upperSlope) :
    regret value nominalGain leverage nominalPremium premium ≤
      endpointUpper - nominalLower -
        min (lowerSlope * (premium - nominalPremium)) (upperSlope * (premium - nominalPremium)) := by
  have hslope := min_mul_le_mul hlower hupper (premium - nominalPremium)
  unfold regret
  linarith

/-- The general robust certificate, including nominal premiums outside the interval. -/
theorem regret_sSup_le_endpoint_enclosures {value : ℝ → ℝ} {lower upper : ℝ}
    (hinterval : lower ≤ upper) (hconvex : ConvexOn ℝ (Icc lower upper) value)
    {nominalGain leverage nominalPremium lowerValueUpper upperValueUpper nominalLower lowerSlope upperSlope : ℝ}
    (hvalueLower : value lower ≤ lowerValueUpper)
    (hvalueUpper : value upper ≤ upperValueUpper)
    (hnominal : nominalLower ≤ nominalGain)
    (hlower : lowerSlope ≤ leverage) (hupper : leverage ≤ upperSlope) :
    sSup (regret value nominalGain leverage nominalPremium '' Icc lower upper) ≤
      max (lowerValueUpper - nominalLower -
        min (lowerSlope * (lower - nominalPremium)) (upperSlope * (lower - nominalPremium)))
        (upperValueUpper - nominalLower -
        min (lowerSlope * (upper - nominalPremium)) (upperSlope * (upper - nominalPremium))) := by
  rw [regret_sSup_interval_eq_max hinterval hconvex]
  exact max_le_max (regret_le_enclosure hvalueLower hnominal hlower hupper)
    (regret_le_enclosure hvalueUpper hnominal hlower hupper)

/-- The specialized robust certificate when the nominal premium is in the interval. -/
theorem regret_sSup_le_endpoint_enclosures_of_nominal_mem {value : ℝ → ℝ} {lower upper : ℝ}
    (hinterval : lower ≤ upper) (hconvex : ConvexOn ℝ (Icc lower upper) value)
    {nominalGain leverage nominalPremium lowerValueUpper upperValueUpper nominalLower lowerSlope upperSlope : ℝ}
    (hpremium : nominalPremium ∈ Icc lower upper)
    (hvalueLower : value lower ≤ lowerValueUpper)
    (hvalueUpper : value upper ≤ upperValueUpper)
    (hnominal : nominalLower ≤ nominalGain)
    (hlower : lowerSlope ≤ leverage) (hupper : leverage ≤ upperSlope) :
    sSup (regret value nominalGain leverage nominalPremium '' Icc lower upper) ≤
      max (lowerValueUpper - nominalLower + upperSlope * (nominalPremium - lower))
        (upperValueUpper - nominalLower - lowerSlope * (upper - nominalPremium)) := by
  have hslopes : lowerSlope ≤ upperSlope := hlower.trans hupper
  have hleft := mul_le_mul_of_nonpos_right hslopes (sub_nonpos.mpr hpremium.1)
  have hright := mul_le_mul_of_nonneg_right hslopes (sub_nonneg.mpr hpremium.2)
  have h := regret_sSup_le_endpoint_enclosures hinterval hconvex
    (nominalPremium := nominalPremium) hvalueLower hvalueUpper hnominal hlower hupper
  rw [min_eq_right hleft, min_eq_left hright] at h
  have hrearrange : lowerValueUpper - nominalLower - upperSlope * (lower - nominalPremium) =
      lowerValueUpper - nominalLower + upperSlope * (nominalPremium - lower) := by ring
  rw [hrearrange] at h
  exact h

end Switching.Premium
