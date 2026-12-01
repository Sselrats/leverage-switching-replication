import ItoPort.FiniteContactTest
import ItoPort.CanonicalLeastMiddle
import ItoPort.CanonicalEntranceExtension

/-!
# Actual canonical contact functions for the finite contact test

The two functions are the actual least middle continuation plus the fee minus
the respective canonical outer bias. Their interior derivatives are obtained
from the canonical flux equation and the genuine outer Poisson slopes. The continuous entrance extension supplies the closed interval endpoint when
`gamma = 0`. No contact-function continuity or derivative formula is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CanonicalContactFunctions
open Switching Set Filter
open scoped Topology

/-- Index zero is the lower outer label and index one the upper outer label. -/
def outer (F eta cost r j : ℝ) : Fin 2 → ℝ → ℝ :=
  ![CanonicalObstacleShape.lower F eta cost r j, CanonicalObstacleShape.upper F eta cost r j]

variable {F eta cost r i j : ℝ} {hF : 1 < F}
  (W : CanonicalLeastMiddle.Specification hF eta cost r i j)

/-- The literal positive-state contact expression, before entrance extension. -/
def positiveContact (_W : CanonicalLeastMiddle.Specification hF eta cost r i j) (s : Fin 2) (x : ℝ) : ℝ :=
  CanonicalMiddleRegularity.middle hF eta cost r i j x + cost - outer F eta cost r j s x

private theorem middle_hasDerivAt {x : ℝ} (hx : x ∈ Ioo W.gamma W.beta) :
    HasDerivAt (CanonicalMiddleRegularity.middle hF eta cost r i j)
      (((PairPremiumRegularity.value F cost r j eta - PairCost.meanReward eta i) *
        GreenPoisson.cumulative F x - i ^ 2 * GreenPoisson.flux F x / 2 - W.k) /
        GreenPoisson.flux F x) x := by
  have hx0 : 0 < x := W.gamma_nonneg.trans_lt hx.1
  have hd := ((W.certificate.first).contDiffAt (isOpen_Ioi.mem_nhds hx0)).differentiableAt one_ne_zero
  have he : deriv (CanonicalMiddleRegularity.middle hF eta cost r i j) x =
      ((PairPremiumRegularity.value F cost r j eta - PairCost.meanReward eta i) *
        GreenPoisson.cumulative F x - i ^ 2 * GreenPoisson.flux F x / 2 - W.k) /
        GreenPoisson.flux F x := by
    apply (eq_div_iff (GreenPoisson.flux_pos hF hx0).ne').mpr
    simpa only [mul_comm] using W.interior_flux x hx.1 hx.2
  have hd' := hd.hasDerivAt
  rwa [he] at hd'

private theorem numerator_sub_entrance {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta g i j k : ℝ) :
    ((g - PairCost.meanReward eta i) * GreenPoisson.cumulative F x -
        i ^ 2 * GreenPoisson.flux F x / 2 - k) / GreenPoisson.flux F x -
      ActivePairBias.entranceSlope F eta j g x =
        (FiniteContactTest.K F eta i j x - k) / GreenPoisson.flux F x := by
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  have ht := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at ht
  rw [ActivePairBias.entranceSlope, ← ht]
  unfold FiniteContactTest.K PairArea.curve PairCost.pairCurve PairCost.meanReward
  change _ = ((eta * i - i ^ 2 / 2 + (j-i) *
    ((eta - (i+j)/2) * GreenPoisson.cumulative F x +
      (i+j)/2 * GreenPoisson.flux F x)) - (eta*i-i^2/2) - k) / GreenPoisson.flux F x
  field_simp
  ring

private theorem numerator_sub_tail {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta g r i k : ℝ) :
    ((g - PairCost.meanReward eta i) * GreenPoisson.cumulative F x -
        i ^ 2 * GreenPoisson.flux F x / 2 - k) / GreenPoisson.flux F x -
      ActivePairBias.tailSlope F eta r g x =
        (g - k - PairArea.curve F eta r i x) / GreenPoisson.flux F x := by
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  unfold ActivePairBias.tailSlope GreenPoisson.downwardDensity
    PairArea.curve PairCost.pairCurve PairCost.meanReward
  change _ = (g-k-(eta*r-r^2/2+(i-r)*
    ((eta-(r+i)/2)*GreenPoisson.cumulative F x+(r+i)/2*GreenPoisson.flux F x))) /
      GreenPoisson.flux F x
  field_simp
  ring

include hF in
theorem outer_continuous (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (s : Fin 2) :
    Continuous (outer F eta cost r j s) := by
  obtain ⟨ha, hap, hpb, hra, hrb, _⟩ := PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  fin_cases s
  · exact (ActivePairBias.lowerBias_C1 hF ha hra cost).continuous
  · exact (ActivePairBias.upperBias_C1 hF (ha.trans (hap.trans hpb)) hrb).continuous

include hF in
/-- The genuine outer pair already satisfies its common strip globally. -/
theorem outer_difference_bound (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (x : ℝ) :
    |outer F eta cost r j 1 x - outer F eta cost r j 0 x| ≤ cost := by
  obtain ⟨ha, hap, hpb, hra, hrb, harea⟩ := PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  exact ActivePairBias.difference_abs_le_of_area hF hactive.1 hrj (by linarith)
    ha hap hpb hra hrb harea x

/-- Actual positive-state contact functions have exactly the two derivative
forms used by the eight-state test. The switch points may be endpoints. -/
theorem positiveContact_derivative_disjunction (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (s : Fin 2) (x : ℝ)
    (hx : x ∈ Ioo W.gamma W.beta) :
    HasDerivAt (positiveContact W s)
      ((FiniteContactTest.K F eta i j x - W.k) / GreenPoisson.flux F x) x ∨
    HasDerivAt (positiveContact W s)
      ((PairPremiumRegularity.value F cost r j eta - W.k - PairArea.curve F eta r i x) /
        GreenPoisson.flux F x) x := by
  have hx0 : 0 < x := W.gamma_nonneg.trans_lt hx.1
  obtain ⟨ha, hap, hpb, hra, hrb, _⟩ := PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  have hm := (middle_hasDerivAt W hx).add_const cost
  fin_cases s
  · have hd := hm.sub (ActivePairBias.lowerBias_hasDerivAt hF ha hra cost x)
    by_cases hxa : x ≤ PairPremiumRegularity.lower F cost r j eta
    · left
      convert hd using 1
      · rfl
      · rw [ActivePairBias.slope, ite_eq_left hxa, numerator_sub_entrance hF hx0]
    · right
      convert hd using 1
      · rfl
      · rw [ActivePairBias.slope, ite_eq_right hxa, numerator_sub_tail hF hx0]
  · have hd := hm.sub (ActivePairBias.upperBias_hasDerivAt hF (ha.trans (hap.trans hpb)) hrb x)
    by_cases hxb : x ≤ PairPremiumRegularity.upper F cost r j eta
    · left
      convert hd using 1
      · rfl
      · rw [ActivePairBias.slope, ite_eq_left hxb, numerator_sub_entrance hF hx0]
    · right
      convert hd using 1
      · rfl
      · rw [ActivePairBias.slope, ite_eq_right hxb, numerator_sub_tail hF hx0]

/-- Majorization itself gives nonnegative contact functions everywhere positive. -/
theorem positiveContact_nonneg (s : Fin 2) {x : ℝ} (hx : 0 < x) :
    0 ≤ positiveContact W s x := by
  have h := W.middle_dominates x hx
  unfold CanonicalObstacleShape.obstacle at h
  fin_cases s
  · change 0 ≤ CanonicalMiddleRegularity.middle hF eta cost r i j x + cost -
      CanonicalObstacleShape.lower F eta cost r j x
    linarith [le_max_left (CanonicalObstacleShape.lower F eta cost r j x)
      (CanonicalObstacleShape.upper F eta cost r j x)]
  · change 0 ≤ CanonicalMiddleRegularity.middle hF eta cost r i j x + cost -
      CanonicalObstacleShape.upper F eta cost r j x
    linarith [le_max_right (CanonicalObstacleShape.lower F eta cost r j x)
      (CanonicalObstacleShape.upper F eta cost r j x)]

/-- Outside the actual continuation interval the contacts are bounded by one
fee, so they cannot violate the upper two-fee test. -/
theorem positiveContact_bounds_outside (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (s : Fin 2) {x : ℝ}
    (hx : 0 < x) (hout : x ≤ W.gamma ∨ W.beta ≤ x) :
    0 ≤ positiveContact W s x ∧ positiveContact W s x ≤ cost := by
  refine ⟨positiveContact_nonneg W s hx, ?_⟩
  have hstrip := abs_le.mp (outer_difference_bound (hF := hF) hc hr hrj hactive x)
  change -cost ≤ CanonicalObstacleShape.upper F eta cost r j x -
      CanonicalObstacleShape.lower F eta cost r j x ∧
    CanonicalObstacleShape.upper F eta cost r j x -
      CanonicalObstacleShape.lower F eta cost r j x ≤ cost at hstrip
  rcases hout with hl | hrx
  · have he := W.left_contact x hx hl
    fin_cases s <;> change CanonicalMiddleRegularity.middle hF eta cost r i j x + cost - _ ≤ cost
    · change _ - CanonicalObstacleShape.lower F eta cost r j x ≤ cost
      linarith
    · change _ - CanonicalObstacleShape.upper F eta cost r j x ≤ cost
      linarith
  · have he := W.right_contact x hx hrx
    fin_cases s <;> change CanonicalMiddleRegularity.middle hF eta cost r i j x + cost - _ ≤ cost
    · change _ - CanonicalObstacleShape.lower F eta cost r j x ≤ cost
      linarith
    · change _ - CanonicalObstacleShape.upper F eta cost r j x ≤ cost
      linarith

/-- Actual contact functions, including the genuine continuous entrance value. -/
def contact (s : Fin 2) (x : ℝ) : ℝ :=
  CanonicalEntranceExtension.extendedMiddle W x + cost - outer F eta cost r j s x

/-- On positive states the extension is the actual canonical middle function. -/
theorem contact_positive (s : Fin 2) {x : ℝ} (hx : 0 < x) :
    contact W s x = CanonicalMiddleRegularity.middle hF eta cost r i j x + cost -
      outer F eta cost r j s x := by
  rw [contact, CanonicalEntranceExtension.extendedMiddle_of_pos W hx]

theorem contact_eq_positiveContact (s : Fin 2) {x : ℝ} (hx : 0 < x) :
    contact W s x = positiveContact W s x := contact_positive W s hx

/-- Continuity at the entrance is provided by the actual extension, not by
the arbitrary zero value of the original positive-domain representative. -/
theorem contact_continuousOn (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (s : Fin 2) :
    ContinuousOn (contact W s) (Icc W.gamma W.beta) := by
  apply (((CanonicalEntranceExtension.continuousOn_extendedMiddle W).add continuousOn_const).sub
    (outer_continuous (hF := hF) hc hr hrj hactive s).continuousOn).mono
  intro x hx
  exact W.gamma_nonneg.trans hx.1

/-- The complete actual derivative input for the finite contact test. This
stronger statement does not need to exclude either outer switching endpoint. -/
theorem contact_derivative_disjunction (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (s : Fin 2) (x : ℝ)
    (hx : x ∈ Ioo W.gamma W.beta) :
    HasDerivAt (contact W s)
      ((FiniteContactTest.K F eta i j x - W.k) / GreenPoisson.flux F x) x ∨
    HasDerivAt (contact W s)
      ((PairPremiumRegularity.value F cost r j eta - W.k - PairArea.curve F eta r i x) /
        GreenPoisson.flux F x) x := by
  have hx0 : 0 < x := W.gamma_nonneg.trans_lt hx.1
  have he : contact W s =ᶠ[𝓝 x] positiveContact W s := by
    filter_upwards [eventually_gt_nhds hx0] with y hy
    exact contact_eq_positiveContact W s hy
  rcases positiveContact_derivative_disjunction W hc hr hrj hactive s x hx with hd | hd
  · exact Or.inl (hd.congr_of_eventuallyEq he)
  · exact Or.inr (hd.congr_of_eventuallyEq he)

theorem contact_nonneg (s : Fin 2) {x : ℝ} (hx : 0 < x) : 0 ≤ contact W s x := by
  rw [contact_eq_positiveContact W s hx]
  exact positiveContact_nonneg W s hx

/-- The actual contacts are between zero and one fee outside the continuation
interval on the positive state space, including either positive endpoint. -/
theorem contact_bounds_outside (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (s : Fin 2) {x : ℝ}
    (hx : 0 < x) (hout : x ≤ W.gamma ∨ W.beta ≤ x) :
    0 ≤ contact W s x ∧ contact W s x ≤ cost := by
  rw [contact_eq_positiveContact W s hx]
  exact positiveContact_bounds_outside W hc hr hrj hactive s hx hout

end ItoPort.CanonicalContactFunctions
