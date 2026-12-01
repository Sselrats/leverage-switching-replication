import Switching.PathCycleOccupation
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Actual balanced measures of a fixed pair band

This is the one-edge specialization of `PathCycleOccupation`: label zero
has the downward Green occupation, label one has the upward Green occupation,
and switching atoms are at the positive entry `u` and upper boundary `w`.
All measures are divided by the actual reciprocal-flux duration.

The conditional Gamma densities and atomic switching-gap formula are proved
from these definitions. They are deterministic balanced-measure identities;
no stochastic occupation, hitting-time, or regenerative-policy claim is made.
-/

noncomputable section
namespace Switching.PairBandOccupation
open MeasureTheory Set Filter
open GreenOccupationKernel
open scoped BigOperators ENNReal

def duration (F u w : ℝ) : ℝ := CycleNumerator.duration F u w

def occupation (F u w : ℝ) : Fin 2 → Measure ℝ :=
  PathCycleOccupation.occupation F u (fun _ : Fin 1 => w)

def switching (F u w : ℝ) : OccupationGap.Edge (Fin 2) → Measure ℝ :=
  PathCycleOccupation.switching (by decide : 0 < 1) F u (fun _ : Fin 1 => w)

def upEdge : OccupationGap.Edge (Fin 2) := ⟨(0, 1), by decide⟩

def downEdge : OccupationGap.Edge (Fin 2) := ⟨(1, 0), by decide⟩

theorem upEdge_ne_downEdge : upEdge ≠ downEdge := by decide

theorem edge_cases (e : OccupationGap.Edge (Fin 2)) : e = upEdge ∨ e = downEdge := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp_all [upEdge, downEdge] <;> exact (hij rfl).elim

theorem sum_edges (f : OccupationGap.Edge (Fin 2) → ℝ) :
    ∑ e, f e = f upEdge + f downEdge := by
  have hu : (Finset.univ : Finset (OccupationGap.Edge (Fin 2))) = {upEdge, downEdge} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact edge_cases e
  rw [hu]
  simp only [Finset.sum_pair upEdge_ne_downEdge]

theorem path_duration (F u w : ℝ) :
    PathCycleOccupation.duration F u (fun _ : Fin 1 => w) = duration F u w := by
  rw [PathCycleOccupation.duration_eq (by decide : 0 < 1)]
  rfl

theorem duration_eq_integral (F u w : ℝ) :
    duration F u w = ∫ x in u..w, (GreenPoisson.flux F x)⁻¹ := rfl

theorem duration_pos {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) :
    0 < duration F u w := CycleNumerator.duration_pos hF hu huw

theorem rawOccupation_zero (F u w : ℝ) :
    PathCycleOccupation.rawOccupation F u (fun _ : Fin 1 => w) 0 = downwardMeasure F u w := by
  rw [PathCycleOccupation.rawOccupation_zero,
    PathCycleOccupation.boundary_zero (by decide : 0 < 1)]

theorem rawOccupation_one (F u w : ℝ) :
    PathCycleOccupation.rawOccupation F u (fun _ : Fin 1 => w) 1 = upwardMeasure F u w := by
  change upwardMeasure F (PathCycleOccupation.boundary u (fun _ : Fin 1 => w) (Fin.last 1)) w = _
  rw [PathCycleOccupation.boundary_last]

theorem occupation_zero (F u w : ℝ) :
    occupation F u w 0 = (ENNReal.ofReal (duration F u w))⁻¹ • downwardMeasure F u w := by
  unfold occupation PathCycleOccupation.occupation
  rw [path_duration, rawOccupation_zero]

theorem occupation_one (F u w : ℝ) :
    occupation F u w 1 = (ENNReal.ofReal (duration F u w))⁻¹ • upwardMeasure F u w := by
  unfold occupation PathCycleOccupation.occupation
  rw [path_duration, rawOccupation_one]

private theorem crossing_order (w : ℝ) :
    ∀ i j : Fin 1, i.val + 1 = j.val → (fun _ : Fin 1 => w) j < (fun _ : Fin 1 => w) i := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem feasible {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) :
    BalancedOccupation.Feasible F (occupation F u w) (switching F u w) :=
  PathCycleOccupation.feasible (by decide : 0 < 1) (fun _ : Fin 1 => w)
    hF hu (fun _ => huw) (crossing_order w)

theorem occupation_sum {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) :
    ∑ i, occupation F u w i = GammaMeasure.law F := (feasible hF hu huw).marginal hF

theorem switching_up (F u w : ℝ) :
    switching F u w upEdge = (ENNReal.ofReal (duration F u w))⁻¹ • Measure.dirac u := by
  unfold switching PathCycleOccupation.switching
  rw [path_duration]
  congr 1
  simp [PathCycleOccupation.rawSwitching, Fin.sum_univ_two, PathCycleOccupation.cycleEdge,
    PathCycleOccupation.destination, PathCycleOccupation.switchPoint, upEdge]

theorem switching_down (F u w : ℝ) :
    switching F u w downEdge = (ENNReal.ofReal (duration F u w))⁻¹ • Measure.dirac w := by
  unfold switching PathCycleOccupation.switching
  rw [path_duration]
  congr 1
  simp [PathCycleOccupation.rawSwitching, Fin.sum_univ_two, PathCycleOccupation.cycleEdge,
    PathCycleOccupation.destination, PathCycleOccupation.switchPoint, downEdge]
  rfl

/-- Total switching mass is two atoms per actual duration. -/
theorem switching_mass {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) :
    (∑ e, (switching F u w e).real univ) = 2 / duration F u w := by
  have h := PathCycleOccupation.switching_mass (by decide : 0 < 1)
    (fun _ : Fin 1 => w) hF hu (fun _ => huw)
  simpa only [switching, Nat.cast_one, one_add_one_eq_two, path_duration] using h

/-- Each edge may have its own signed test function; there is no separate
integrability premise for individual bias functions against switching measures. -/
theorem switching_integral_sum {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (r : OccupationGap.Edge (Fin 2) → ℝ → ℝ) :
    (∑ e, ∫ x, r e x ∂switching F u w e) =
      (r upEdge u + r downEdge w) / duration F u w := by
  rw [sum_edges, switching_up, switching_down]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (duration_pos hF hu huw).le, smul_eq_mul]
  ring

theorem switchingGap_eq {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (h : Fin 2 → ℝ → ℝ) (cost : ℝ) :
    OccupationGap.switchingGap (switching F u w) h cost =
      (OccupationGap.switchingSlack h cost upEdge u +
        OccupationGap.switchingSlack h cost downEdge w) / duration F u w :=
  switching_integral_sum hF hu huw (OccupationGap.switchingSlack h cost)

theorem switching_integrable {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (r : ℝ → ℝ) (e : OccupationGap.Edge (Fin 2)) : Integrable r (switching F u w e) := by
  have hc : (ENNReal.ofReal (duration F u w))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (duration_pos hF hu huw)).ne'
  rcases edge_cases e with rfl | rfl
  · rw [switching_up]
    exact (integrable_dirac (by simp)).smul_measure hc
  · rw [switching_down]
    exact (integrable_dirac (by simp)).smul_measure hc

theorem switchingGap_eq_explicit {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (h : Fin 2 → ℝ → ℝ) (cost : ℝ) :
    OccupationGap.switchingGap (switching F u w) h cost =
      ((cost + h 0 u - h 1 u) + (cost + h 1 w - h 0 w)) / duration F u w := by
  rw [switchingGap_eq hF hu huw]
  unfold OccupationGap.switchingSlack OccupationGap.biasDifference upEdge downEdge
  dsimp only
  ring

/-- The conditional occupation weights relative to the Gamma marginal. -/
def pHigh (F u w x : ℝ) : ℝ := upwardWeight F u w x / duration F u w

def pLow (F u w x : ℝ) : ℝ := downwardWeight F u w x / duration F u w

theorem pHigh_measurable {F : ℝ} (hF : 1 < F) (u w : ℝ) : Measurable (pHigh F u w) :=
  (upwardWeight_measurable hF u w).div_const _

theorem pLow_measurable {F : ℝ} (hF : 1 < F) (u w : ℝ) : Measurable (pLow F u w) :=
  (downwardWeight_measurable hF u w).div_const _

theorem pHigh_mem_Icc {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) (x : ℝ) :
    pHigh F u w x ∈ Icc 0 1 := by
  refine ⟨div_nonneg (upwardWeight_nonneg hF hu x) (duration_pos hF hu huw).le, ?_⟩
  exact (div_le_one (duration_pos hF hu huw)).2 (upwardWeight_le_duration hF hu huw.le x)

theorem pLow_mem_Icc {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) (x : ℝ) :
    pLow F u w x ∈ Icc 0 1 := by
  refine ⟨div_nonneg (downwardWeight_nonneg hF hu x) (duration_pos hF hu huw).le, ?_⟩
  exact (div_le_one (duration_pos hF hu huw)).2 (downwardWeight_le_duration hF hu huw.le x)

theorem pHigh_add_pLow {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) (x : ℝ) :
    pHigh F u w x + pLow F u w x = 1 := by
  unfold pHigh pLow
  rw [← add_div, weights_add hF hu huw.le x]
  exact div_self (duration_pos hF hu huw).ne'

theorem pLow_eq_one_sub_pHigh {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) :
    pLow F u w = fun x => 1 - pHigh F u w x := by
  funext x
  linarith [pHigh_add_pLow hF hu huw x]

theorem occupation_one_withDensity {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) :
    occupation F u w 1 =
      (GammaMeasure.law F).withDensity (fun x => ENNReal.ofReal (pHigh F u w x)) := by
  rw [occupation_one, upwardMeasure, ← withDensity_smul _ (upwardWeight_measurable hF u w).ennreal_ofReal]
  apply congrArg (GammaMeasure.law F).withDensity
  funext x
  change (ENNReal.ofReal (duration F u w))⁻¹ * ENNReal.ofReal (upwardWeight F u w x) =
    ENNReal.ofReal (upwardWeight F u w x / duration F u w)
  rw [ENNReal.ofReal_div_of_pos (duration_pos hF hu huw), div_eq_mul_inv]
  exact mul_comm _ _

theorem occupation_zero_withDensity {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) :
    occupation F u w 0 =
      (GammaMeasure.law F).withDensity (fun x => ENNReal.ofReal (pLow F u w x)) := by
  rw [occupation_zero, downwardMeasure,
    ← withDensity_smul _ (downwardWeight_measurable hF u w).ennreal_ofReal]
  apply congrArg (GammaMeasure.law F).withDensity
  funext x
  change (ENNReal.ofReal (duration F u w))⁻¹ * ENNReal.ofReal (downwardWeight F u w x) =
    ENNReal.ofReal (downwardWeight F u w x / duration F u w)
  rw [ENNReal.ofReal_div_of_pos (duration_pos hF hu huw), div_eq_mul_inv]
  exact mul_comm _ _

theorem rnDeriv_one {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) :
    (occupation F u w 1).rnDeriv (GammaMeasure.law F) =ᵐ[GammaMeasure.law F]
      fun x => ENNReal.ofReal (pHigh F u w x) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  rw [occupation_one_withDensity hF hu huw]
  exact Measure.rnDeriv_withDensity _ (pHigh_measurable hF u w).ennreal_ofReal

theorem rnDeriv_zero {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) :
    (occupation F u w 0).rnDeriv (GammaMeasure.law F) =ᵐ[GammaMeasure.law F]
      fun x => ENNReal.ofReal (pLow F u w x) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  rw [occupation_zero_withDensity hF hu huw]
  exact Measure.rnDeriv_withDensity _ (pLow_measurable hF u w).ennreal_ofReal

theorem upwardWeight_of_le {F u w x : ℝ} (huw : u ≤ w) (hxu : x ≤ u) :
    upwardWeight F u w x = duration F u w := by
  unfold upwardWeight duration CycleNumerator.duration
  rw [intervalIntegral.integral_of_le huw]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [ite_eq_left (hxu.trans ht.1.le)]
  rfl

theorem upwardWeight_of_ge {F u w x : ℝ} (hwx : w ≤ x) : upwardWeight F u w x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (volume.restrict (Ioc u w)).ae_ne w] with t ht hne
  have hxt : ¬ x ≤ t := fun h => hne (le_antisymm ht.2 (hwx.trans h))
  exact ite_eq_right hxt

/-- The equality-versus-strict endpoint in the indicator is removed using
the zero Lebesgue mass of a singleton, not a pointwise rewrite. -/
theorem upwardWeight_of_mem {F u w x : ℝ} (hux : u < x) (hxw : x ≤ w) :
    upwardWeight F u w x = ∫ t in x..w, reciprocalFlux F t := by
  change (∫ t in Ioc u w, (Ici x).indicator (reciprocalFlux F) t) = _
  rw [setIntegral_indicator measurableSet_Ici]
  have hs : Ioc u w ∩ Ici x = Icc x w := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨hux.trans_le h.1, h.2⟩, h.1⟩
  rw [hs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxw]

theorem pHigh_of_le {F u w x : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (hxu : x ≤ u) : pHigh F u w x = 1 := by
  rw [pHigh, upwardWeight_of_le huw.le hxu, div_self (duration_pos hF hu huw).ne']

theorem pHigh_of_ge {F u w x : ℝ} (hwx : w ≤ x) : pHigh F u w x = 0 := by
  rw [pHigh, upwardWeight_of_ge hwx, zero_div]

theorem pHigh_of_mem {F u w x : ℝ} (hux : u < x) (hxw : x ≤ w) :
    pHigh F u w x = (∫ t in x..w, (GreenPoisson.flux F t)⁻¹) / duration F u w := by
  rw [pHigh, upwardWeight_of_mem hux hxw]
  rfl

/-- The exact conditional higher-label density stated for the fixed band,
including both endpoint values. -/
theorem pHigh_piecewise {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) (x : ℝ) :
    pHigh F u w x = if x ≤ u then 1 else if w ≤ x then 0 else
      (∫ t in x..w, (GreenPoisson.flux F t)⁻¹) / duration F u w := by
  by_cases hxu : x ≤ u
  · rw [ite_eq_left hxu, pHigh_of_le hF hu huw hxu]
  · rw [ite_eq_right hxu]
    by_cases hwx : w ≤ x
    · rw [ite_eq_left hwx, pHigh_of_ge hwx]
    · rw [ite_eq_right hwx]
      exact pHigh_of_mem (lt_of_not_ge hxu) (le_of_not_ge hwx)

theorem pLow_of_le {F u w x : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (hxu : x ≤ u) : pLow F u w x = 0 := by
  have h := pHigh_add_pLow hF hu huw x
  rw [pHigh_of_le hF hu huw hxu] at h
  linarith

theorem pLow_of_ge {F u w x : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w)
    (hwx : w ≤ x) : pLow F u w x = 1 := by
  have h := pHigh_add_pLow hF hu huw x
  simpa only [pHigh_of_ge hwx, zero_add] using h

theorem pHigh_pos_iff {F u w : ℝ} (hF : 1 < F) (hu : 0 < u) (huw : u < w) (x : ℝ) :
    0 < pHigh F u w x ↔ x < w := by
  constructor
  · intro h
    by_contra hx
    rw [pHigh_of_ge (le_of_not_gt hx)] at h
    exact lt_irrefl _ h
  · intro hxw
    by_cases hxu : x ≤ u
    · rw [pHigh_of_le hF hu huw hxu]
      exact zero_lt_one
    · rw [pHigh_of_mem (lt_of_not_ge hxu) hxw.le]
      exact div_pos (CycleNumerator.duration_pos hF (hu.trans (lt_of_not_ge hxu)) hxw)
        (duration_pos hF hu huw)

end Switching.PairBandOccupation
end
