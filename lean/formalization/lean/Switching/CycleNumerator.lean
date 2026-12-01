import Switching.PairCost

/-!
# A strictly positive entry point for an improving-cycle numerator

This module formalizes the analytic small-entry step in the lower-bound
proof of v5.5 `thm:threshold`. The residuals are the actual explicit
Gamma-ratio pair residuals. Their crossing-truncated integrals equal twice
the pair-cost integrals. A strict path surplus therefore persists at some
entry point strictly above zero and below every chosen crossing.

It does not assert that these integrals are stochastic cycle rewards, that
an indexed edge family is an admissible ordered policy, or that the cycle
is regenerative. Those remain distinct probabilistic obligations.
-/

noncomputable section

namespace Switching.CycleNumerator

open Set MeasureTheory Filter
open scoped BigOperators Topology

def pairResidual (F eta i j x : ℝ) : ℝ :=
  (j - i) * EdgeCeiling.residual (ThetaKernel.theta F) eta ((i + j) / 2) x

theorem pairResidual_continuous {F : ℝ} (hF : 1 < F) (eta i j : ℝ) :
    Continuous (pairResidual F eta i j) :=
  continuous_const.mul (continuous_const.sub
    (continuous_const.mul (ThetaKernel.theta_continuous hF)))

/-- Increasing pair midpoints give strictly decreasing crossing states. -/
theorem crossing_reverse_order {F eta m₁ m₂ z₁ z₂ : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hm : eta < m₁) (horder : m₁ < m₂)
    (hz₁ : ThetaKernel.theta F z₁ = m₁ / (m₁ - eta))
    (hz₂ : ThetaKernel.theta F z₂ = m₂ / (m₂ - eta)) : z₂ < z₁ := by
  apply (ThetaKernel.theta_strictMono hF).lt_iff_lt.mp
  rw [hz₁, hz₂]
  apply (div_lt_div_iff₀ (by linarith : 0 < m₂ - eta)
    (by linarith : 0 < m₁ - eta)).2
  nlinarith [mul_pos (sub_pos.mpr horder) heta]

theorem integral_to_crossing_eq_twice_cost {F eta i j z : ℝ}
    (hF : 1 < F) (hij : i < j) (hm : eta < (i + j) / 2)
    (hz : 0 ≤ z) (hcross : ThetaKernel.theta F z =
      ((i + j) / 2) / ((i + j) / 2 - eta)) :
    (∫ x in (0 : ℝ)..z, pairResidual F eta i j x) =
      2 * PairCost.gammaCost F eta i j := by
  rw [PairCost.twice_gammaCost_eq_sigma hF hij hm,
    EdgeCeiling.sigma_eq_truncated _ eta _ z hm hz (ThetaKernel.theta_monotoneOn hF) hcross]
  unfold pairResidual EdgeCeiling.truncatedSigma
  exact intervalIntegral.integral_const_mul _ _

def numerator {ι : Type*} [Fintype ι] (F eta cost : ℝ)
    (left right crossing : ι → ℝ) (entry : ℝ) : ℝ :=
  (∑ i, ∫ x in entry..crossing i, pairResidual F eta (left i) (right i) x) -
    ((Fintype.card ι : ℝ) + 1) * cost

theorem numerator_continuous {ι : Type*} [Fintype ι] {F : ℝ}
    (hF : 1 < F) (eta cost : ℝ) (left right crossing : ι → ℝ) :
    Continuous (numerator F eta cost left right crossing) := by
  apply Continuous.sub _ continuous_const
  apply continuous_finsetSum
  intro i _
  have hc := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => (pairResidual_continuous hF eta (left i) (right i)).intervalIntegrable a b)
    (crossing i)
  have he : (fun a => ∫ x in a..crossing i, pairResidual F eta (left i) (right i) x) =
      (fun a => -(∫ x in crossing i..a, pairResidual F eta (left i) (right i) x)) :=
    funext (fun a => intervalIntegral.integral_symm (crossing i) a)
  rw [he]
  exact hc.neg

theorem numerator_at_zero {ι : Type*} [Fintype ι] {F eta cost : ℝ}
    (hF : 1 < F) (left right crossing : ι → ℝ)
    (horder : ∀ i, left i < right i)
    (hpremium : ∀ i, eta < (left i + right i) / 2)
    (hzero : ∀ i, 0 ≤ crossing i)
    (hcross : ∀ i, ThetaKernel.theta F (crossing i) =
      ((left i + right i) / 2) / ((left i + right i) / 2 - eta)) :
    numerator F eta cost left right crossing 0 =
      2 * (∑ i, PairCost.gammaCost F eta (left i) (right i)) -
        ((Fintype.card ι : ℝ) + 1) * cost := by
  unfold numerator
  simp_rw [integral_to_crossing_eq_twice_cost hF (horder _) (hpremium _) (hzero _) (hcross _)]
  rw [Finset.mul_sum]

/-- The analytic excess stays positive at an entry strictly inside the state space. -/
theorem exists_positive_entry {ι : Type*} [Fintype ι] {F eta cost : ℝ}
    (hF : 1 < F) (left right crossing : ι → ℝ)
    (horder : ∀ i, left i < right i)
    (hpremium : ∀ i, eta < (left i + right i) / 2)
    (hzero : ∀ i, 0 < crossing i)
    (hcross : ∀ i, ThetaKernel.theta F (crossing i) =
      ((left i + right i) / 2) / ((left i + right i) / 2 - eta))
    (hsurplus : ((Fintype.card ι : ℝ) + 1) * cost <
      2 * ∑ i, PairCost.gammaCost F eta (left i) (right i)) :
    ∃ entry : ℝ, 0 < entry ∧ (∀ i, entry < crossing i) ∧
      0 < numerator F eta cost left right crossing entry := by
  have hn0 : 0 < numerator F eta cost left right crossing 0 := by
    rw [numerator_at_zero hF left right crossing horder hpremium
      (fun i => (hzero i).le) hcross]
    linarith
  have hn : ∀ᶠ a in 𝓝 (0 : ℝ), 0 < numerator F eta cost left right crossing a :=
    (isOpen_lt continuous_const (numerator_continuous hF eta cost left right crossing)).mem_nhds hn0
  have hz : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ i, a < crossing i :=
    eventually_all.mpr (fun i => eventually_lt_nhds (hzero i))
  have hall : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ (∀ i, a < crossing i) ∧
      0 < numerator F eta cost left right crossing a := by
    filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds,
      hz.filter_mono nhdsWithin_le_nhds] with a ha hn' hz'
    exact ⟨ha, hz', hn'⟩
  exact hall.exists

/-- The crossing family is constructed from the concrete Theta function. -/
theorem exists_crossings_and_positive_entry {ι : Type*} [Fintype ι] {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (left right : ι → ℝ)
    (horder : ∀ i, left i < right i)
    (hpremium : ∀ i, eta < (left i + right i) / 2)
    (hsurplus : ((Fintype.card ι : ℝ) + 1) * cost <
      2 * ∑ i, PairCost.gammaCost F eta (left i) (right i)) :
    ∃ crossing : ι → ℝ,
      (∀ i, 0 < crossing i ∧ ThetaKernel.theta F (crossing i) =
        ((left i + right i) / 2) / ((left i + right i) / 2 - eta)) ∧
      ∃ entry : ℝ, 0 < entry ∧ (∀ i, entry < crossing i) ∧
        0 < numerator F eta cost left right crossing entry := by
  choose crossing hc using fun i =>
    (ThetaKernel.exists_unique_positive_crossing hF heta (hpremium i)).exists
  exact ⟨crossing, hc, exists_positive_entry hF left right crossing horder hpremium
    (fun i => (hc i).1) (fun i => (hc i).2) hsurplus⟩

/-- The explicit reciprocal-flux integral used for the cycle duration. -/
def duration (F entry top : ℝ) : ℝ :=
  ∫ x in entry..top, (CIRRatio.flux (CIRRatio.gammaNormalization F) F x)⁻¹

theorem reciprocal_flux_continuousOn {F entry top : ℝ}
    (hF : 1 < F) (hentry : 0 < entry) :
    ContinuousOn (fun x => (CIRRatio.flux (CIRRatio.gammaNormalization F) F x)⁻¹)
      (Icc entry top) := by
  have hc : Continuous (CIRRatio.flux (CIRRatio.gammaNormalization F) F) :=
    (continuous_id.mul (CIRRatio.density_continuous hF _)).div_const F
  apply hc.continuousOn.inv₀
  intro x hx
  exact (PairCost.flux_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
    (ThetaKernel.parameter_pos hF) (hentry.trans_le hx.1)).ne'

theorem reciprocal_flux_intervalIntegrable {F entry top : ℝ}
    (hF : 1 < F) (hentry : 0 < entry) (horder : entry ≤ top) :
    IntervalIntegrable (fun x => (CIRRatio.flux (CIRRatio.gammaNormalization F) F x)⁻¹)
      volume entry top := by
  apply ContinuousOn.intervalIntegrable
  simpa only [uIcc_of_le horder] using reciprocal_flux_continuousOn (top := top) hF hentry

theorem duration_pos {F entry top : ℝ}
    (hF : 1 < F) (hentry : 0 < entry) (horder : entry < top) :
    0 < duration F entry top := by
  have hp : ∀ x, entry ≤ x →
      0 < (CIRRatio.flux (CIRRatio.gammaNormalization F) F x)⁻¹ := by
    intro x hx
    exact inv_pos.mpr (PairCost.flux_pos
      (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
      (ThetaKernel.parameter_pos hF) (hentry.trans_le hx))
  exact intervalIntegral.integral_pos horder (reciprocal_flux_continuousOn hF hentry)
    (fun x hx => (hp x hx.1.le).le) ⟨entry, ⟨le_rfl, horder.le⟩, hp entry le_rfl⟩

/-- A strict path surplus makes the explicit ratio positive at an interior entry.
No stochastic reward or expected-duration identity is used here. -/
theorem exists_positive_cycle_ratio {ι : Type*} [Fintype ι] {F eta cost : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (left right : ι → ℝ) (topEdge : ι)
    (horder : ∀ i, left i < right i)
    (hpremium : ∀ i, eta < (left i + right i) / 2)
    (hsurplus : ((Fintype.card ι : ℝ) + 1) * cost <
      2 * ∑ i, PairCost.gammaCost F eta (left i) (right i)) :
    ∃ crossing : ι → ℝ,
      (∀ i, 0 < crossing i ∧ ThetaKernel.theta F (crossing i) =
        ((left i + right i) / 2) / ((left i + right i) / 2 - eta)) ∧
      ∃ entry : ℝ, 0 < entry ∧ (∀ i, entry < crossing i) ∧
        IntervalIntegrable
          (fun x => (CIRRatio.flux (CIRRatio.gammaNormalization F) F x)⁻¹)
          volume entry (crossing topEdge) ∧
        0 < numerator F eta cost left right crossing entry / duration F entry (crossing topEdge) := by
  obtain ⟨crossing, hc, entry, he, hlt, hn⟩ :=
    exists_crossings_and_positive_entry hF heta left right horder hpremium hsurplus
  exact ⟨crossing, hc, entry, he, hlt,
    reciprocal_flux_intervalIntegrable hF he (hlt topEdge).le,
    div_pos hn (duration_pos hF he (hlt topEdge))⟩

end Switching.CycleNumerator
