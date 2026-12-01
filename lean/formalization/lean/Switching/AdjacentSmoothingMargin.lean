import Switching.SmallCostSmoothingMargin
import Switching.AdjacentRewardGap

/-!
# Absorbing the actual smoothing error in a strict reward deficit

The coefficient x/(F*q(x)^2) is bounded on any positive compact interval.
The proved squared-deficit/cost limit therefore makes the full interpolation
error uniformly smaller than any fixed positive reward margin.
-/

noncomputable section
namespace Switching.AdjacentSmoothingMargin
open Set Filter
open scoped Topology

theorem eventually_error_lt {F eta i j a b δ : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc a b,
      (x / F) / cost *
        ((PairArea.curve F eta i j (PairArea.peak eta i j) -
          BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta) /
            GreenPoisson.flux F x) ^ 2 < δ := by
  let coeff := fun x => (x / F) / GreenPoisson.flux F x ^ 2
  have hc : ContinuousOn coeff (Icc a b) := by
    intro x hx
    exact ((continuousAt_id.div_const F).div
      ((GreenPoisson.flux_hasDerivAt hF (ha.trans_le hx.1)).continuousAt.pow 2)
      (pow_ne_zero 2 (GreenPoisson.flux_pos hF (ha.trans_le hx.1)).ne')).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  have ht := (SmallCostSmoothingMargin.deficit_sq_div_cost_tendsto_zero hF heta hi hij).const_mul C
  have he : ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      C * ((PairArea.curve F eta i j (PairArea.peak eta i j) -
        BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta) ^ 2 / cost) < δ := by
    exact ht.eventually (eventually_lt_nhds (show C * (0 : ℝ) < δ by simpa using hδ))
  filter_upwards [self_mem_nhdsWithin, he] with cost hcost he
  intro x hx
  have hn : 0 ≤ (PairArea.curve F eta i j (PairArea.peak eta i j) -
      BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta) ^ 2 / cost :=
    div_nonneg (sq_nonneg _) hcost.le
  have hbound := mul_le_mul_of_nonneg_right (hC ⟨x, hx, rfl⟩) hn
  have heq : (x / F) / cost *
      ((PairArea.curve F eta i j (PairArea.peak eta i j) -
        BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta) /
          GreenPoisson.flux F x) ^ 2 =
      coeff x * ((PairArea.curve F eta i j (PairArea.peak eta i j) -
        BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta) ^ 2 / cost) := by
    dsimp [coeff]
    simp only [div_eq_mul_inv, mul_pow]
    ring
  rw [heq]
  exact hbound.trans_lt he

/-- Both the reward margin and the neighborhood are obtained from the
actual rewards, and the small-cost absorption is uniform on the interval. -/
theorem exists_interval_and_margin {Label : Type*} [DecidableEq Label]
    {F eta i j : ℝ} (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j)
    (S : Finset Label) (level : Label → ℝ)
    (hout : ∀ k ∈ S, level k < i ∨ j < level k) :
    ∃ a b δ : ℝ, 0 < a ∧ a < PairArea.peak eta i j ∧ PairArea.peak eta i j < b ∧
      0 < δ ∧
      (∀ x ∈ Icc a b, ∀ k ∈ S,
        δ ≤ min (GeneratorIdentity.reward eta i x) (GeneratorIdentity.reward eta j x) -
          GeneratorIdentity.reward eta (level k) x) ∧
      (∀ᶠ cost in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc a b,
        (x / F) / cost *
          ((PairArea.curve F eta i j (PairArea.peak eta i j) -
            BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta) /
              GreenPoisson.flux F x) ^ 2 < δ) := by
  obtain ⟨a, b, δ, ha, hap, hpb, hδ, hgap⟩ :=
    AdjacentRewardGap.exists_interval_gap heta hij (by linarith) S level hout
  exact ⟨a, b, δ, ha, hap, hpb, hδ, hgap, eventually_error_lt hF heta hi hij ha hδ⟩

end Switching.AdjacentSmoothingMargin
end
