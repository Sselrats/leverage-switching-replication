import Switching.AdjacentMeasureValue
import Switching.PhysicalValue

/-!
# Exact adjacent reduction in physical state and time units

The physical mean reward and every pair value scale by theta, whereas
switching mass and the cost derivative scale by kappa. The original
physical feasible-class bijection transports the actual adjacent optimizer.
These are measure optimizers, not an asserted realization by CIR controls.
-/

noncomputable section
namespace Switching.PhysicalAdjacentValue
open Set Filter MeasureTheory
open scoped Topology BigOperators

variable {N : ℕ}

def holding (theta b label : ℝ) : ℝ := label * b - label ^ 2 * theta / 2

def incrementSum (F theta kappa b : ℝ) (level : Fin (N + 1) → ℝ) (cost : ℝ) : ℝ :=
  holding theta b (level 0) + ∑ r : Fin N,
    (PhysicalValue.value F theta kappa 1 (PairBandValue.levels (level r.castSucc) (level r.succ))
      (fun _ => 0) cost b - holding theta b (level r.castSucc))

theorem holding_scale {theta : ℝ} (hθ : theta ≠ 0) (b label : ℝ) :
    holding theta b label = theta * PairCost.meanReward (b / theta) label := by
  unfold holding PairCost.meanReward
  field_simp

theorem incrementSum_scale {F theta kappa cost b : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hc : 0 ≤ cost)
    (level : Fin (N + 1) → ℝ) :
    incrementSum F theta kappa b level cost = theta *
      SmallCostAdjacentLower.incrementSum F (b / theta) level (kappa * cost / theta) := by
  unfold incrementSum SmallCostAdjacentLower.incrementSum SmallCostAdjacentLower.pairValue
  simp_rw [holding_scale hθ.ne' b,
    PhysicalValue.value_eq_normalized hF hθ hκ _ _ hc b]
  simp only [zero_div, mul_add, Finset.mul_sum, mul_sub]

theorem value_hasDerivAt_of_normalized {F theta kappa cost b d : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hc : 0 < cost)
    (level : Fin (N + 1) → ℝ)
    (hd : HasDerivAt (fun c => BalancedPremium.value F N level (fun _ => 0) c (b / theta))
      d (kappa * cost / theta)) :
    HasDerivAt (fun c => PhysicalValue.value F theta kappa N level (fun _ => 0) c b)
      (kappa * d) cost := by
  have ht := (hd.comp cost (((hasDerivAt_id cost).const_mul kappa).div_const theta)).const_mul theta
  have hslope : theta * (d * (kappa * 1 / theta)) = kappa * d := by
    field_simp
  rw [hslope] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hc] with c hc'
  simpa only [zero_div, Function.comp_apply, id_eq] using
    PhysicalValue.value_eq_normalized hF hθ hκ level (fun _ => 0) hc'.le b

theorem transported_policy_attains {F theta kappa cost b : ℝ}
    {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hc : 0 < cost) (hb : 0 < b)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hbands : SmallCostAdjacentCriteria.Bands F (b / theta) level (kappa * cost / theta) u w δ) :
    PhysicalValue.gain level (fun _ => 0) cost
      (PhysicalValue.toPhysical theta kappa hθ hκ
        (AdjacentOccupation.policy hF u w hbands.optimal.positive hbands.optimal.ordered hbands.optimal.separated)) b =
      PhysicalValue.value F theta kappa N level (fun _ => 0) cost b := by
  rw [PhysicalValue.gain_toPhysical hθ hκ,
    PhysicalValue.value_eq_normalized hF hθ hκ _ _ hc.le]
  simp only [zero_div]
  rw [AdjacentMeasureValue.adjacent_policy_attains hF (div_pos hb hθ)
    (div_pos (mul_pos hκ hc) hθ) hnonneg hlevel hbands]

theorem transported_switching_mass {F theta kappa : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa)
    (u w : Fin N → ℝ) (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r) :
    (∑ e, (PhysicalValue.switching (PhysicalValue.toPhysical theta kappa hθ hκ
      (AdjacentOccupation.policy hF u w hu huw hsep)) e).real univ) =
      kappa * ∑ r, 2 / CycleNumerator.duration F (u r) (w r) := by
  change (∑ e, (PhysicalBalance.toPhysicalSwitching theta kappa (AdjacentOccupation.switching F u w) e).real univ) = _
  simp_rw [PhysicalValue.switching_mass_toPhysical theta kappa hθ hκ.le]
  rw [← Finset.mul_sum, AdjacentOccupation.total_switching_mass hF u w hu huw]

/-- Every nonadjacent physical switching flow is exactly zero. -/
theorem transported_switching_zero {F theta kappa : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa)
    (u w : Fin N → ℝ) (hu : ∀ r, 0 < u r) (huw : ∀ r, u r < w r)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (e : OccupationGap.Edge (Fin (N + 1)))
    (he : e.val.1.val + 1 ≠ e.val.2.val ∧ e.val.2.val + 1 ≠ e.val.1.val) :
    PhysicalValue.switching (PhysicalValue.toPhysical theta kappa hθ hκ
      (AdjacentOccupation.policy hF u w hu huw hsep)) e = 0 := by
  change ENNReal.ofReal kappa •
    (AdjacentOccupation.switching F u w e).map (fun x => theta * x) = 0
  rw [AdjacentOccupation.switching_zero_of_not_adjacent F u w e he]
  simp

/-- The same positive physical cost interval gives exact reduction,
the actual attaining adjacent vector, and the correctly scaled derivative. -/
theorem exists_cost_interval {F theta kappa b : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hb : 0 < b)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost, 0 < cost → cost < cost₀ →
      PhysicalValue.value F theta kappa N level (fun _ => 0) cost b = incrementSum F theta kappa b level cost ∧
      ∃ p : PhysicalValue.Vector F theta kappa N,
        PhysicalValue.gain level (fun _ => 0) cost p b = PhysicalValue.value F theta kappa N level (fun _ => 0) cost b ∧
        (∀ e : OccupationGap.Edge (Fin (N + 1)),
          e.val.1.val + 1 ≠ e.val.2.val → e.val.2.val + 1 ≠ e.val.1.val → PhysicalValue.switching p e = 0) ∧
        HasDerivAt (fun c => PhysicalValue.value F theta kappa N level (fun _ => 0) c b)
          (-(∑ e, (PhysicalValue.switching p e).real univ)) cost := by
  obtain ⟨c₀, hc₀, hmain⟩ := AdjacentMeasureValue.exists_cost_interval_with_derivative
    hF (div_pos hb hθ) hnonneg hlevel
  refine ⟨c₀ * theta / kappa, div_pos (mul_pos hc₀ hθ) hκ, fun cost hc hsmall => ?_⟩
  have hcost := div_pos (mul_pos hκ hc) hθ
  have hsmall' : kappa * cost / theta < c₀ := by
    have h := (lt_div_iff₀ hκ).mp hsmall
    apply (div_lt_iff₀ hθ).mpr
    nlinarith
  obtain ⟨u, w, δ, hbands, heq, hd, _⟩ := hmain (kappa * cost / theta) hcost hsmall'
  constructor
  · rw [incrementSum_scale hF hθ hκ hc.le,
      PhysicalValue.value_eq_normalized hF hθ hκ _ _ hc.le]
    simp only [zero_div]
    rw [heq]
  · let p := PhysicalValue.toPhysical theta kappa hθ hκ
      (AdjacentOccupation.policy hF u w hbands.optimal.positive hbands.optimal.ordered hbands.optimal.separated)
    refine ⟨p, transported_policy_attains hF hθ hκ hc hb hnonneg hlevel hbands, ?_, ?_⟩
    · intro e he₁ he₂
      exact transported_switching_zero hF hθ hκ u w hbands.optimal.positive
        hbands.optimal.ordered hbands.optimal.separated e ⟨he₁, he₂⟩
    · have hp := transported_switching_mass hF hθ hκ u w hbands.optimal.positive
        hbands.optimal.ordered hbands.optimal.separated
      change HasDerivAt _ (-(∑ e, (PhysicalValue.switching p e).real univ)) cost
      rw [hp]
      simpa only [mul_neg] using value_hasDerivAt_of_normalized hF hθ hκ hc level hd

end Switching.PhysicalAdjacentValue
end
