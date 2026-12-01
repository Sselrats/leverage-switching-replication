import Switching.AdjacentMeasureCertificate
import Switching.HuberGlueBalance
import Switching.AdjacentCostDerivative

/-!
# Exact small-cost adjacent reduction in the original measure problem

The actual global Huber family satisfies all direct-jump inequalities and
the original balance identity, by explicit C2 approximation. It bounds
every original feasible vector, and the adjacent Green construction attains
the bound. A positive cost interval has exact value equal to the sum of
actual pair-value increments, with derivative minus actual switching mass.
The CIR stochastic realization and the sharp power expansion are separate.
-/

noncomputable section
namespace Switching.AdjacentMeasureValue
open Set Filter MeasureTheory
open scoped Topology BigOperators
open SmallCostAdjacentLower

variable {N : ℕ}

theorem objective_le {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hcost : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (m : Fin (N + 1) → Measure ℝ) (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    (hf : BalancedOccupation.Feasible F m n) :
    OccupationGap.objective m n (fun k => GeneratorIdentity.reward eta (level k)) cost ≤
      incrementSum F eta level cost := by
  apply AdjacentMeasureCertificate.objective_le_of_cutoff_balances
    hF heta hcost hnonneg hlevel hb m n hf
  intro M k
  exact HuberGlueBalance.adjacent_huber_cutoff_balance hF
    (hb.pairBand hF heta hcost hnonneg hlevel) k hf k M

theorem gain_isGreatest {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hcost : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ) :
    IsGreatest (Set.range fun p : BalancedPremium.Policy F N =>
      BalancedPremium.gain level (fun _ => 0) cost p eta) (incrementSum F eta level cost) := by
  have hR : OccupationPremium.reward level (fun _ => 0) id eta =
      fun k => GeneratorIdentity.reward eta (level k) := by
    funext k x
    unfold OccupationPremium.reward GeneratorIdentity.reward
    dsimp only [id_eq]
    ring
  constructor
  · refine ⟨AdjacentOccupation.policy hF u w hb.optimal.positive hb.optimal.ordered hb.optimal.separated, ?_⟩
    simpa only [hb.optimal.objective_eq, incrementSum] using
      AdjacentOccupation.gain_eq hF u w hb.optimal.positive hb.optimal.ordered hb.optimal.separated eta cost level
  · rintro _ ⟨p, rfl⟩
    unfold BalancedPremium.gain
    rw [hR]
    exact objective_le hF heta hcost hnonneg hlevel hb _ _ p.property

/-- Exact full measure value, permitting every direct switch. -/
theorem value_eq_incrementSum {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hcost : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ) :
    BalancedPremium.value F N level (fun _ => 0) cost eta = incrementSum F eta level cost :=
  (gain_isGreatest hF heta hcost hnonneg hlevel hb).csSup_eq

theorem adjacent_policy_attains {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hcost : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ) :
    BalancedPremium.gain level (fun _ => 0) cost
      (AdjacentOccupation.policy hF u w hb.optimal.positive hb.optimal.ordered hb.optimal.separated) eta =
      BalancedPremium.value F N level (fun _ => 0) cost eta := by
  rw [value_eq_incrementSum hF heta hcost hnonneg hlevel hb,
    AdjacentOccupation.gain_eq hF u w hb.optimal.positive hb.optimal.ordered hb.optimal.separated]
  simp only [hb.optimal.objective_eq, incrementSum]

/-- The analytic criteria are constructed, not an extra hypothesis of the
small-cost theorem. The optimizer belongs to the original feasible class. -/
theorem exists_cost_interval {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost, 0 < cost → cost < cost₀ →
      ∃ u w δ : Fin N → ℝ, SmallCostAdjacentCriteria.Bands F eta level cost u w δ ∧
        IsGreatest (Set.range fun p : BalancedPremium.Policy F N =>
          BalancedPremium.gain level (fun _ => 0) cost p eta) (incrementSum F eta level cost) ∧
        BalancedPremium.value F N level (fun _ => 0) cost eta = incrementSum F eta level cost := by
  obtain ⟨cost₀, hcost₀, hbands⟩ := SmallCostAdjacentCriteria.exists_cost_interval hF heta hnonneg hlevel
  refine ⟨cost₀, hcost₀, fun cost hc hsmall => ?_⟩
  obtain ⟨u, w, δ, hb⟩ := hbands cost hc hsmall
  exact ⟨u, w, δ, hb, gain_isGreatest hF heta hc hnonneg hlevel hb,
    value_eq_incrementSum hF heta hc hnonneg hlevel hb⟩

/-- Exact adjacent reduction and its frequency identity on the same
positive interval. Frequency here is the actual atomic switching mass. -/
theorem exists_cost_interval_with_derivative {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost, 0 < cost → cost < cost₀ →
      ∃ u w δ : Fin N → ℝ, SmallCostAdjacentCriteria.Bands F eta level cost u w δ ∧
        BalancedPremium.value F N level (fun _ => 0) cost eta = incrementSum F eta level cost ∧
        HasDerivAt (fun c => BalancedPremium.value F N level (fun _ => 0) c eta)
          (-(∑ r, 2 / CycleNumerator.duration F (u r) (w r))) cost ∧
        -deriv (fun c => BalancedPremium.value F N level (fun _ => 0) c eta) cost =
          ∑ e, (AdjacentOccupation.switching F u w e).real univ := by
  obtain ⟨cost₀, hcost₀, hmain⟩ := exists_cost_interval hF heta hnonneg hlevel
  refine ⟨cost₀, hcost₀, fun cost hc hsmall => ?_⟩
  obtain ⟨u, w, δ, hb, _, heq⟩ := hmain cost hc hsmall
  have hevent : (fun c => BalancedPremium.value F N level (fun _ => 0) c eta) =ᶠ[𝓝 cost]
      incrementSum F eta level := by
    filter_upwards [eventually_gt_nhds hc, eventually_lt_nhds hsmall] with c hc' hs'
    obtain ⟨_, _, _, _, _, h⟩ := hmain c hc' hs'
    exact h
  have hd := (AdjacentCostDerivative.incrementSum_hasDerivAt hF heta hc hnonneg hlevel
    hb.optimal).congr_of_eventuallyEq hevent
  refine ⟨u, w, δ, hb, heq, hd, ?_⟩
  rw [hd.deriv, neg_neg]
  exact (AdjacentOccupation.total_switching_mass hF u w hb.optimal.positive hb.optimal.ordered).symm

end Switching.AdjacentMeasureValue
end
