import Switching.AdjacentHuberGenerator
import Switching.RegularMeasureCertificate

/-!
# The complete analytic adjacent certificate

Actual small-cost band criteria supply every analytic certificate field:
C1 regularity, AE generator inequality, integrability, linear growth and the
strip for all direct jumps. The upper bound in this module still displays
the cutoff-balance input; the explicit approximation module discharges it.
-/

noncomputable section
namespace Switching.AdjacentMeasureCertificate
open Set Filter MeasureTheory
open scoped BigOperators
open SmallCostAdjacentLower

variable {N : ℕ}

theorem certificate {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hcost : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ) :
    RegularMeasureCertificate.Certificate F cost (incrementSum F eta level cost)
      (fun k => GeneratorIdentity.reward eta (level k))
      (AdjacentHuberFamily.bias F eta cost level (pairValue F eta level cost) u w) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hΓ : GammaMeasure.law F ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  have hp := hb.pairBand hF heta hcost hnonneg hlevel
  refine ⟨AdjacentHuberFamily.bias_C1 hF hcost hb.roots,
    AdjacentHuberGenerator.bias_twice_differentiable_ae hF hcost hp hb.optimal.separated hΓ,
    AdjacentHuberGenerator.bias_generator_integrable hF hcost hp hb.optimal.separated
      (GammaMeasure.integrable_id_law hF) hΓ,
    fun k => GreenTruncatedMoments.reward_integrable hF eta (level k), ?_, ?_,
    AdjacentHuberGenerator.criteria_generator_le_ae hF heta hcost hnonneg hlevel hb hΓ⟩
  · intro k
    obtain ⟨K, hK, hbound⟩ := AdjacentHuberFamily.bias_bounds hF hcost hb.roots k
    exact ⟨K, hK, fun x hx => hbound x hx.le⟩
  · intro k l x _
    rw [abs_le]
    constructor
    · have h := AdjacentHuberFamily.all_jump_inequality hcost hp hb.optimal.separated l k x
      linarith
    · exact AdjacentHuberFamily.all_jump_inequality hcost hp hb.optimal.separated k l x

theorem objective_le_of_cutoff_balances {F eta cost : ℝ} {level : Fin (N + 1) → ℝ}
    {u w δ : Fin N → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hcost : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (m : Fin (N + 1) → Measure ℝ) (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    (hf : BalancedOccupation.Feasible F m n)
    (htests : ∀ M k, CompactBalance.labelBalance F m n k
      (fun x => SmoothCutoff.cutoff M x *
        AdjacentHuberFamily.bias F eta cost level (pairValue F eta level cost) u w k x) = 0) :
    OccupationGap.objective m n (fun k => GeneratorIdentity.reward eta (level k)) cost ≤
      incrementSum F eta level cost :=
  (certificate hF heta hcost hnonneg hlevel hb).objective_le hF m n hf htests

end Switching.AdjacentMeasureCertificate
end
