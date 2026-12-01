import Switching.CompatibleBiasStrip
import Switching.CompatibleBiasRegularity
import Switching.RegularMeasureCertificate
import Switching.BalancedPremium

/-!
# The compatible three-label upper certificate for the original measure class

The six-root order and the manuscript's four area bounds supply every
analytic certificate condition. Its cutoff balance follows from the
constructed C2 approximations, so the upper bound applies to the original
compact-C2-balanced class and allows every direct switch. Attaining the
bound and the transverse transition are separate further connections.
-/

noncomputable section
namespace Switching.CompatibleMeasureCertificate
open Set Filter MeasureTheory
open CompatibleAreas CompatibleBias CompatibleBiasRegularity

def levels : Fin 3 → ℝ := ![1, 2, 3]

variable {F eta cost g k gamma a u zeta b beta : ℝ}

theorem generator_le_ae {μ : Measure ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hμ : μ ≪ volume.restrict (Ioi 0)) (i : Fin 3) :
    ∀ᵐ x ∂μ, GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i) x +
      GeneratorIdentity.reward eta (levels i) x ≤ g := by
  have hp := CompatibleBiasStrip.outer_peaks h
  fin_cases i
  · exact ActivePairBias.generator_lowerBias_le_ae h.parameter (by norm_num) (by norm_num)
      h.a_pos hp.1.le h.a_root hμ
  · filter_upwards [generator_middle_le_ae h hμ] with x hx
    change GeneratorIdentity.generator F (fun y => middle F eta g k gamma a beta y - cost) x +
      GeneratorIdentity.reward eta 2 x ≤ g
    rw [middle_shift_generator]
    exact hx
  · exact ActivePairBias.generator_upperBias_le_ae h.parameter (by norm_num) (by norm_num)
      h.b_pos hp.2.le h.b_root hμ

theorem certificate (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) :
    RegularMeasureCertificate.Certificate F cost g
      (fun i => GeneratorIdentity.reward eta (levels i))
      (bias F eta cost g k gamma a b beta) := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure h.parameter
  have hΓ : GammaMeasure.law F ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  refine ⟨bias_C1 h cost, fun i => bias_twice_differentiable_ae h cost i hΓ,
    fun i => bias_generator_integrable h cost i (GammaMeasure.integrable_id_law h.parameter) hΓ,
    fun i => GreenTruncatedMoments.reward_integrable h.parameter eta (levels i), ?_, ?_,
    generator_le_ae h hΓ⟩
  · intro i
    obtain ⟨K, hK, hb⟩ := bias_bounds h cost i
    exact ⟨K, hK, fun x hx => hb x hx.le⟩
  · intro i j x _
    exact CompatibleBiasStrip.all_switching_abs_le h hf i j x

/-- No cutoff-balance, regularity, or switching-strip assumption remains
beyond the manuscript's root-order and four actual-area hypotheses. -/
theorem objective_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta)
    (m : Fin 3 → Measure ℝ) (n : OccupationGap.Edge (Fin 3) → Measure ℝ)
    (hfeas : BalancedOccupation.Feasible F m n) :
    OccupationGap.objective m n (fun i => GeneratorIdentity.reward eta (levels i)) cost ≤ g := by
  apply (certificate h hf).objective_le h.parameter m n hfeas
  intro M i
  exact bias_cutoff_balance h cost hfeas i i M

theorem gain_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (p : BalancedPremium.Policy F 2) :
    BalancedPremium.gain levels (fun _ => 0) cost p eta ≤ g := by
  have hR : OccupationPremium.reward levels (fun _ => 0) id eta =
      fun i => GeneratorIdentity.reward eta (levels i) := by
    funext i x
    unfold OccupationPremium.reward GeneratorIdentity.reward
    dsimp only [id_eq]
    ring
  unfold BalancedPremium.gain
  rw [hR]
  exact objective_le h hf _ _ p.property

theorem value_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) :
    BalancedPremium.value F 2 levels (fun _ => 0) cost eta ≤ g := by
  have : Nonempty (BalancedPremium.Policy F 2) := BalancedPremium.policy_nonempty 2 h.parameter
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p, rfl⟩
  exact gain_le h hf p

end Switching.CompatibleMeasureCertificate
end
