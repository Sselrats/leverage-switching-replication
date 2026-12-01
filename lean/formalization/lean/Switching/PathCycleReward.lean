import Switching.PathCycleOccupation

/-!
# The actual objective of the finite path occupation vector

The running reward of the explicit Green occupation measures telescopes
into the anchor's Gamma mean plus signed pair-residual integrals. The
normalized measure objective therefore equals that mean plus the actual
`CycleNumerator.numerator / duration`. The `k+1` intervention charge comes
from the explicit atomic switching measures, including the closing jump.

No exact-crossing equation is required of the ordered interior endpoints.
No stochastic realization, expected occupation, or long-run gain identity
is asserted; these are identities for the constructed feasible measures.
-/

noncomputable section
namespace Switching.PathCycleReward
open MeasureTheory Set Filter GreenOccupationKernel PathCycleOccupation
open scoped BigOperators ENNReal

variable {k : ℕ}

/-- The actual unnormalized running reward telescopes into the anchor reward
and the signed pair-residual integrals, without exact-crossing assumptions. -/
theorem raw_running_reward (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta : ℝ) (level : Fin (k + 1) → ℝ) :
    (∑ i, ∫ x, GeneratorIdentity.reward eta (level i) x ∂rawOccupation F entry crossing i) =
      duration F entry crossing * PairCost.meanReward eta (level 0) +
        ∑ i : Fin k, ∫ x in entry..crossing i,
          CycleNumerator.pairResidual F eta (level i.castSucc) (level i.succ) x := by
  let f : Fin (k + 1) → Measure ℝ := fun i => upwardMeasure F entry (boundary entry crossing i)
  let R : Fin (k + 1) → ℝ → ℝ := fun i => GeneratorIdentity.reward eta (level i)
  have hfint (i j : Fin (k + 1)) : Integrable (R i) (f j) :=
    integrable_upward hF he (entry_le_boundary entry crossing hentry j)
      (GreenTruncatedMoments.reward_integrable hF eta (level i))
  have hlint (i : Fin k) : Integrable (R i.succ) (leg F entry crossing i) := by
    apply integrable_upward hF (boundary_pos crossing he hentry i.succ)
      (by simpa only [boundary_castSucc] using
        boundary_antitone entry crossing hentry hcross (Fin.castSucc_le_succ i))
    exact GreenTruncatedMoments.reward_integrable hF eta (level i.succ)
  have hadd (i : Fin k) : leg F entry crossing i + f i.succ = f i.castSucc := by
    rw [add_comm]
    simpa only [f, leg, boundary_castSucc] using
      upward_add_adjacent hF he (entry_le_boundary entry crossing hentry i.succ)
        (boundary_antitone entry crossing hentry hcross (Fin.castSucc_le_succ i))
  have hleg (i : Fin k) :
      (∫ x, R i.succ x ∂leg F entry crossing i) =
        (∫ x, R i.succ x ∂f i.castSucc) - ∫ x, R i.succ x ∂f i.succ := by
    have hh := congrArg (fun μ : Measure ℝ => ∫ x, R i.succ x ∂μ) (hadd i)
    rw [integral_add_measure (hlint i) (hfint i.succ i.succ)] at hh
    linarith
  have hdint : Integrable (R 0) (downwardMeasure F entry (boundary entry crossing 0)) :=
    integrable_downward hF he (entry_le_boundary entry crossing hentry 0)
      (GreenTruncatedMoments.reward_integrable hF eta (level 0))
  have hanchor : (∫ x, R 0 x ∂downwardMeasure F entry (boundary entry crossing 0)) +
      (∫ x, R 0 x ∂f 0) = duration F entry crossing * PairCost.meanReward eta (level 0) := by
    have hh := congrArg (fun μ : Measure ℝ => ∫ x, R 0 x ∂μ)
      (upward_add_downward hF he (entry_le_boundary entry crossing hentry 0))
    rw [integral_add_measure (hfint 0 0) hdint, integral_smul_measure,
      ENNReal.toReal_ofReal (show 0 ≤ CycleNumerator.duration F entry (boundary entry crossing 0)
        from (duration_pos hk crossing hF he hentry).le), smul_eq_mul] at hh
    rw [show (∫ x, R 0 x ∂GammaMeasure.law F) = PairCost.meanReward eta (level 0) from
      StationaryAnchor.integral_reward_law hF eta (level 0)] at hh
    simpa only [duration, add_comm] using hh
  have hlast : (∫ x, R (Fin.last k) x ∂f (Fin.last k)) = 0 := by
    simp [f, upwardMeasure, upwardWeight]
  have hdiag : (∑ i : Fin k, ∫ x, R i.castSucc x ∂f i.castSucc) =
      (∫ x, R 0 x ∂f 0) + ∑ i : Fin k, ∫ x, R i.succ x ∂f i.succ := by
    calc
      _ = ∑ i, ∫ x, R i x ∂f i := by rw [Fin.sum_univ_castSucc, hlast, add_zero]
      _ = _ := Fin.sum_univ_succ _
  have hdelta (i : Fin k) :
      (∫ x in entry..crossing i,
        CycleNumerator.pairResidual F eta (level i.castSucc) (level i.succ) x) =
      (∫ x, R i.succ x ∂f i.castSucc) - ∫ x, R i.castSucc x ∂f i.castSucc := by
    have hi := GreenOccupationIdentities.integral_reward_difference_upward
      hF he (hentry i).le eta (level i.castSucc) (level i.succ)
    have h1 : Integrable (R i.succ) (upwardMeasure F entry (crossing i)) := by
      simpa only [f, boundary_castSucc] using hfint i.succ i.castSucc
    have h2 : Integrable (R i.castSucc) (upwardMeasure F entry (crossing i)) := by
      simpa only [f, boundary_castSucc] using hfint i.castSucc i.castSucc
    rw [integral_sub h1 h2] at hi
    simpa only [f, R, boundary_castSucc] using hi.symm
  change (∑ i, ∫ x, R i x ∂rawOccupation F entry crossing i) = _
  rw [Fin.sum_univ_succ]
  simp only [rawOccupation_zero, rawOccupation_succ]
  simp_rw [hleg, hdelta]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

/-- The original occupation-flow objective equals the advertised deterministic
cycle expression, with the actual `k+1` atomic switching measures. -/
theorem objective_eq (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) :
    OccupationGap.objective (occupation F entry crossing) (switching hk F entry crossing)
      (fun i => GeneratorIdentity.reward eta (level i)) cost =
      PairCost.meanReward eta (level 0) +
        CycleNumerator.numerator F eta cost
          (fun i : Fin k => level i.castSucc) (fun i : Fin k => level i.succ) crossing entry /
          duration F entry crossing := by
  unfold OccupationGap.objective occupation
  simp only [integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (duration_pos hk crossing hF he hentry).le, smul_eq_mul]
  rw [← Finset.mul_sum, raw_running_reward hk crossing hF he hentry hcross eta level,
    switching_mass hk crossing hF he hentry]
  simp only [CycleNumerator.numerator, Fintype.card_fin]
  field_simp [(duration_pos hk crossing hF he hentry).ne']
  ring

end Switching.PathCycleReward
end
