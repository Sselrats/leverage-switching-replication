import Switching.CompactBalanceExtension

/-!
# An attained anchor optimum for the Gamma-marginal measure problem

All occupation is assigned to the anchor label and every switching measure
is zero. The explicit Gamma weak-stationarity identity proves feasibility.
Above the finite-path threshold the existing certificate proves that this
concrete vector maximizes the measure objective.

This is attainment within the explicitly Gamma-marginal compact-balanced
measure class. It is not a construction of a stationary CIR process or a
proof that every stochastic policy has such an occupation vector.
-/

noncomputable section
namespace Switching.StationaryAnchor
open MeasureTheory Set
open scoped BigOperators

def occupation (N : ℕ) (F : ℝ) (i : Fin (N + 1)) : Measure ℝ :=
  if i = 0 then GammaMeasure.law F else 0

def switching (N : ℕ) : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ := fun _ => 0

def GammaFeasible {N : ℕ} (F : ℝ) (m : Fin (N + 1) → Measure ℝ)
    (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ) : Prop :=
  (∑ i, m i = GammaMeasure.law F) ∧
    (∀ e, IsFiniteMeasure (n e)) ∧
    (∀ e, ∀ᵐ x ∂n e, 0 < x) ∧ CompactBalance.Satisfies F m n

theorem occupation_sum (N : ℕ) (F : ℝ) :
    ∑ i, occupation N F i = GammaMeasure.law F := by simp [occupation]

theorem satisfies (N : ℕ) {F : ℝ} (hF : 1 < F) :
    CompactBalance.Satisfies F (occupation N F) (switching N) := by
  intro i φ
  unfold CompactBalance.labelBalance
  simp only [switching, integral_zero_measure, ite_self, Finset.sum_const_zero, add_zero, sub_zero]
  by_cases hi : i = 0
  · simp only [occupation, hi, ite_true]
    exact GammaStationarity.integral_generator_eq_zero hF φ.smooth φ.compact φ.positive
  · simp only [occupation, hi, ite_false, integral_zero_measure]

theorem feasible (N : ℕ) {F : ℝ} (hF : 1 < F) :
    GammaFeasible F (occupation N F) (switching N) :=
  ⟨occupation_sum N F, fun _ => by change IsFiniteMeasure (0 : Measure ℝ); infer_instance,
    fun _ => by simp [switching], satisfies N hF⟩

theorem integral_reward_law {F : ℝ} (hF : 1 < F) (eta a : ℝ) :
    (∫ x, GeneratorIdentity.reward eta a x ∂GammaMeasure.law F) = PairCost.meanReward eta a := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hi := GammaMeasure.integrable_id_law hF
  unfold GeneratorIdentity.reward
  rw [integral_sub (integrable_const _) ((hi.const_mul (a ^ 2)).div_const 2)]
  rw [integral_div, integral_const_mul (a ^ 2) (fun x : ℝ => x), GammaMeasure.integral_id_law hF]
  simp [PairCost.meanReward]

theorem objective_eq_anchor (N : ℕ) {F : ℝ} (hF : 1 < F)
    (eta cost : ℝ) (level : ℕ → ℝ) :
    OccupationGap.objective (occupation N F) (switching N)
      (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost =
      PairCost.meanReward eta (level 0) := by
  unfold OccupationGap.objective
  simp only [switching, measureReal_zero_apply, Finset.sum_const_zero, mul_zero, sub_zero]
  have heq : ∀ i : Fin (N + 1),
      (∫ x, GeneratorIdentity.reward eta (level i) x ∂occupation N F i) =
      if i = 0 then PairCost.meanReward eta (level 0) else 0 := by
    intro i
    by_cases hi : i = 0
    · subst i
      simpa only [occupation, ite_true, Fin.val_zero] using integral_reward_law hF eta (level 0)
    · simp only [occupation, hi, ite_false, integral_zero_measure]
  simp only [heq]
  simp

/-- The concrete zero-switch vector maximizes the original integral objective
within the full finite-measure class with a fixed Gamma marginal. -/
theorem objective_le_anchor_of_feasible
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (m : Fin (N + 1) → Measure ℝ) (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ)
    (hf : GammaFeasible F m n) :
    OccupationGap.objective m n (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost ≤
      OccupationGap.objective (occupation N F) (switching N)
        (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost := by
  have : ∀ e, IsFiniteMeasure (n e) := hf.2.1
  rw [objective_eq_anchor N hF]
  exact CompactBalanceExtension.objective_le_anchor_of_compactBalance m hf.1 n hf.2.2.1
    hf.2.2.2 hF heta horder hpremium hcost

theorem anchor_isGreatest
    {F eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost) :
    IsGreatest {g : ℝ | ∃ (m : Fin (N + 1) → Measure ℝ)
      (n : OccupationGap.Edge (Fin (N + 1)) → Measure ℝ), GammaFeasible F m n ∧
        OccupationGap.objective m n
          (fun i : Fin (N + 1) => GeneratorIdentity.reward eta (level i)) cost = g}
      (PairCost.meanReward eta (level 0)) := by
  refine ⟨⟨occupation N F, switching N, feasible N hF, objective_eq_anchor N hF eta cost level⟩, ?_⟩
  rintro g ⟨m, n, hf, rfl⟩
  simpa only [objective_eq_anchor N hF] using
    objective_le_anchor_of_feasible hF heta horder hpremium hcost m n hf

end Switching.StationaryAnchor
end
