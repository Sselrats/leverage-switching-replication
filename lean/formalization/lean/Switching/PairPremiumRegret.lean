import Switching.PairPremiumRegularity

/-!
# Quadratic premium regret for an actual fixed nominal pair band

On any closed interval of active premiums, the actual pair value has a
bounded second derivative. The mean value theorem supplies a Lipschitz
bound for its first derivative, and the actual nominal band optimizer
then has uniformly quadratic deployment regret. No endpoint regularity,
curvature bound, or Lipschitz hypothesis is supplied externally.

These are results for the original two-label balanced-measure class.
Full-menu equality and stochastic realization remain separate questions.
-/

noncomputable section
namespace Switching.PairPremiumRegret
open Set Filter MeasureTheory
open scoped Topology
open PairPremiumRegularity

/-- The canonical active band as an actual feasible occupation/switching vector. -/
def nominalPolicy {F cost i j nominal : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j nominal) : BalancedPremium.Policy F 1 :=
  PairBandValue.policy hF (roots_spec hF hc hi hij ha).1
    ((roots_spec hF hc hi hij ha).2.1.trans (roots_spec hF hc hi hij ha).2.2.1)

theorem nominalPolicy_gain_eq_value {F cost i j nominal : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j nominal) :
    BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) cost
      (nominalPolicy hF hc hi hij ha) nominal = value F cost i j nominal := by
  have hs := roots_spec hF hc hi hij ha
  rw [nominalPolicy, ← PairBandValue.objective_eq_policy_gain hF hs.1 (hs.2.1.trans hs.2.2.1)]
  exact PairBandValue.objective_eq_of_roots hF ha.1 hij (by linarith)
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2

theorem nominalPolicy_meanLeverage {F cost i j nominal : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j nominal) :
    BalancedPremium.meanLeverage (nominalPolicy hF hc hi hij ha) (PairBandValue.levels i j) =
      deriv (value F cost i j) nominal :=
  (value_deriv_eq_meanLeverage hF hc hi hij ha).symm

theorem actual_regret_eq {F cost i j nominal : ℝ} (hF : 1 < F) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j) (ha : Active F cost i j nominal) (premium : ℝ) :
    value F cost i j premium -
      BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) cost
        (nominalPolicy hF hc hi hij ha) premium =
      Premium.regret (value F cost i j) (value F cost i j nominal)
        (BalancedPremium.meanLeverage (nominalPolicy hF hc hi hij ha) (PairBandValue.levels i j))
        nominal premium := by
  rw [BalancedPremium.gain_affine hF _ _ _ _ nominal premium,
    nominalPolicy_gain_eq_value hF hc hi hij ha]
  unfold Premium.regret
  ring

/-- The derivative bound is derived from actual curvature on the compact
interval and the real mean value theorem. -/
theorem exists_derivative_lipschitz_bound {F cost i j a b : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : ∀ premium ∈ Icc a b, Active F cost i j premium) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |deriv (value F cost i j) x - deriv (value F cost i j) y| ≤ C * |x - y| := by
  obtain ⟨C, hC, hbound⟩ := curvature_bound_on_compact hF hc hi hij isCompact_Icc ha
  have hdiff : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv (value F cost i j)) x :=
    fun x hx => (value_second_hasDerivAt hF hc hi hij (ha x hx)).1.differentiableAt
  have hnorm : ∀ x ∈ Icc a b, ‖deriv (deriv (value F cost i j)) x‖ ≤ C := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_pos (hbound x hx).1]
    exact (hbound x hx).2
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdiff hnorm hy hx

/-- One constant works simultaneously for every nominal optimizer and every
deployment premium in the same closed active interval, in either order. -/
theorem exists_uniform_quadratic_regret_bound {F cost i j a b : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : ∀ premium ∈ Icc a b, Active F cost i j premium) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ nominal (hnominal : nominal ∈ Icc a b), ∀ premium ∈ Icc a b,
      0 ≤ value F cost i j premium -
        BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) cost
          (nominalPolicy hF hc hi hij (ha nominal hnominal)) premium ∧
      value F cost i j premium -
        BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) cost
          (nominalPolicy hF hc hi hij (ha nominal hnominal)) premium ≤
        C * (premium - nominal) ^ 2 / 2 := by
  obtain ⟨C, hC, hLip⟩ := exists_derivative_lipschitz_bound hF hc hi hij ha
  refine ⟨C, hC, ?_⟩
  intro nominal hnominal premium hpremium
  have hsub := uIcc_subset_Icc hnominal hpremium
  have hsupport := BalancedPremium.optimizer_isSupportingSlope hF
    (PairBandValue.levels i j) (fun _ => 0) hc.le
    (nominalPolicy hF hc hi hij (ha nominal hnominal)) nominal
    (nominalPolicy_gain_eq_value hF hc hi hij (ha nominal hnominal))
  rw [actual_regret_eq hF hc hi hij (ha nominal hnominal)]
  exact PremiumCurvature.supporting_regret_quadratic_bound_real hC hsupport
    (fun x hx => (value_hasDerivAt hF hc hi hij (ha x (hsub hx))).differentiableAt.differentiableWithinAt)
    (value_hasDerivAt hF hc hi hij (ha nominal hnominal)).differentiableAt
    (fun x hx y hy => hLip x (hsub hx) y (hsub hy))

theorem exists_quadratic_regret_bound {F cost i j a b nominal : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : ∀ premium ∈ Icc a b, Active F cost i j premium) (hnominal : nominal ∈ Icc a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ premium ∈ Icc a b,
      0 ≤ value F cost i j premium -
        BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) cost
          (nominalPolicy hF hc hi hij (ha nominal hnominal)) premium ∧
      value F cost i j premium -
        BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) cost
          (nominalPolicy hF hc hi hij (ha nominal hnominal)) premium ≤
        C * (premium - nominal) ^ 2 / 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_quadratic_regret_bound hF hc hi hij ha
  exact ⟨C, hC, hbound nominal hnominal⟩

/-- Transport the same actual normalized nominal vector to physical state
and time units. -/
def physicalNominalPolicy {F theta kappa cost i j nominal : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j)
    (ha : Active F (kappa * cost / theta) i j (nominal / theta)) :
    PhysicalValue.Vector F theta kappa 1 :=
  PhysicalValue.toPhysical theta kappa hθ hκ
    (nominalPolicy hF (div_pos (mul_pos hκ hc) hθ) hi hij ha)

theorem physicalNominalPolicy_gain_eq_value {F theta kappa cost i j nominal : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j)
    (ha : Active F (kappa * cost / theta) i j (nominal / theta)) :
    PhysicalValue.gain (PairBandValue.levels i j) (fun _ => 0) cost
      (physicalNominalPolicy hF hθ hκ hc hi hij ha) nominal =
      PhysicalValue.value F theta kappa 1 (PairBandValue.levels i j) (fun _ => 0) cost nominal := by
  rw [physicalNominalPolicy, PhysicalValue.gain_toPhysical hθ hκ,
    PhysicalValue.value_eq_normalized hF hθ hκ _ _ hc.le]
  simp only [zero_div]
  rw [nominalPolicy_gain_eq_value hF (div_pos (mul_pos hκ hc) hθ) hi hij ha]
  rfl

theorem physical_actual_regret_eq {F theta kappa cost i j nominal : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j)
    (ha : Active F (kappa * cost / theta) i j (nominal / theta)) (premium : ℝ) :
    PhysicalValue.value F theta kappa 1 (PairBandValue.levels i j) (fun _ => 0) cost premium -
      PhysicalValue.gain (PairBandValue.levels i j) (fun _ => 0) cost
        (physicalNominalPolicy hF hθ hκ hc hi hij ha) premium =
      theta * (value F (kappa * cost / theta) i j (premium / theta) -
        BalancedPremium.gain (PairBandValue.levels i j) (fun _ => 0) (kappa * cost / theta)
          (nominalPolicy hF (div_pos (mul_pos hκ hc) hθ) hi hij ha) (premium / theta)) := by
  rw [physicalNominalPolicy, PhysicalValue.gain_toPhysical hθ hκ,
    PhysicalValue.value_eq_normalized hF hθ hκ _ _ hc.le]
  simp only [zero_div, value]
  ring

/-- Physical deployment regret, with activity checked at `premium / theta`
and normalized switching cost `kappa * cost / theta`. -/
theorem exists_physical_quadratic_regret_bound {F theta kappa cost i j a b nominal : ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hc : 0 < cost)
    (hi : 0 ≤ i) (hij : i < j)
    (ha : ∀ premium ∈ Icc a b, Active F (kappa * cost / theta) i j (premium / theta))
    (hnominal : nominal ∈ Icc a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ premium ∈ Icc a b,
      0 ≤ PhysicalValue.value F theta kappa 1 (PairBandValue.levels i j) (fun _ => 0) cost premium -
        PhysicalValue.gain (PairBandValue.levels i j) (fun _ => 0) cost
          (physicalNominalPolicy hF hθ hκ hc hi hij (ha nominal hnominal)) premium ∧
      PhysicalValue.value F theta kappa 1 (PairBandValue.levels i j) (fun _ => 0) cost premium -
        PhysicalValue.gain (PairBandValue.levels i j) (fun _ => 0) cost
          (physicalNominalPolicy hF hθ hκ hc hi hij (ha nominal hnominal)) premium ≤
        C * (premium - nominal) ^ 2 / 2 := by
  have hnc : 0 < kappa * cost / theta := div_pos (mul_pos hκ hc) hθ
  have hactive : ∀ eta ∈ Icc (a / theta) (b / theta), Active F (kappa * cost / theta) i j eta := by
    intro eta hη
    have hm : theta * eta ∈ Icc a b := by
      constructor
      · simpa only [mul_comm] using (div_le_iff₀ hθ).mp hη.1
      · simpa only [mul_comm] using (le_div_iff₀ hθ).mp hη.2
    have heq : theta * eta / theta = eta := by field_simp
    simpa only [heq] using ha (theta * eta) hm
  have hnom : nominal / theta ∈ Icc (a / theta) (b / theta) :=
    ⟨(div_le_div_iff_of_pos_right hθ).2 hnominal.1,
      (div_le_div_iff_of_pos_right hθ).2 hnominal.2⟩
  obtain ⟨C, hC, hbound⟩ := exists_quadratic_regret_bound hF hnc hi hij hactive hnom
  refine ⟨C / theta, div_nonneg hC hθ.le, ?_⟩
  intro premium hpremium
  have hp : premium / theta ∈ Icc (a / theta) (b / theta) :=
    ⟨(div_le_div_iff_of_pos_right hθ).2 hpremium.1,
      (div_le_div_iff_of_pos_right hθ).2 hpremium.2⟩
  have hr := hbound (premium / theta) hp
  rw [physical_actual_regret_eq hF hθ hκ hc hi hij (ha nominal hnominal)]
  refine ⟨mul_nonneg hθ.le hr.1, ?_⟩
  calc
    _ ≤ theta * (C * (premium / theta - nominal / theta) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hr.2 hθ.le
    _ = C / theta * (premium - nominal) ^ 2 / 2 := by
      field_simp

end Switching.PairPremiumRegret
end
