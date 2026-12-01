import Switching.GeneralPairActiveRoots

/-!
# Inverting a three-halves area law

This is an elementary real-variable conversion for the small-cost proof.
It does not assume or assert the actual area asymptotic: once that limit is
proved, the actual equation H=2 cost yields the two-thirds deficit limit.
-/

noncomputable section
namespace Switching.CubicAreaInversion
open Set Filter
open scoped Topology

theorem mul_sqrt_eq_rpow {D : ℝ} (hD : 0 < D) : D * Real.sqrt D = D ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hD, Real.rpow_one]

theorem normalized_deficit_eq {D cost : ℝ} (hD : 0 ≤ D) (hc : 0 ≤ cost) :
    D / cost ^ (2 / 3 : ℝ) = (D ^ (3 / 2 : ℝ) / cost) ^ (2 / 3 : ℝ) := by
  rw [Real.div_rpow (Real.rpow_nonneg hD _) hc, ← Real.rpow_mul hD]
  norm_num

theorem deficit_limit_of_area_ratio {D H : ℝ → ℝ} {K : ℝ}
    (hK : 0 < K) (hD : ∀ᶠ cost in 𝓝[>] (0 : ℝ), 0 < D cost)
    (heq : ∀ᶠ cost in 𝓝[>] (0 : ℝ), H cost = 2 * cost)
    (harea : Tendsto (fun cost => H cost / (D cost) ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 K)) :
    Tendsto (fun cost => D cost / cost ^ (2 / 3 : ℝ)) (𝓝[>] 0)
      (𝓝 ((2 / K) ^ (2 / 3 : ℝ))) := by
  have hinv := (tendsto_const_nhds (x := (2 : ℝ))).div harea hK.ne'
  have hratio : Tendsto (fun cost => (D cost) ^ (3 / 2 : ℝ) / cost) (𝓝[>] 0) (𝓝 (2 / K)) := by
    apply hinv.congr'
    filter_upwards [hD, heq, self_mem_nhdsWithin] with cost hd he hc
    change 2 / (H cost / D cost ^ (3 / 2 : ℝ)) = D cost ^ (3 / 2 : ℝ) / cost
    rw [he]
    have hpow := Real.rpow_pos_of_pos hd (3 / 2 : ℝ)
    field_simp
  have hpower := hratio.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3))
  apply hpower.congr'
  filter_upwards [hD, self_mem_nhdsWithin] with cost hd hc
  exact (normalized_deficit_eq hd.le hc.le).symm

theorem deficit_limit_of_sqrt_area_ratio {D H : ℝ → ℝ} {K : ℝ}
    (hK : 0 < K) (hD : ∀ᶠ cost in 𝓝[>] (0 : ℝ), 0 < D cost)
    (heq : ∀ᶠ cost in 𝓝[>] (0 : ℝ), H cost = 2 * cost)
    (harea : Tendsto (fun cost => H cost / (D cost * Real.sqrt (D cost))) (𝓝[>] 0) (𝓝 K)) :
    Tendsto (fun cost => D cost / cost ^ (2 / 3 : ℝ)) (𝓝[>] 0)
      (𝓝 ((2 / K) ^ (2 / 3 : ℝ))) := by
  apply deficit_limit_of_area_ratio hK hD heq
  apply harea.congr'
  filter_upwards [hD] with cost hd
  rw [mul_sqrt_eq_rpow hd]

/-- The printed coefficient is positive for a nondegenerate peak and
positive flux. Its cube is a useful exact algebraic normalization. -/
def coefficient (A q : ℝ) : ℝ := (3 / 2 : ℝ) * q ^ (2 / 3 : ℝ) * (A / 3) ^ (1 / 3 : ℝ)

theorem coefficient_pos {A q : ℝ} (hA : 0 < A) (hq : 0 < q) : 0 < coefficient A q := by
  unfold coefficient
  positivity

theorem coefficient_cube {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) :
    coefficient A q ^ 3 = 9 * A * q ^ 2 / 8 := by
  have hq3 : (q ^ (2 / 3 : ℝ)) ^ 3 = q ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    norm_num
  have hA3 : ((A / 3) ^ (1 / 3 : ℝ)) ^ 3 = A / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hA (by norm_num))]
    norm_num
  simp only [coefficient, mul_pow, hq3, hA3]
  ring

theorem inverted_coefficient_eq {A q : ℝ} (hA : 0 < A) (hq : 0 < q) :
    (2 / (4 / (3 * q * Real.sqrt (A / 2)))) ^ (2 / 3 : ℝ) = coefficient A q := by
  have hbase : (0 : ℝ) ≤ 3 * q * Real.sqrt (A / 2) / 2 := by positivity
  have he : (2 : ℝ) / (4 / (3 * q * Real.sqrt (A / 2))) = 3 * q * Real.sqrt (A / 2) / 2 := by
    field_simp
    norm_num
  rw [he]
  apply (pow_left_inj₀ (Real.rpow_nonneg hbase _) (coefficient_pos hA hq).le (by decide : 3 ≠ 0)).mp
  have hp : ((3 * q * Real.sqrt (A / 2) / 2) ^ (2 / 3 : ℝ)) ^ 3 =
      (3 * q * Real.sqrt (A / 2) / 2) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    norm_num
  rw [hp, coefficient_cube hA.le hq.le, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg hA.le (by norm_num))]
  ring

/-- Bounds indexed by an arbitrarily small positive parameter determine a
limit. The size of the eventual neighborhood may depend on that parameter. -/
theorem limit_of_parameter_bounds {f lower upper : ℝ → ℝ} {K E : ℝ}
    (hE : 0 < E) (hl : Tendsto lower (𝓝[>] 0) (𝓝 K))
    (hu : Tendsto upper (𝓝[>] 0) (𝓝 K))
    (hbound : ∀ ε, 0 < ε → ε < E → ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      lower ε ≤ f cost ∧ f cost ≤ upper ε) :
    Tendsto f (𝓝[>] 0) (𝓝 K) := by
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < E := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hE).filter_mono nhdsWithin_le_nhds] with ε hpos hlt
    exact ⟨hpos, hlt⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨ε, hε, hla⟩ := (he.and (hl.eventually (eventually_gt_nhds ha))).exists
    exact (hbound ε hε.1 hε.2).mono fun _ h => hla.trans_le h.1
  · intro b hb
    obtain ⟨ε, hε, hub⟩ := (he.and (hu.eventually (eventually_lt_nhds hb))).exists
    exact (hbound ε hε.1 hε.2).mono fun _ h => h.2.trans_lt hub

end Switching.CubicAreaInversion
end
