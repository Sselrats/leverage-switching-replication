import Switching.MenuSmallCostAsymptotic
import Switching.PhysicalValue

/-!
# Small-cost leading coefficient in physical units

The time and state changes give the factor theta*(kappa/theta)^(2/3).
Both values below are the actual physical balanced-measure suprema. No
identification with a stochastic control value is asserted.
-/

noncomputable section
namespace Switching.PhysicalSmallCostAsymptotic
open Set Filter Asymptotics
open scoped Topology

variable {N : ℕ}

def deficit (F theta kappa b : ℝ) (level : Fin (N + 1) → ℝ) (cost : ℝ) : ℝ :=
  PhysicalValue.value F theta kappa N level (fun _ => 0) 0 b -
    PhysicalValue.value F theta kappa N level (fun _ => 0) cost b

def coefficient (F theta kappa b : ℝ) (level : Fin (N + 1) → ℝ) : ℝ :=
  theta * (kappa / theta) ^ (2 / 3 : ℝ) *
    MenuSmallCostAsymptotic.coefficient F (b / theta) level

theorem deficit_scale {F theta kappa b cost : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hb : 0 < b) (hc : 0 ≤ cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    deficit F theta kappa b level cost =
      theta * MenuSmallCostAsymptotic.totalDeficit F (b / theta) level ((kappa / theta) * cost) := by
  unfold deficit
  rw [PhysicalValue.value_eq_normalized hF hθ hκ _ _ le_rfl,
    PhysicalValue.value_eq_normalized hF hθ hκ _ _ hc]
  simp only [zero_div, mul_zero]
  rw [MenuFrictionlessValue.value_zeroCost_eq_envelope hF (div_pos hb hθ) hnonneg hlevel]
  have he : kappa * cost / theta = (kappa / theta) * cost := by ring
  rw [he, MenuSmallCostAsymptotic.totalDeficit, mul_sub]

theorem positive_scale_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun cost : ℝ => a * cost) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hid : Tendsto (fun cost : ℝ => cost) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using hid.const_mul a
  · filter_upwards [self_mem_nhdsWithin] with cost hc
    exact mul_pos ha hc

theorem deficit_div_cost_pow_tendsto {F theta kappa b : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hb : 0 < b)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    Tendsto (fun cost => deficit F theta kappa b level cost / cost ^ (2 / 3 : ℝ))
      (𝓝[>] 0) (𝓝 (coefficient F theta kappa b level)) := by
  have ha := div_pos hκ hθ
  have ht := (MenuSmallCostAsymptotic.totalDeficit_div_cost_pow_tendsto hF
    (div_pos hb hθ) hnonneg hlevel).comp (positive_scale_tendsto ha)
  have hs := ht.const_mul (theta * (kappa / theta) ^ (2 / 3 : ℝ))
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with cost hc
  rw [deficit_scale hF hθ hκ hb hc.le hnonneg hlevel]
  dsimp only [Function.comp_apply]
  rw [Real.mul_rpow ha.le hc.le]
  have hpow : (kappa / theta) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp

theorem value_remainder_isLittleO {F theta kappa b : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hb : 0 < b)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    IsLittleO (𝓝[>] 0)
      (fun cost => PhysicalValue.value F theta kappa N level (fun _ => 0) cost b -
        (PhysicalValue.value F theta kappa N level (fun _ => 0) 0 b -
          coefficient F theta kappa b level * cost ^ (2 / 3 : ℝ)))
      (fun cost => cost ^ (2 / 3 : ℝ)) := by
  have h := (MenuSmallCostAsymptotic.remainder_isLittleO_of_normalized_limit
    (deficit_div_cost_pow_tendsto hF hθ hκ hb hnonneg hlevel)).neg_left
  convert h using 1
  ext cost
  unfold deficit
  ring

/-- The sharp normalized remainder transports through the actual physical
value identity, including the kappa time factor in the coefficient. -/
theorem value_remainder_isBigO {F theta kappa b : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) (hb : 0 < b)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    IsBigO (𝓝[>] 0)
      (fun cost => PhysicalValue.value F theta kappa N level (fun _ => 0) cost b -
        (PhysicalValue.value F theta kappa N level (fun _ => 0) 0 b -
          coefficient F theta kappa b level * cost ^ (2 / 3 : ℝ)))
      (fun cost => cost ^ (4 / 3 : ℝ)) := by
  have ha := div_pos hκ hθ
  have ht := ((MenuSmallCostAsymptotic.value_remainder_isBigO hF (div_pos hb hθ)
    hnonneg hlevel).comp_tendsto (positive_scale_tendsto ha)).const_mul_left theta
  have hscale : IsBigO (𝓝[>] (0 : ℝ))
      (fun cost => ((kappa / theta) * cost) ^ (4 / 3 : ℝ))
      (fun cost => cost ^ (4 / 3 : ℝ)) := by
    apply (isBigO_const_mul_self ((kappa / theta) ^ (4 / 3 : ℝ))
      (fun cost : ℝ => cost ^ (4 / 3 : ℝ)) (𝓝[>] 0)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with cost hc
    exact (Real.mul_rpow ha.le hc.le).symm
  apply (ht.trans hscale).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with cost hc
  rw [PhysicalValue.value_eq_normalized hF hθ hκ _ _ hc.le,
    PhysicalValue.value_eq_normalized hF hθ hκ _ _ le_rfl]
  simp only [zero_div, mul_zero, Function.comp_apply]
  rw [MenuFrictionlessValue.value_zeroCost_eq_envelope hF (div_pos hb hθ) hnonneg hlevel]
  have he : kappa * cost / theta = (kappa / theta) * cost := by ring
  rw [he, Real.mul_rpow ha.le hc.le]
  unfold coefficient
  ring

end Switching.PhysicalSmallCostAsymptotic
end
