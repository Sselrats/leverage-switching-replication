import Switching.AdjacentMeasureValue
import Switching.MenuFrictionlessValue
import Switching.PairSmallCostAsymptotic
import Switching.PairSharpSmallCost

/-!
# Finite-menu deficit identities for small-cost asymptotics

On the proved adjacent-reduction interval, the full menu deficit from the
actual frictionless Gamma envelope is exactly the sum of actual pair
deficits. Normalized limits can therefore be summed without differentiating
an asymptotic remainder or assuming an all-jump value identity.
-/

noncomputable section
namespace Switching.MenuSmallCostAsymptotic
open Set Filter MeasureTheory
open scoped Topology BigOperators
open SmallCostAdjacentLower

variable {N : ℕ}

def pairDeficit (F eta : ℝ) (level : Fin (N + 1) → ℝ) (cost : ℝ) (r : Fin N) : ℝ :=
  PairArea.curve F eta (level r.castSucc) (level r.succ) (crossing eta level r) -
    pairValue F eta level cost r

def totalDeficit (F eta : ℝ) (level : Fin (N + 1) → ℝ) (cost : ℝ) : ℝ :=
  (∫ x, MenuFrictionlessValue.envelope eta level x ∂GammaMeasure.law F) -
    BalancedPremium.value F N level (fun _ => 0) cost eta

theorem peakSum_sub_incrementSum (F eta : ℝ) (level : Fin (N + 1) → ℝ) (cost : ℝ) :
    MenuFrictionlessValue.peakSum F eta level - incrementSum F eta level cost =
      ∑ r, pairDeficit F eta level cost r := by
  unfold MenuFrictionlessValue.peakSum incrementSum pairDeficit
  simp only [Finset.sum_sub_distrib]
  ring

theorem totalDeficit_eq_sum {F eta cost : ℝ} {level : Fin (N + 1) → ℝ}
    {u w δ : Fin N → ℝ} (hF : 1 < F) (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ) :
    totalDeficit F eta level cost = ∑ r, pairDeficit F eta level cost r := by
  rw [totalDeficit, MenuFrictionlessValue.integral_envelope_eq_peakSum hF heta hnonneg hlevel,
    AdjacentMeasureValue.value_eq_incrementSum hF heta hc hnonneg hlevel hb]
  exact peakSum_sub_incrementSum F eta level cost

theorem eventually_totalDeficit_eq_sum {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), totalDeficit F eta level cost = ∑ r, pairDeficit F eta level cost r := by
  filter_upwards [SmallCostAdjacentCriteria.eventually_bands hF heta hnonneg hlevel,
    self_mem_nhdsWithin] with cost hbands hc
  obtain ⟨u, w, δ, hb⟩ := hbands
  exact totalDeficit_eq_sum hF heta hc hnonneg hlevel hb

theorem normalized_total_tendsto_of_pairs {F eta power : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (C : Fin N → ℝ)
    (hp : ∀ r, Tendsto (fun cost => pairDeficit F eta level cost r / cost ^ power)
      (𝓝[>] 0) (𝓝 (C r))) :
    Tendsto (fun cost => totalDeficit F eta level cost / cost ^ power)
      (𝓝[>] 0) (𝓝 (∑ r, C r)) := by
  apply (tendsto_finsetSum Finset.univ (fun r _ => hp r)).congr'
  filter_upwards [eventually_totalDeficit_eq_sum hF heta hnonneg hlevel] with cost heq
  rw [heq, Finset.sum_div]

/-- A normalized leading limit gives a little-o remainder. This lemma
does not strengthen that remainder to a larger power's big-O estimate. -/
theorem remainder_isLittleO_of_normalized_limit {D : ℝ → ℝ} {power C : ℝ}
    (ht : Tendsto (fun cost => D cost / cost ^ power) (𝓝[>] 0) (𝓝 C)) :
    Asymptotics.IsLittleO (𝓝[>] 0) (fun cost => D cost - C * cost ^ power)
      (fun cost => cost ^ power) := by
  have hz : ∀ᶠ cost in 𝓝[>] (0 : ℝ), cost ^ power = 0 → D cost - C * cost ^ power = 0 := by
    filter_upwards [self_mem_nhdsWithin] with cost hc
    intro hzero
    exact ((Real.rpow_pos_of_pos hc power).ne' hzero).elim
  apply Asymptotics.isLittleO_of_tendsto' hz
  have hs : Tendsto (fun cost => D cost / cost ^ power - C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using ht.sub_const C
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with cost hc
  rw [sub_div, mul_div_cancel_right₀ C (Real.rpow_pos_of_pos hc power).ne']

/-- The actual finite-menu coefficient is the sum over adjacent pairs. -/
def coefficient (F eta : ℝ) (level : Fin (N + 1) → ℝ) : ℝ :=
  ∑ r : Fin N, PairSmallCostAsymptotic.coefficient F eta (level r.castSucc) (level r.succ)

theorem pairDeficit_eq (F eta cost : ℝ) (level : Fin (N + 1) → ℝ) (r : Fin N) :
    pairDeficit F eta level cost r =
      PairSmallCostAsymptotic.deficit F eta (level r.castSucc) (level r.succ) cost := rfl

/-- The full original measure value has the manuscript's explicit leading
two-thirds coefficient, with no extra area or adjacent-reduction premises. -/
theorem totalDeficit_div_cost_pow_tendsto {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    Tendsto (fun cost => totalDeficit F eta level cost / cost ^ (2 / 3 : ℝ))
      (𝓝[>] 0) (𝓝 (coefficient F eta level)) := by
  apply normalized_total_tendsto_of_pairs hF heta hnonneg hlevel
  intro r
  exact PairSmallCostAsymptotic.deficit_div_cost_pow_tendsto hF heta
    (hnonneg r.castSucc) (hlevel Fin.castSucc_lt_succ)

/-- Leading expansion of the full measure value. The remainder is little-o
of cost^(2/3); a big-O of cost^(4/3) is a strictly stronger, separate claim. -/
theorem value_remainder_isLittleO {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    Asymptotics.IsLittleO (𝓝[>] 0)
      (fun cost => BalancedPremium.value F N level (fun _ => 0) cost eta -
        ((∫ x, MenuFrictionlessValue.envelope eta level x ∂GammaMeasure.law F) -
          coefficient F eta level * cost ^ (2 / 3 : ℝ)))
      (fun cost => cost ^ (2 / 3 : ℝ)) := by
  have h := (remainder_isLittleO_of_normalized_limit
    (totalDeficit_div_cost_pow_tendsto hF heta hnonneg hlevel)).neg_left
  convert h using 1
  ext cost
  unfold totalDeficit
  ring

/-- Finite summation preserves a sharp remainder once it has been proved
for every actual adjacent pair. The pair estimates remain explicit inputs. -/
theorem value_remainder_isBigO_of_pairs {F eta power : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hp : ∀ r : Fin N, Asymptotics.IsBigO (𝓝[>] 0)
      (fun cost => pairDeficit F eta level cost r -
        PairSmallCostAsymptotic.coefficient F eta (level r.castSucc) (level r.succ) *
          cost ^ (2 / 3 : ℝ)) (fun cost => cost ^ power)) :
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun cost => BalancedPremium.value F N level (fun _ => 0) cost eta -
        ((∫ x, MenuFrictionlessValue.envelope eta level x ∂GammaMeasure.law F) -
          coefficient F eta level * cost ^ (2 / 3 : ℝ)))
      (fun cost => cost ^ power) := by
  have hs := (Asymptotics.IsBigO.sum (s := Finset.univ) (fun r _ => hp r)).neg_left
  apply hs.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_totalDeficit_eq_sum hF heta hnonneg hlevel] with cost heq
  simp only [Finset.sum_apply]
  change -(∑ r, (pairDeficit F eta level cost r -
    PairSmallCostAsymptotic.coefficient F eta (level r.castSucc) (level r.succ) *
      cost ^ (2 / 3 : ℝ))) = _
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← heq]
  unfold totalDeficit coefficient
  ring

/-- The manuscript's full finite-menu expansion, including its sharp
four-thirds remainder, for the actual original balanced-measure value. -/
theorem value_remainder_isBigO {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level) :
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun cost => BalancedPremium.value F N level (fun _ => 0) cost eta -
        ((∫ x, MenuFrictionlessValue.envelope eta level x ∂GammaMeasure.law F) -
          coefficient F eta level * cost ^ (2 / 3 : ℝ)))
      (fun cost => cost ^ (4 / 3 : ℝ)) := by
  apply value_remainder_isBigO_of_pairs hF heta hnonneg hlevel
  intro r
  exact PairSharpSmallCost.deficit_remainder_isBigO hF heta
    (hnonneg r.castSucc) (hlevel Fin.castSucc_lt_succ)

end Switching.MenuSmallCostAsymptotic
end
