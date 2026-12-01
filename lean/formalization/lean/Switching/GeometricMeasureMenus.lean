import Switching.MeasureThreshold
import Switching.BalancedMenuValue
import Switching.SubmenuThreshold
import Switching.SubmenuReindex
import Switching.SubmenuMeasureValue

/-!
# Actual measure values of geometric menus

This file connects the explicit geometric-menu path separation with the
original balanced-measure objective. Natural-number path indices are kept
in bijection with the actual finite labels, including submenus which omit
the original anchor. No stochastic policy identification is asserted.
-/

noncomputable section
namespace Switching.GeometricMeasureMenus
open MeasureTheory Set Filter
open scoped Topology

def indices {N : ℕ} (S : Finset (Fin (N + 1))) : Finset ℕ :=
  S.map ⟨Fin.val, Fin.val_injective⟩

theorem mem_indices_iff {N j : ℕ} {S : Finset (Fin (N + 1))} :
    j ∈ indices S ↔ ∃ i ∈ S, i.val = j := by
  simp only [indices, Finset.mem_map, Function.Embedding.coeFn_mk]

theorem indices_card {N : ℕ} (S : Finset (Fin (N + 1))) :
    (indices S).card = S.card := Finset.card_map _

theorem indices_subset {N : ℕ} (S : Finset (Fin (N + 1))) :
    indices S ⊆ Finset.range (N + 1) := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := mem_indices_iff.mp hj
  exact Finset.mem_range.mpr i.isLt

theorem indices_proper {N : ℕ} {S : Finset (Fin (N + 1))}
    (hS : S ⊂ Finset.univ) : indices S ⊂ Finset.range (N + 1) := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨indices_subset S, ?_⟩
  intro heq
  have hc := Finset.card_lt_card hS
  have hi := indices_card S
  rw [heq, Finset.card_range] at hi
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Lift an increasing enumeration of the natural indices into the actual
full label type, without changing its values. -/
def inclusion {N d : ℕ} (S : Finset (Fin (N + 1))) (e : Fin (d + 1) ↪o ℕ)
    (hmem : ∀ i, e i ∈ indices S) : Fin (d + 1) ↪ Fin (N + 1) where
  toFun i := ⟨e i, Finset.mem_range.mp (indices_subset S (hmem i))⟩
  inj' _ _ h := e.injective (congrArg Fin.val h)

theorem inclusion_range {N d : ℕ} (S : Finset (Fin (N + 1))) (e : Fin (d + 1) ↪o ℕ)
    (hmem : ∀ i, e i ∈ indices S) (hrange : Set.range e = (indices S : Set ℕ)) :
    Set.range (inclusion S e hmem) = (S : Set (Fin (N + 1))) := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj, heq⟩ := mem_indices_iff.mp (hmem i)
    have he : inclusion S e hmem i = j := Fin.ext heq.symm
    simpa only [he, Finset.mem_coe] using hj
  · intro hj
    have hm : j.val ∈ indices S := mem_indices_iff.mpr ⟨j, hj, rfl⟩
    have hr : j.val ∈ Set.range e := hrange.symm ▸ hm
    obtain ⟨i, hi⟩ := hr
    exact ⟨i, Fin.ext hi⟩

def value (F eta R cost : ℝ) (N : ℕ) (S : Finset (Fin (N + 1))) : ℝ :=
  BalancedMenuValue.value F (fun i : Fin (N + 1) => GeometricMenu.level eta R i)
    (fun _ => 0) cost eta S

theorem meanReward_le_peak (eta a : ℝ) :
    PairCost.meanReward eta a ≤ PairCost.meanReward eta eta := by
  unfold PairCost.meanReward
  nlinarith [sq_nonneg (a - eta)]

theorem full_value_gt_anchor {F eta R cost : ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R) (hcost : 0 ≤ cost)
    (hbelow : cost < GeometricMenu.pathThreshold F eta R N) :
    PairCost.meanReward eta eta < value F eta R cost N Finset.univ := by
  unfold value
  rw [BalancedMenuValue.value_univ_eq_balancedPremium]
  have hp : eta < (GeometricMenu.level eta R 0 + GeometricMenu.level eta R 1) / 2 := by
    simp only [GeometricMenu.level]
    linarith
  exact MeasureThreshold.anchor_lt_value_of_below hF heta
    (fun i j hij _ => GeometricMenu.level_strictMono eta hR hij) hp hcost hbelow

/-- Once the common cost dominates the actual all-start submenu threshold,
the submenu value is the mean reward at its own smallest retained label.
The singleton case is handled directly, without an artificial low-premium
condition involving a second label outside the menu. -/
theorem submenu_value_eq_holding {F eta R cost : ℝ} {N d : ℕ}
    (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R)
    (S : Finset (Fin (N + 1))) (hcard : (indices S).card = d + 1)
    (hthreshold : SubmenuThreshold.threshold (GeometricMenu.pairCost F eta R) (indices S) N ≤ cost) :
    value F eta R cost N S = PairCost.meanReward eta
      (SubmenuReindex.level (GeometricMenu.level eta R) (indices S) hcard 0) := by
  let e := SubmenuReindex.enum (indices S) hcard
  let he : ∀ i, e i ∈ indices S := SubmenuReindex.enum_mem (indices S) hcard
  let ι := inclusion S e he
  have hr : Set.range ι = (S : Set (Fin (N + 1))) :=
    inclusion_range S e he (SubmenuReindex.range_enum (indices S) hcard)
  have hl : (fun i : Fin (d + 1) => GeometricMenu.level eta R (ι i)) =
      (fun i : Fin (d + 1) =>
        SubmenuReindex.level (GeometricMenu.level eta R) (indices S) hcard i) := by
    funext i
    exact (SubmenuReindex.level_apply_fin (GeometricMenu.level eta R) (indices S) hcard i).symm
  unfold value
  rw [SubmenuMeasureValue.value_eq_reindexed F d ι S hr, hl]
  by_cases hd : d = 0
  · subst d
    exact SubmenuMeasureValue.singleton_value_zero_fee hF _ cost eta
  · exact MeasureThreshold.value_eq_anchor_of_threshold hF heta
      (SubmenuReindex.geometric_order eta hR (indices S) hcard)
      (SubmenuReindex.geometric_low_premium eta hR (indices S) hcard (by omega))
      ((SubmenuReindex.geometric_gammaThreshold_le F eta (indices S) hcard
        (indices_subset S)).trans hthreshold)

theorem submenu_value_le_anchor {F eta R cost : ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R)
    (S : Finset (Fin (N + 1))) (hS : S.Nonempty)
    (hthreshold : SubmenuThreshold.threshold (GeometricMenu.pairCost F eta R) (indices S) N ≤ cost) :
    value F eta R cost N S ≤ PairCost.meanReward eta eta := by
  let d := S.card - 1
  have hcard : (indices S).card = d + 1 := by
    rw [indices_card]
    have hpos := Finset.card_pos.mpr hS
    dsimp only [d]
    omega
  rw [submenu_value_eq_holding hF heta hR S hcard hthreshold]
  exact meanReward_le_peak eta _

/-- For all sufficiently large geometric separations, a single positive
cost makes every nonempty proper submenu strictly worse than the full menu.
This includes submenus deleting the original anchor label. -/
theorem eventually_all_proper_value_lt {F eta : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᶠ R : ℝ in atTop,
      1 < R ∧ 0 < SubmenuThreshold.separatingCost F eta R N ∧
      PairCost.meanReward eta eta <
        value F eta R (SubmenuThreshold.separatingCost F eta R N) N Finset.univ ∧
      ∀ S : Finset (Fin (N + 1)), S.Nonempty → S ⊂ Finset.univ →
        value F eta R (SubmenuThreshold.separatingCost F eta R N) N S <
          value F eta R (SubmenuThreshold.separatingCost F eta R N) N Finset.univ := by
  filter_upwards [SubmenuThreshold.eventually_common_separating_cost hF heta N hN]
    with R hR
  obtain ⟨hsep, _, hpos, hbelow, hproper⟩ := hR
  have hfull := full_value_gt_anchor hF heta hsep hpos.le hbelow
  refine ⟨hsep, hpos, hfull, ?_⟩
  intro S hS hSproper
  exact (submenu_value_le_anchor hF heta hsep S hS
    (hproper (indices S) (indices_proper hSproper)).le).trans_lt hfull

theorem exists_menu_all_proper_value_lt {F eta : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (N : ℕ) (hN : 1 ≤ N) :
    ∃ R cost : ℝ, 1 < R ∧ 0 < cost ∧
      PairCost.meanReward eta eta < value F eta R cost N Finset.univ ∧
      ∀ S : Finset (Fin (N + 1)), S.Nonempty → S ⊂ Finset.univ →
        value F eta R cost N S < value F eta R cost N Finset.univ := by
  obtain ⟨R, hR, hc, hg, hs⟩ := (eventually_all_proper_value_lt hF heta N hN).exists
  exact ⟨R, SubmenuThreshold.separatingCost F eta R N, hR, hc, hg, hs⟩

/-- Every individual retained leverage is indispensable in the actual
measure-value sense, at the same positive switching cost. -/
theorem eventually_every_label_indispensable {F eta : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᶠ R : ℝ in atTop,
      1 < R ∧ 0 < SubmenuThreshold.separatingCost F eta R N ∧
      ∀ k : Fin (N + 1),
        value F eta R (SubmenuThreshold.separatingCost F eta R N) N (Finset.univ.erase k) <
          value F eta R (SubmenuThreshold.separatingCost F eta R N) N Finset.univ := by
  filter_upwards [eventually_all_proper_value_lt hF heta N hN] with R hR
  refine ⟨hR.1, hR.2.1, ?_⟩
  intro k
  apply hR.2.2.2 _
    (MinimalMenus.erase_nonempty (by simp only [Finset.card_univ, Fintype.card_fin]; omega) k)
  exact Finset.erase_ssubset (Finset.mem_univ k)

end Switching.GeometricMeasureMenus
end
