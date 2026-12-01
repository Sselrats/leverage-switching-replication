import ItoPort.GeometricR100PairCosts
import ItoPort.FourLevelPathBounds

/-!
# The finite R=100 menu certificate

The six pair costs are actual Gamma integrals. The full threshold and every
proper submenu, including submenus without label zero, are bounded by genuine
path arguments. The ten two- or three-level submenus form an explicit finite set.
-/

noncomputable section
namespace ItoPort.GeometricR100Numerics
open Switching PathCertificate Set
open GeometricR100PairCosts FourLevelPathBounds

def costs : ℕ → ℕ → ℝ := GeometricMenu.pairCost 2 1 100

theorem short_bounds :
    (∀ a b : ℕ, a < b → b ≤ 3 → costs a b ≤ 99496599186692 / 100000000000000) ∧
    (∀ a b d : ℕ, a < b → b < d → d ≤ 3 →
      (2 / 3 : ℝ) * (costs a b + costs b d) ≤ 99496599186692 / 100000000000000) := by
  have h01 := c01_bounds
  have h02 := c02_bounds
  have h03 := c03_bounds
  have h12 := c12_bounds
  have h13 := c13_bounds
  have h23 := c23_bounds
  constructor
  · intro a b hab hb
    have ha : a ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> norm_num at hab hb ⊢ <;>
      norm_num [costs, GeometricMenu.pairCost, GeometricMenu.level] <;> linarith
  · intro a b d hab hbd hd
    have ha : a ≤ 1 := by omega
    have hb : b ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases d <;>
      norm_num at hab hbd hd ⊢ <;>
      norm_num [costs, GeometricMenu.pairCost, GeometricMenu.level] <;> linarith

theorem full_threshold_bounds :
    (110641162357791 / 100000000000000 : ℝ) ≤ FiniteMenuThreshold.threshold costs 3 ∧
      FiniteMenuThreshold.threshold costs 3 ≤ 110641162357792 / 100000000000000 := by
  have h01 := c01_bounds
  have h12 := c12_bounds
  have h23 := c23_bounds
  have hfull : (110641162357791 / 100000000000000 : ℝ) ≤
        (costs 0 1 + costs 1 2 + costs 2 3) / 2 ∧
      (costs 0 1 + costs 1 2 + costs 2 3) / 2 ≤ 110641162357792 / 100000000000000 := by
    norm_num [costs, GeometricMenu.pairCost, GeometricMenu.level]
    constructor <;> linarith
  refine ⟨hfull.1.trans (full_score_le_threshold costs), ?_⟩
  apply FourLevelPathBounds.threshold_le (by norm_num)
    (fun a b hab hb => (short_bounds.1 a b hab hb).trans (by norm_num))
    (fun a b d hab hbd hd => (short_bounds.2 a b d hab hbd hd).trans (by norm_num)) hfull.2

theorem all_proper_threshold_le {M : Finset ℕ} (hM : M ⊂ Finset.range 4) :
    SubmenuThreshold.threshold costs M 3 ≤ 99496599186692 / 100000000000000 :=
  FourLevelPathBounds.proper_threshold_le (by norm_num) short_bounds.1 short_bounds.2 hM

/-- Exactly the six two-level and four three-level retained-label subsets. -/
def tenMenus : Finset (Finset ℕ) :=
  (Finset.range 4).powerset.filter (fun M => 2 ≤ M.card ∧ M.card ≤ 3)

theorem mem_tenMenus {M : Finset ℕ} : M ∈ tenMenus ↔
    M ⊆ Finset.range 4 ∧ 2 ≤ M.card ∧ M.card ≤ 3 := by
  simp only [tenMenus, Finset.mem_filter, Finset.mem_powerset]

theorem tenMenus_card : tenMenus.card = 10 := by
  decide

theorem menu013_mem : ({0, 1, 3} : Finset ℕ) ∈ tenMenus := by
  rw [mem_tenMenus]
  norm_num [Finset.subset_iff]

theorem tenMenus_nonempty : tenMenus.Nonempty := ⟨{0, 1, 3}, menu013_mem⟩

def maxProperThreshold : ℝ :=
  tenMenus.sup' tenMenus_nonempty (fun M => SubmenuThreshold.threshold costs M 3)

/-- The original anchor need not be retained in the maximum or its upper bound. -/
theorem max_proper_threshold_bounds :
    (99496599186691 / 100000000000000 : ℝ) ≤ maxProperThreshold ∧
      maxProperThreshold ≤ 99496599186692 / 100000000000000 := by
  constructor
  · have h01 : SubmenuThreshold.RestrictedPath costs ({0, 1, 3} : Finset ℕ) 1 1
        (costs 0 1) := by
      simpa using SubmenuThreshold.RestrictedPath.step (c := costs) (by omega : 0 < 1)
        (by simp : 1 ∈ ({0, 1, 3} : Finset ℕ))
        (SubmenuThreshold.RestrictedPath.zero 0 (by simp))
    have hp := SubmenuThreshold.RestrictedPath.step (by omega : 1 < 3)
      (by simp : 3 ∈ ({0, 1, 3} : Finset ℕ)) h01
    have hs := SubmenuThreshold.score_le_threshold (n := 3) (by omega : 3 ≤ 3) hp
    have hl : (99496599186691 / 100000000000000 : ℝ) ≤
        2 * (costs 0 1 + costs 1 3) / ((2 : ℝ) + 1) := by
      have h01 := c01_bounds
      have h13 := c13_bounds
      norm_num [costs, GeometricMenu.pairCost, GeometricMenu.level]
      linarith
    exact (hl.trans hs).trans (Finset.le_sup' (fun M => SubmenuThreshold.threshold costs M 3) menu013_mem)
  · apply Finset.sup'_le
    intro M hM
    obtain ⟨hsub, _, hcard⟩ := mem_tenMenus.mp hM
    apply all_proper_threshold_le
    refine ⟨hsub, ?_⟩
    intro hrev
    have h := Finset.card_le_card hrev
    norm_num at h
    omega

/-- The printed cost strictly separates the actual full and all proper path thresholds. -/
theorem separating_cost :
    (21 / 20 : ℝ) < FiniteMenuThreshold.threshold costs 3 ∧
      ∀ M : Finset ℕ, M ⊂ Finset.range 4 →
        SubmenuThreshold.threshold costs M 3 < 21 / 20 := by
  refine ⟨lt_of_lt_of_le (by norm_num) full_threshold_bounds.1, ?_⟩
  intro M hM
  exact (all_proper_threshold_le hM).trans_lt (by norm_num)

/-- The original anchored threshold of an increasingly reindexed submenu.
The empty set is assigned zero only to make this a total finite-set function. -/
def anchoredThreshold (M : Finset ℕ) : ℝ :=
  if h : M.Nonempty then
    let hcard : M.card = (M.card - 1) + 1 := by have := Finset.card_pos.mpr h; omega
    FiniteMenuThreshold.threshold
      (fun a b => costs (SubmenuReindex.enumNat M hcard a)
        (SubmenuReindex.enumNat M hcard b)) (M.card - 1)
  else 0

theorem anchoredThreshold_le {M : Finset ℕ} (hM : M ⊆ Finset.range 4) :
    anchoredThreshold M ≤ SubmenuThreshold.threshold costs M 3 := by
  unfold anchoredThreshold
  split_ifs with h
  · exact SubmenuReindex.threshold_reindex_le _
      (fun i _ => SubmenuReindex.enumNat_mem M _ i)
      (SubmenuReindex.enumNat_strictMonoOn M _) hM
  · exact SubmenuThreshold.threshold_nonneg costs M 3

theorem score013_le_anchoredThreshold :
    (2 / 3 : ℝ) * (costs 0 1 + costs 1 3) ≤ anchoredThreshold {0, 1, 3} := by
  have hne : ({0, 1, 3} : Finset ℕ).Nonempty := by simp
  have hcard : ({0, 1, 3} : Finset ℕ).card = 2 + 1 := by decide
  let e := SubmenuReindex.enumNat ({0, 1, 3} : Finset ℕ) hcard
  have he := Finset.orderEmbOfFin_unique hcard
    (f := fun k : Fin 3 => if k.val < 2 then k.val else 3)
    (by intro k; fin_cases k <;> norm_num)
    (by intro k l hkl; dsimp; split_ifs <;> omega)
  have he0 : e 0 = 0 := by
    rw [show e 0 = SubmenuReindex.enum ({0, 1, 3} : Finset ℕ) hcard 0 by
      exact SubmenuReindex.enumNat_zero _ _]
    unfold SubmenuReindex.enum
    rw [← he]
    rfl
  have he1 : e 1 = 1 := by
    change SubmenuReindex.enumNat ({0, 1, 3} : Finset ℕ) hcard 1 = _
    rw [SubmenuReindex.enumNat_eq _ _ (by omega)]
    unfold SubmenuReindex.enum
    rw [← he]
    rfl
  have he2 : e 2 = 3 := by
    change SubmenuReindex.enumNat ({0, 1, 3} : Finset ℕ) hcard 2 = _
    rw [SubmenuReindex.enumNat_eq _ _ (by omega)]
    unfold SubmenuReindex.enum
    rw [← he]
    rfl
  unfold anchoredThreshold
  rw [dite_eq_left hne]
  change _ ≤ FiniteMenuThreshold.threshold (fun a b => costs (e a) (e b)) 2
  have hp01 : CostPath (fun a b => costs (e a) (e b)) 1 1 (costs (e 0) (e 1)) := by
    simpa using CostPath.step (c := fun a b => costs (e a) (e b))
      (by omega : 0 < 1) CostPath.zero
  have hp := CostPath.step (by omega : 1 < 2) hp01
  have hs := FiniteMenuThreshold.score_le_threshold (by omega : 2 ≤ 2) hp
  rw [he0, he1, he2] at hs
  norm_num at hs
  linarith

/-- Maximum of the ten actual anchored submenu thresholds, rather than an
all-start relaxation. The two maxima have the same certified decimal box. -/
def maxAnchoredThreshold : ℝ := tenMenus.sup' tenMenus_nonempty anchoredThreshold

theorem max_anchored_threshold_bounds :
    (99496599186691 / 100000000000000 : ℝ) ≤ maxAnchoredThreshold ∧
      maxAnchoredThreshold ≤ 99496599186692 / 100000000000000 := by
  constructor
  · have hs := score013_le_anchoredThreshold
    have h01 := c01_bounds
    have h13 := c13_bounds
    have hlo : (99496599186691 / 100000000000000 : ℝ) ≤
        (2 / 3 : ℝ) * (costs 0 1 + costs 1 3) := by
      norm_num [costs, GeometricMenu.pairCost, GeometricMenu.level]
      linarith
    exact (hlo.trans hs).trans (Finset.le_sup' anchoredThreshold menu013_mem)
  · apply Finset.sup'_le
    intro M hM
    exact ((anchoredThreshold_le (mem_tenMenus.mp hM).1).trans
      (Finset.le_sup' (fun M => SubmenuThreshold.threshold costs M 3) hM)).trans max_proper_threshold_bounds.2

end ItoPort.GeometricR100Numerics
