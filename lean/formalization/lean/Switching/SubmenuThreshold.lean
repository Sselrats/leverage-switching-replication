import Switching.GeometricMenu
import Mathlib.Data.Finset.Powerset

/-!
# Proper submenus of the actual geometric Gamma menu

Paths retain their original label indices and may start at any retained
label. This matters when a submenu deletes label zero. We construct the
finite maximum over all these paths, together with the zero baseline.
For sufficiently large geometric spacing, every proper submenu has a
strictly smaller threshold, with one common separating cost.

These are explicit Gamma-integral and finite-path expressions. Identifying
them with CIR inactivity thresholds or stochastic gains is not asserted.
-/

noncomputable section
namespace Switching.SubmenuThreshold

open Filter Set PathCertificate
open scoped Topology

/-- Every visited index belongs to `M`; the first index need not be zero. -/
inductive RestrictedPath (c : ℕ → ℕ → ℝ) (M : Finset ℕ) : ℕ → ℕ → ℝ → Prop
  | zero (a : ℕ) (ha : a ∈ M) : RestrictedPath c M a 0 0
  | step {a b k : ℕ} {s : ℝ} (hab : a < b) (hb : b ∈ M)
      (previous : RestrictedPath c M a k s) :
      RestrictedPath c M b (k + 1) (s + c a b)

theorem RestrictedPath.end_mem {c : ℕ → ℕ → ℝ} {M : Finset ℕ} {b k : ℕ} {s : ℝ}
    (hp : RestrictedPath c M b k s) : b ∈ M := by
  cases hp with
  | zero _ ha => exact ha
  | step _ hb _ => exact hb

theorem RestrictedPath.length_le_end {c : ℕ → ℕ → ℝ} {M : Finset ℕ}
    {b k : ℕ} {s : ℝ} (hp : RestrictedPath c M b k s) : k ≤ b := by
  induction hp with
  | zero => omega
  | step hab _ _ ih => omega

/-- Maximum possible length forces all original indices to be present. -/
theorem RestrictedPath.full_length_range_subset {c : ℕ → ℕ → ℝ} {M : Finset ℕ}
    {b k : ℕ} {s : ℝ} (hp : RestrictedPath c M b k s) (hkb : k = b) :
    Finset.range (b + 1) ⊆ M := by
  induction hp with
  | zero a ha =>
    have h : a = 0 := hkb.symm
    subst a
    simpa using ha
  | @step a b k s hab hb hp ih =>
    have hlen := hp.length_le_end
    have hak : a = k := by omega
    have hbk : b = k + 1 := hkb.symm
    subst a
    subst b
    rw [Finset.range_add_one]
    exact Finset.insert_subset hb (ih rfl)

/-- A full-length all-start path is in fact anchored at zero. -/
theorem RestrictedPath.to_costPath_of_full_length {c : ℕ → ℕ → ℝ} {M : Finset ℕ}
    {b k : ℕ} {s : ℝ} (hp : RestrictedPath c M b k s) (hkb : k = b) :
    CostPath c b k s := by
  induction hp with
  | zero a _ =>
    have h : a = 0 := hkb.symm
    subst a
    exact CostPath.zero
  | @step a b k s hab _ hp ih =>
    have hlen := hp.length_le_end
    exact CostPath.step hab (ih (by omega))

theorem costPath_restricted_full {c : ℕ → ℕ → ℝ} {n b k : ℕ} {s : ℝ}
    (hp : CostPath c b k s) (hb : b ≤ n) :
    RestrictedPath c (Finset.range (n + 1)) b k s := by
  induction hp with
  | zero => exact RestrictedPath.zero 0 (by simp)
  | step hab hp ih =>
    exact RestrictedPath.step hab (Finset.mem_range.mpr (by omega)) (ih (by omega))

/-- Deleting any label, including zero, rules out a path of full length. -/
theorem RestrictedPath.length_lt_of_proper {c : ℕ → ℕ → ℝ} {M : Finset ℕ}
    {n b k : ℕ} {s : ℝ} (hp : RestrictedPath c M b k s)
    (hM : M ⊂ Finset.range (n + 1)) : k < n := by
  have hb : b ≤ n := by have := Finset.mem_range.mp (hM.1 hp.end_mem); omega
  have hlen := hp.length_le_end
  by_contra h
  have hkn : k = n := by omega
  have hbn : b = n := by omega
  exact hM.2 (by simpa [hbn] using hp.full_length_range_subset (by omega))

/-- Endpoint records allow a zero-edge path at every retained index. -/
def endpointPaths (c : ℕ → ℕ → ℝ) (M : Finset ℕ) : ℕ → Finset (ℕ × ℝ)
  | 0 => if 0 ∈ M then {(0, 0)} else ∅
  | b + 1 => if b + 1 ∈ M then
      insert (0, 0) (Finset.univ.biUnion (fun a : Fin (b + 1) =>
        (endpointPaths c M a.val).image (fun ks => (ks.1 + 1, ks.2 + c a.val (b + 1)))))
    else ∅
termination_by b => b
decreasing_by exact a.isLt

theorem mem_endpointPaths_iff (c : ℕ → ℕ → ℝ) (M : Finset ℕ) (b k : ℕ) (s : ℝ) :
    (k, s) ∈ endpointPaths c M b ↔ RestrictedPath c M b k s := by
  induction b using Nat.strong_induction_on generalizing k s with
  | h b ih =>
    by_cases hb : b ∈ M
    · cases b with
      | zero =>
        constructor
        · intro hmem
          have he : (k, s) = (0, 0) := by simpa [endpointPaths, hb] using hmem
          cases he
          exact RestrictedPath.zero 0 hb
        · intro hp
          cases hp with
          | zero => simp [endpointPaths, hb]
          | step hab _ _ => omega
      | succ b =>
        rw [endpointPaths, ite_eq_left hb]
        simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro (he | ⟨a, ⟨k', s'⟩, hmem, heq⟩)
          · cases he
            exact RestrictedPath.zero (b + 1) hb
          · cases heq
            exact RestrictedPath.step a.isLt hb ((ih a.val a.isLt k' s').1 hmem)
        · intro hp
          cases hp with
          | zero => exact Or.inl rfl
          | @step a _ k' s' hab _ hp =>
            exact Or.inr ⟨⟨a, hab⟩, (k', s'), (ih a hab k' s').2 hp, rfl⟩
    · have hempty : endpointPaths c M b = ∅ := by
        cases b <;> simp [endpointPaths, hb]
      rw [hempty]
      exact iff_of_false (by simp) (fun hp => hb hp.end_mem)

/-- The extra record is the zero baseline, including for the empty submenu. -/
def records (c : ℕ → ℕ → ℝ) (M : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ × ℝ) :=
  insert (0, 0, 0) (Finset.univ.biUnion (fun b : Fin (n + 1) =>
    (endpointPaths c M b.val).image (fun ks => (b.val, ks))))

theorem mem_records_iff (c : ℕ → ℕ → ℝ) (M : Finset ℕ) (n b k : ℕ) (s : ℝ) :
    (b, k, s) ∈ records c M n ↔ (b = 0 ∧ k = 0 ∧ s = 0) ∨
      (b ≤ n ∧ RestrictedPath c M b k s) := by
  simp only [records, Finset.mem_insert, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro (hzero | ⟨b', ⟨k', s'⟩, hmem, heq⟩)
    · cases hzero
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · cases heq
      exact Or.inr ⟨by omega, (mem_endpointPaths_iff c M b' k s).1 hmem⟩
  · rintro (hzero | ⟨hb, hp⟩)
    · rcases hzero with ⟨rfl, rfl, rfl⟩
      exact Or.inl rfl
    · exact Or.inr ⟨⟨b, by omega⟩, (k, s), (mem_endpointPaths_iff c M b k s).2 hp, rfl⟩

theorem records_nonempty (c : ℕ → ℕ → ℝ) (M : Finset ℕ) (n : ℕ) :
    (records c M n).Nonempty := ⟨(0, 0, 0), Finset.mem_insert_self _ _⟩

/-- Exact maximum over all increasing paths retained in the submenu. -/
def threshold (c : ℕ → ℕ → ℝ) (M : Finset ℕ) (n : ℕ) : ℝ :=
  (records c M n).sup' (records_nonempty c M n) GeometricMenu.recordScore

theorem threshold_nonneg (c : ℕ → ℕ → ℝ) (M : Finset ℕ) (n : ℕ) :
    0 ≤ threshold c M n := by
  have h := Finset.le_sup' GeometricMenu.recordScore
    (show (0, 0, 0) ∈ records c M n from Finset.mem_insert_self _ _)
  simpa only [threshold, GeometricMenu.recordScore, Nat.cast_zero, zero_add, mul_zero, zero_div]
    using h

theorem score_le_threshold {c : ℕ → ℕ → ℝ} {M : Finset ℕ} {n b k : ℕ} {s : ℝ}
    (hb : b ≤ n) (hp : RestrictedPath c M b k s) :
    2 * s / ((k : ℝ) + 1) ≤ threshold c M n :=
  Finset.le_sup' GeometricMenu.recordScore ((mem_records_iff c M n b k s).2 (Or.inr ⟨hb, hp⟩))

theorem threshold_le_iff {c : ℕ → ℕ → ℝ} {M : Finset ℕ} {n : ℕ} {L : ℝ} :
    threshold c M n ≤ L ↔ 0 ≤ L ∧ ∀ b k s, b ≤ n → RestrictedPath c M b k s →
      2 * s / ((k : ℝ) + 1) ≤ L := by
  constructor
  · intro h
    exact ⟨(threshold_nonneg c M n).trans h,
      fun _ _ _ hb hp => (score_le_threshold hb hp).trans h⟩
  · rintro ⟨hzero, hpath⟩
    apply Finset.sup'_le
    rintro ⟨b, k, s⟩ hmem
    rcases (mem_records_iff c M n b k s).1 hmem with ⟨rfl, rfl, rfl⟩ | ⟨hb, hp⟩
    · simpa only [GeometricMenu.recordScore, Nat.cast_zero, zero_add, mul_zero, zero_div]
        using hzero
    · exact hpath b k s hb hp

theorem threshold_empty (c : ℕ → ℕ → ℝ) (n : ℕ) : threshold c ∅ n = 0 := by
  apply le_antisymm _ (threshold_nonneg c ∅ n)
  refine threshold_le_iff.mpr ⟨le_rfl, ?_⟩
  intro b k s _ hp
  exact False.elim (Finset.notMem_empty b hp.end_mem)

/-- The edge count controls every all-start path under a uniform edge bound. -/
theorem RestrictedPath.sum_le_of_edge_bound {c : ℕ → ℕ → ℝ} {M : Finset ℕ}
    {b k : ℕ} {s W : ℝ} (hp : RestrictedPath c M b k s)
    (hcost : ∀ a b, a < b → 2 * c a b ≤ W) : 2 * s ≤ (k : ℝ) * W := by
  induction hp with
  | zero => simp
  | @step a b k s hab _ _ ih =>
    have he := hcost a b hab
    push_cast
    linarith

theorem RestrictedPath.score_le_uniformBound {c : ℕ → ℕ → ℝ} {M : Finset ℕ}
    {b k : ℕ} {s W : ℝ} (hp : RestrictedPath c M b k s)
    (hcost : ∀ a b, a < b → 2 * c a b ≤ W) :
    2 * s / ((k : ℝ) + 1) ≤ SizeBound.uniformBound k W :=
  (div_le_div_iff_of_pos_right (by positivity : 0 < (k : ℝ) + 1)).2
    (hp.sum_le_of_edge_bound hcost)

/-- A bound uniform over every proper submenu, independent of its first label. -/
theorem proper_threshold_le {c : ℕ → ℕ → ℝ} {M : Finset ℕ} {n : ℕ} {W : ℝ}
    (hW : 0 ≤ W) (hcost : ∀ a b, a < b → 2 * c a b ≤ W)
    (hM : M ⊂ Finset.range (n + 1)) :
    threshold c M n ≤ SizeBound.uniformBound (n - 1) W := by
  refine threshold_le_iff.mpr ⟨?_, ?_⟩
  · unfold SizeBound.uniformBound
    positivity
  · intro b k s _ hp
    have hk := hp.length_lt_of_proper hM
    exact (hp.score_le_uniformBound hcost).trans
      (SizeBound.uniformBound_mono k (n - 1) W (by omega) hW)

/-- The explicit Gamma pair costs inherit the proper-submenu bound. -/
theorem geometric_proper_threshold_le {F eta R : ℝ} {M : Finset ℕ} {n : ℕ}
    (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R)
    (hM : M ⊂ Finset.range (n + 1)) :
    threshold (GeometricMenu.pairCost F eta R) M n ≤
      SizeBound.uniformBound (n - 1) (GeometricMenu.ceiling F eta) :=
  proper_threshold_le (GeometricMenu.ceiling_pos hF heta).le
    (fun _ _ hab => (GeometricMenu.edge_lt_ceiling hF heta hR hab).le) hM

/-- The consecutive path is included in the full all-start maximum. -/
theorem fullScore_le_threshold (F eta R : ℝ) (n : ℕ) :
    GeometricMenu.fullScore F eta R n ≤
      threshold (GeometricMenu.pairCost F eta R) (Finset.range (n + 1)) n := by
  rw [GeometricMenu.fullScore_eq]
  exact score_le_threshold le_rfl
    (costPath_restricted_full (GeometricMenu.fullCostPath F eta R n) le_rfl)

/-- Under the actual geometric gap, the all-start maximum equals the existing
anchored full-menu threshold. -/
theorem geometric_full_threshold_eq {F eta R : ℝ} {n : ℕ}
    (hF : 1 < F) (heta : 0 < eta) (hR : 1 < R)
    (hgap : SizeBound.uniformBound (n - 1) (GeometricMenu.ceiling F eta) <
      GeometricMenu.fullScore F eta R n)
    (hanchor : GeometricMenu.pathThreshold F eta R n = GeometricMenu.fullScore F eta R n) :
    threshold (GeometricMenu.pairCost F eta R) (Finset.range (n + 1)) n =
      GeometricMenu.pathThreshold F eta R n := by
  have hW := (GeometricMenu.ceiling_pos hF heta).le
  have hbase : 0 ≤ SizeBound.uniformBound (n - 1) (GeometricMenu.ceiling F eta) := by
    unfold SizeBound.uniformBound
    positivity
  apply le_antisymm _ (by rw [hanchor]; exact fullScore_le_threshold F eta R n)
  refine threshold_le_iff.mpr ⟨by rw [hanchor]; exact hbase.trans hgap.le, ?_⟩
  intro b k s hb hp
  have hlen := hp.length_le_end
  by_cases hk : k = n
  · have hbn : b = n := by omega
    have hc := hp.to_costPath_of_full_length (by omega)
    exact Finset.le_sup' GeometricMenu.recordScore
      ((GeometricMenu.mem_allPaths_iff _ n b k s).2 ⟨hb, hc⟩)
  · have hshort := (hp.score_le_uniformBound
      (fun _ _ hab => (GeometricMenu.edge_lt_ceiling hF heta hR hab).le)).trans
      (SizeBound.uniformBound_mono k (n - 1) _ (by omega) hW)
    rw [hanchor]
    exact hshort.trans hgap.le

/-- A single real cost separating the full path from the universal shorter-path bound. -/
def separatingCost (F eta R : ℝ) (n : ℕ) : ℝ :=
  (SizeBound.uniformBound (n - 1) (GeometricMenu.ceiling F eta) +
    GeometricMenu.fullScore F eta R n) / 2

/-- For all sufficiently large actual geometric menus, every proper submenu,
including those deleting index zero, is strictly separated by one common positive cost. -/
theorem eventually_common_separating_cost {F eta : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (n : ℕ) (hn : 1 ≤ n) :
    ∀ᶠ R : ℝ in atTop,
      1 < R ∧
      threshold (GeometricMenu.pairCost F eta R) (Finset.range (n + 1)) n =
        GeometricMenu.pathThreshold F eta R n ∧
      0 < separatingCost F eta R n ∧
      separatingCost F eta R n < GeometricMenu.pathThreshold F eta R n ∧
      ∀ M : Finset ℕ, M ⊂ Finset.range (n + 1) →
        threshold (GeometricMenu.pairCost F eta R) M n < separatingCost F eta R n := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    GeometricMenu.eventually_fullScore_gap hF heta n hn,
    GeometricMenu.eventually_pathThreshold_eq_full hF heta n hn] with R hR hgap hanchor
  have hbase : 0 ≤ SizeBound.uniformBound (n - 1) (GeometricMenu.ceiling F eta) := by
    have hW := (GeometricMenu.ceiling_pos hF heta).le
    unfold SizeBound.uniformBound
    positivity
  refine ⟨hR, geometric_full_threshold_eq hF heta hR hgap hanchor, ?_, ?_, ?_⟩
  · unfold separatingCost
    linarith
  · rw [hanchor]
    unfold separatingCost
    linarith
  · intro M hM
    have hbound := geometric_proper_threshold_le hF heta hR hM
    unfold separatingCost
    linarith

/-- In particular, every proper submenu has smaller actual finite-path threshold. -/
theorem eventually_all_proper_threshold_lt {F eta : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (n : ℕ) (hn : 1 ≤ n) :
    ∀ᶠ R : ℝ in atTop, ∀ M : Finset ℕ, M ⊂ Finset.range (n + 1) →
      threshold (GeometricMenu.pairCost F eta R) M n < GeometricMenu.pathThreshold F eta R n := by
  filter_upwards [eventually_common_separating_cost hF heta n hn] with R h
  exact fun M hM => (h.2.2.2.2 M hM).trans h.2.2.2.1

/-- Existence uses the proved Gamma-menu asymptotics, with no abstract uniqueness premise. -/
theorem exists_geometric_menu_and_common_cost {F eta : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (n : ℕ) (hn : 1 ≤ n) :
    ∃ R L : ℝ, 1 < R ∧ 0 < L ∧
      threshold (GeometricMenu.pairCost F eta R) (Finset.range (n + 1)) n =
        GeometricMenu.pathThreshold F eta R n ∧
      L < GeometricMenu.pathThreshold F eta R n ∧
      ∀ M : Finset ℕ, M ⊂ Finset.range (n + 1) →
        threshold (GeometricMenu.pairCost F eta R) M n < L := by
  obtain ⟨R, hR, heq, hpos, hless, hproper⟩ :=
    (eventually_common_separating_cost hF heta n hn).exists
  exact ⟨R, separatingCost F eta R n, hR, hpos, heq, hless, hproper⟩

end Switching.SubmenuThreshold

end
