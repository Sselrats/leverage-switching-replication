import Switching.SubmenuThreshold
import Switching.FiniteMenuThreshold
import Mathlib.Data.Finset.Sort

/-!
# Increasing reindexing of actual submenu paths

An anchored path in a reindexed nonempty submenu becomes a path on the
original labels whose start is the least retained label. The original-label
threshold allows every retained starting label, so it bounds the reindexed
anchored threshold even when label zero has been removed.

The enumeration and the Gamma-cost specialization are constructed here;
there is no assumed path correspondence, threshold equality, or stochastic
control interpretation. The geometric-menu helpers supply the ordered
low-premium hypotheses only when the submenu has at least two labels.
-/

noncomputable section
namespace Switching.SubmenuReindex

open Set PathCertificate

/-- Reindexing preserves the edge count and the actual accumulated cost.
The new path may start at a positive original label. -/
theorem costPath_to_restricted {c : ℕ → ℕ → ℝ} {M : Finset ℕ} {d : ℕ}
    (e : ℕ → ℕ) (hmem : ∀ i, i ≤ d → e i ∈ M)
    (hmono : ∀ i j, i < j → j ≤ d → e i < e j)
    {b k : ℕ} {s : ℝ} (hp : CostPath (fun i j => c (e i) (e j)) b k s) :
    b ≤ d → SubmenuThreshold.RestrictedPath c M (e b) k s := by
  induction hp with
  | zero =>
    intro _
    exact SubmenuThreshold.RestrictedPath.zero (e 0) (hmem 0 (Nat.zero_le d))
  | @step a b k s hab hp ih =>
    intro hb
    exact SubmenuThreshold.RestrictedPath.step (hmono a b hab hb) (hmem b hb)
      (ih (hab.le.trans hb))

/-- No sign condition on costs is required for the finite-path comparison. -/
theorem threshold_reindex_le {c : ℕ → ℕ → ℝ} {M : Finset ℕ} {d N : ℕ}
    (e : ℕ → ℕ) (hmem : ∀ i, i ≤ d → e i ∈ M)
    (hmono : ∀ i j, i < j → j ≤ d → e i < e j)
    (hM : M ⊆ Finset.range (N + 1)) :
    FiniteMenuThreshold.threshold (fun i j => c (e i) (e j)) d ≤
      SubmenuThreshold.threshold c M N := by
  obtain ⟨b, k, s, hb, hp, heq⟩ :=
    FiniteMenuThreshold.threshold_attained (fun i j => c (e i) (e j)) d
  rw [← heq]
  apply SubmenuThreshold.score_le_threshold
  · exact Nat.le_of_lt_succ (Finset.mem_range.mp (hM (hmem b hb)))
  · exact costPath_to_restricted e hmem hmono hp hb

/-- Using `card = d + 1` avoids transports in the actual `Fin (d + 1)`
balanced-measure class. -/
def enum (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1) : Fin (d + 1) ↪o ℕ :=
  M.orderEmbOfFin hcard

theorem nonempty (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1) : M.Nonempty :=
  Finset.card_pos.mp (by omega)

@[simp] theorem enum_mem (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1)
    (i : Fin (d + 1)) : enum M hcard i ∈ M :=
  M.orderEmbOfFin_mem hcard i

theorem range_enum (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1) :
    Set.range (enum M hcard) = (M : Set ℕ) := M.range_orderEmbOfFin hcard

theorem enum_zero (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1) :
    enum M hcard 0 = M.min' (nonempty M hcard) :=
  M.orderEmbOfFin_zero hcard (Nat.succ_pos d)

theorem enum_le (M : Finset ℕ) {d N : ℕ} (hcard : M.card = d + 1)
    (hM : M ⊆ Finset.range (N + 1)) (i : Fin (d + 1)) : enum M hcard i ≤ N :=
  Nat.le_of_lt_succ (Finset.mem_range.mp (hM (enum_mem M hcard i)))

/-- Outside the actual menu indices the enumeration is padded by its first
label. No path ending at an index at most `d` sees this padding. -/
def enumNat (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1) (i : ℕ) : ℕ :=
  if hi : i ≤ d then enum M hcard ⟨i, Nat.lt_succ_of_le hi⟩ else enum M hcard 0

theorem enumNat_eq (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1)
    {i : ℕ} (hi : i ≤ d) :
    enumNat M hcard i = enum M hcard ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp only [enumNat, dite_eq_left hi]

@[simp] theorem enumNat_apply_fin (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1)
    (i : Fin (d + 1)) : enumNat M hcard i = enum M hcard i := by
  exact enumNat_eq M hcard (Nat.le_of_lt_succ i.isLt)

@[simp] theorem enumNat_zero (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1) :
    enumNat M hcard 0 = enum M hcard 0 := enumNat_eq M hcard (Nat.zero_le d)

theorem enumNat_mem (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1) (i : ℕ) :
    enumNat M hcard i ∈ M := by
  unfold enumNat
  split <;> exact enum_mem M hcard _

theorem enumNat_strictMonoOn (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1) :
    ∀ i j, i < j → j ≤ d → enumNat M hcard i < enumNat M hcard j := by
  intro i j hij hj
  rw [enumNat_eq M hcard (hij.le.trans hj), enumNat_eq M hcard hj]
  exact (enum M hcard).strictMono hij

/-- The actual original levels, in increasing retained-label order. -/
def level (original : ℕ → ℝ) (M : Finset ℕ) {d : ℕ} (hcard : M.card = d + 1) : ℕ → ℝ :=
  fun i => original (enumNat M hcard i)

@[simp] theorem level_apply_fin (original : ℕ → ℝ) (M : Finset ℕ) {d : ℕ}
    (hcard : M.card = d + 1) (i : Fin (d + 1)) :
    level original M hcard i = original (enum M hcard i) := by
  simp only [level, enumNat_apply_fin]

@[simp] theorem level_zero (original : ℕ → ℝ) (M : Finset ℕ) {d : ℕ}
    (hcard : M.card = d + 1) :
    level original M hcard 0 = original (enum M hcard 0) := by
  simp only [level, enumNat_zero]

theorem level_zero_eq_min (original : ℕ → ℝ) (M : Finset ℕ) {d : ℕ}
    (hcard : M.card = d + 1) :
    level original M hcard 0 = original (M.min' (nonempty M hcard)) := by
  rw [level_zero, enum_zero]

/-- This comparison uses the actual pair-cost integral on both sides. -/
theorem gammaThreshold_le (F eta : ℝ) (original : ℕ → ℝ) (M : Finset ℕ)
    {d N : ℕ} (hcard : M.card = d + 1) (hM : M ⊆ Finset.range (N + 1)) :
    FiniteMenuThreshold.gammaThreshold F eta (level original M hcard) d ≤
      SubmenuThreshold.threshold (FiniteMenuThreshold.costs F eta original) M N := by
  unfold FiniteMenuThreshold.gammaThreshold
  have hc : FiniteMenuThreshold.costs F eta (level original M hcard) =
      fun i j => FiniteMenuThreshold.costs F eta original
        (enumNat M hcard i) (enumNat M hcard j) := by
    funext i j
    rfl
  rw [hc]
  exact threshold_reindex_le (enumNat M hcard) (fun i _ => enumNat_mem M hcard i)
    (enumNat_strictMonoOn M hcard) hM

theorem geometric_order (eta : ℝ) {R : ℝ} (hR : 1 < R) (M : Finset ℕ)
    {d : ℕ} (hcard : M.card = d + 1) :
    ∀ i j, i < j → j ≤ d →
      level (GeometricMenu.level eta R) M hcard i <
        level (GeometricMenu.level eta R) M hcard j := by
  intro i j hij hj
  exact GeometricMenu.level_strictMono eta hR (enumNat_strictMonoOn M hcard i j hij hj)

/-- This premise refers to two real retained levels only when `1 ≤ d`.
Singleton menus should instead use their direct holding-value identity. -/
theorem geometric_low_premium (eta : ℝ) {R : ℝ} (hR : 1 < R) (M : Finset ℕ)
    {d : ℕ} (hcard : M.card = d + 1) (hd : 1 ≤ d) :
    eta < (level (GeometricMenu.level eta R) M hcard 0 +
      level (GeometricMenu.level eta R) M hcard 1) / 2 := by
  have hzero : eta ≤ level (GeometricMenu.level eta R) M hcard 0 :=
    GeometricMenu.level_ge eta (by linarith) _
  have hstep := geometric_order eta hR M hcard 0 1 Nat.zero_lt_one hd
  linarith

theorem geometric_gammaThreshold_le (F eta : ℝ) {R : ℝ} (M : Finset ℕ)
    {d N : ℕ} (hcard : M.card = d + 1) (hM : M ⊆ Finset.range (N + 1)) :
    FiniteMenuThreshold.gammaThreshold F eta
      (level (GeometricMenu.level eta R) M hcard) d ≤
        SubmenuThreshold.threshold (GeometricMenu.pairCost F eta R) M N :=
  gammaThreshold_le F eta (GeometricMenu.level eta R) M hcard hM

end Switching.SubmenuReindex
end
