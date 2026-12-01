import Switching.FiniteMenuThreshold

/-!
# Instrumented finite-menu dynamic programming

The input pair costs are already supplied. We count primitive real additions,
subtractions, comparisons and divisions; each such primitive carries its own
unit charge in the returned computation. Table entries are stored between
rows. This is the usual unit-cost arithmetic model, not a bit-complexity claim
or a runtime bound for Lean's real-number evaluator or functional table model.
-/

noncomputable section
namespace ItoPort.PathDynamicProgrammingCost
open Switching PathCertificate Set

/-- A returned value together with the primitive arithmetic/comparison count. -/
structure Counted (α : Type*) where
  value : α
  work : ℕ

namespace Counted

def pure (a : α) : Counted α := ⟨a, 0⟩
def bind (p : Counted α) (f : α → Counted β) : Counted β :=
  let q := f p.value
  ⟨q.value, p.work + q.work⟩

def add (a b : ℝ) : Counted ℝ := ⟨a + b, 1⟩
def sub (a b : ℝ) : Counted ℝ := ⟨a - b, 1⟩
def max (a b : ℝ) : Counted ℝ := ⟨Max.max a b, 1⟩
def le (a b : ℝ) : Counted Bool := ⟨decide (a ≤ b), 1⟩

end Counted

/-- One actual incoming-edge relaxation: addition, subtraction, comparison. -/
def relax (c : ℕ → ℕ → ℝ) (L : ℝ) (table : ℕ → ℝ) (b : ℕ)
    (acc : ℝ) (a : ℕ) : Counted ℝ :=
  (Counted.add (table a) (c a b)).bind fun s =>
    (Counted.sub s L).bind fun w => Counted.max acc w

/-- Scan incoming vertices, starting from the permitted zero baseline. -/
def scan (c : ℕ → ℕ → ℝ) (L : ℝ) (table : ℕ → ℝ) (b : ℕ) :
    List ℕ → Counted ℝ
  | [] => Counted.pure 0
  | a :: as => (scan c L table b as).bind fun acc => relax c L table b acc a

theorem scan_work (c : ℕ → ℕ → ℝ) (L : ℝ) (table : ℕ → ℝ) (b : ℕ) (as : List ℕ) :
    (scan c L table b as).work = 3 * as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [scan, Counted.bind, relax, Counted.add, Counted.sub, Counted.max,
        List.length_cons] at *
      omega

theorem scan_nonneg (c : ℕ → ℕ → ℝ) (L : ℝ) (table : ℕ → ℝ) (b : ℕ) (as : List ℕ) :
    0 ≤ (scan c L table b as).value := by
  induction as with
  | nil => exact le_rfl
  | cons a as ih => exact ih.trans (le_max_left _ _)

theorem candidate_le_scan (c : ℕ → ℕ → ℝ) (L : ℝ) (table : ℕ → ℝ) (b : ℕ)
    {as : List ℕ} {a : ℕ} (ha : a ∈ as) :
    table a + c a b - L ≤ (scan c L table b as).value := by
  induction as with
  | nil => simp at ha
  | cons j js ih =>
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact le_max_right _ _
      · exact (ih hrest).trans (le_max_left _ _)

theorem scan_le {c : ℕ → ℕ → ℝ} {L : ℝ} {table : ℕ → ℝ} {b : ℕ}
    {as : List ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a ∈ as, table a + c a b - L ≤ M) :
    (scan c L table b as).value ≤ M := by
  induction as with
  | nil => exact hM
  | cons a as ih =>
      exact max_le (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
        (h a (List.mem_cons_self))

/-- A row computed from previously stored correct entries equals the actual recurrence. -/
theorem scan_eq_potential {c : ℕ → ℕ → ℝ} {L : ℝ} {table : ℕ → ℝ} {b : ℕ}
    (h : ∀ a < b, table a = potential c L a) :
    (scan c L table b (List.range b)).value = potential c L b := by
  apply le_antisymm
  · apply scan_le (potential_nonneg c L b)
    intro a ha
    have hab := List.mem_range.mp ha
    rw [h a hab]
    exact edge_le_potential c L hab
  · cases b with
    | zero => simp [scan, Counted.pure]
    | succ b =>
        rw [potential]
        apply max_le (scan_nonneg c L table (b + 1) (List.range (b + 1)))
        apply Finset.sup'_le
        intro a _
        have hh := candidate_le_scan c L table (b + 1) (List.mem_range.mpr a.isLt)
        rwa [h a.val a.isLt] at hh

/-- Bottom-up storage: each earlier row is evaluated once and then reused. -/
def potentialTable (c : ℕ → ℕ → ℝ) (L : ℝ) : ℕ → Counted (ℕ → ℝ)
  | 0 => Counted.pure (fun _ => 0)
  | n + 1 => (potentialTable c L n).bind fun table =>
      (scan c L table (n + 1) (List.range (n + 1))).bind fun v =>
        Counted.pure (Function.update table (n + 1) v)

/-- Every initialized table entry is exactly the previously proved path potential. -/
theorem potentialTable_correct (c : ℕ → ℕ → ℝ) (L : ℝ) (n : ℕ) :
    ∀ b ≤ n, (potentialTable c L n).value b = potential c L b := by
  induction n with
  | zero =>
      intro b hb
      have hb0 : b = 0 := by omega
      subst b
      simp [potentialTable, Counted.pure]
  | succ n ih =>
      intro b hb
      change Function.update (potentialTable c L n).value (n + 1)
        (scan c L (potentialTable c L n).value (n + 1) (List.range (n + 1))).value b = _
      by_cases hbn : b = n + 1
      · subst b
        rw [Function.update_self]
        exact scan_eq_potential (fun a ha => ih a (by omega))
      · rw [Function.update_of_ne hbn]
        exact ih b (by omega)

/-- This count follows from the executed scan, rather than a separately declared polynomial. -/
theorem potentialTable_work_succ (c : ℕ → ℕ → ℝ) (L : ℝ) (n : ℕ) :
    (potentialTable c L (n + 1)).work = (potentialTable c L n).work + 3 * (n + 1) := by
  simp [potentialTable, Counted.bind, Counted.pure, scan_work]

/-- Exact count for all additions, subtractions, and incoming-edge comparisons. -/
theorem potentialTable_work_exact (c : ℕ → ℕ → ℝ) (L : ℝ) (n : ℕ) :
    2 * (potentialTable c L n).work = 3 * n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [potentialTable_work_succ]
      nlinarith

/-- The final decision actually evaluates each potential-versus-cost comparison. -/
def checkTable (table : ℕ → ℝ) (L : ℝ) : List ℕ → Counted Bool
  | [] => Counted.pure true
  | b :: bs => (Counted.le (table b) L).bind fun ok =>
      (checkTable table L bs).bind fun rest => Counted.pure (ok && rest)

theorem checkTable_work (table : ℕ → ℝ) (L : ℝ) (bs : List ℕ) :
    (checkTable table L bs).work = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [checkTable, Counted.bind, Counted.le, Counted.pure, ih, Nat.add_comm]

theorem checkTable_correct (table : ℕ → ℝ) (L : ℝ) (bs : List ℕ) :
    (checkTable table L bs).value = true ↔ ∀ b ∈ bs, table b ≤ L := by
  induction bs with
  | nil => simp [checkTable, Counted.pure]
  | cons b bs ih =>
      simp [checkTable, Counted.bind, Counted.le, Counted.pure, ih, List.mem_cons,
        forall_eq_or_imp]

/-- The complete counted O(n²) decision program on n+1 levels. -/
def decision (c : ℕ → ℕ → ℝ) (L : ℝ) (n : ℕ) : Counted Bool :=
  (potentialTable c L n).bind fun table => checkTable table L (List.range (n + 1))

theorem decision_correct (c : ℕ → ℕ → ℝ) (L : ℝ) (n : ℕ) :
    (decision c L n).value = true ↔ ∀ b ≤ n, potential c L b ≤ L := by
  rw [decision, Counted.bind, checkTable_correct]
  constructor
  · intro h b hb
    simpa only [potentialTable_correct c L n b hb] using h b (List.mem_range.mpr (by omega))
  · intro h b hb
    have hb' : b ≤ n := by have := List.mem_range.mp hb; omega
    simpa only [potentialTable_correct c L n b hb'] using h b hb'

theorem decision_work_exact (c : ℕ → ℕ → ℝ) (L : ℝ) (n : ℕ) :
    2 * (decision c L n).work = 3 * n * (n + 1) + 2 * (n + 1) := by
  simp only [decision, Counted.bind, checkTable_work, List.length_range]
  nlinarith [potentialTable_work_exact c L n]

/-- An explicit quadratic bound, valid also for the singleton n=0. -/
theorem decision_work_le (c : ℕ → ℕ → ℝ) (L : ℝ) (n : ℕ) :
    (decision c L n).work ≤ 5 * (n + 1) ^ 2 := by
  have h := decision_work_exact c L n
  nlinarith [Nat.zero_le ((decision c L n).work)]

/-- The counted decision agrees with the actual finite-path threshold whenever
incoming edges are dominated by the anchor edge, as in the CIR application. -/
theorem decision_threshold_iff {c : ℕ → ℕ → ℝ} {L : ℝ} {n : ℕ}
    (hL : 0 ≤ L)
    (hdom : ∀ a b, a < b → b ≤ n → c a b ≤ c 0 b) :
    (decision c L n).value = true ↔ FiniteMenuThreshold.threshold c n ≤ 2 * L := by
  rw [decision_correct, ← anchored_bound_iff_potential_bound hL hdom,
    ← normalized_path_bound_iff, FiniteMenuThreshold.threshold_le_iff]

end ItoPort.PathDynamicProgrammingCost
