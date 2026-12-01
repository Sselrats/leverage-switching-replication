import ItoPort.PathDynamicProgrammingCost

/-!
# Counted length-by-endpoint threshold computation

The row for length k+1 reuses the stored length-k row. Unreachable entries are
`none`, so arbitrary negative input edge costs are handled correctly. Every
real addition, maximum comparison, multiplication and division is executed by
an instrumented primitive. The resulting value is the existing finite-path
threshold, and its primitive count is bounded by a cubic polynomial. Indexing,
allocation and the representation/bit cost of the supplied real inputs are not
included in this unit-cost arithmetic model.
-/

noncomputable section
namespace ItoPort.PathLengthDynamicProgrammingCost
open Switching PathCertificate Set PathDynamicProgrammingCost

/-- Only a reachable predecessor performs a real addition. -/
def extend (p : Option ℝ) (c : ℝ) : Counted (Option ℝ) :=
  match p with
  | none => Counted.pure none
  | some s => (Counted.add s c).bind fun t => Counted.pure (some t)

/-- A comparison is performed precisely when both candidates are reachable. -/
def merge (p q : Option ℝ) : Counted (Option ℝ) :=
  match p, q with
  | none, q => Counted.pure q
  | p, none => Counted.pure p
  | some s, some t => (Counted.max s t).bind fun u => Counted.pure (some u)

theorem extend_work_le (p : Option ℝ) (c : ℝ) : (extend p c).work ≤ 1 := by
  cases p <;> simp [extend, Counted.pure, Counted.bind, Counted.add]

theorem merge_work_le (p q : Option ℝ) : (merge p q).work ≤ 1 := by
  cases p <;> cases q <;> simp [merge, Counted.pure, Counted.bind, Counted.max]

theorem merge_some {p q : Option ℝ} {s : ℝ} (h : (merge p q).value = some s) :
    p = some s ∨ q = some s := by
  cases p with
  | none => exact Or.inr h
  | some a =>
      cases q with
      | none => exact Or.inl h
      | some b =>
          change some (max a b) = some s at h
          have hs := Option.some.inj h
          by_cases hab : a ≤ b
          · exact Or.inr (by rw [max_eq_right hab] at hs; rw [hs])
          · exact Or.inl (by rw [max_eq_left (le_of_not_ge hab)] at hs; rw [hs])

theorem le_merge_left {p q : Option ℝ} {s : ℝ} (h : p = some s) :
    ∃ t, (merge p q).value = some t ∧ s ≤ t := by
  subst p
  cases q with
  | none => exact ⟨s, rfl, le_rfl⟩
  | some t => exact ⟨max s t, rfl, le_max_left _ _⟩

theorem le_merge_right {p q : Option ℝ} {s : ℝ} (h : q = some s) :
    ∃ t, (merge p q).value = some t ∧ s ≤ t := by
  subst q
  cases p with
  | none => exact ⟨s, rfl, le_rfl⟩
  | some t => exact ⟨max t s, rfl, le_max_right _ _⟩

/-- Incoming scan for one fixed path length and endpoint. -/
def scan (c : ℕ → ℕ → ℝ) (prev : ℕ → Option ℝ) (b : ℕ) :
    List ℕ → Counted (Option ℝ)
  | [] => Counted.pure none
  | a :: as => (scan c prev b as).bind fun acc =>
      (extend (prev a) (c a b)).bind fun next => merge acc next

theorem scan_work_le (c : ℕ → ℕ → ℝ) (prev : ℕ → Option ℝ) (b : ℕ) (as : List ℕ) :
    (scan c prev b as).work ≤ 2 * as.length := by
  induction as with
  | nil => simp [scan, Counted.pure]
  | cons a as ih =>
      change (scan c prev b as).work +
        ((extend (prev a) (c a b)).work +
          (merge (scan c prev b as).value (extend (prev a) (c a b)).value).work) ≤ _
      have h1 := extend_work_le (prev a) (c a b)
      have h2 := merge_work_le (scan c prev b as).value (extend (prev a) (c a b)).value
      simp only [List.length_cons]
      omega

theorem scan_some {c : ℕ → ℕ → ℝ} {prev : ℕ → Option ℝ} {b : ℕ}
    {as : List ℕ} {s : ℝ} (h : (scan c prev b as).value = some s) :
    ∃ a ∈ as, ∃ t, prev a = some t ∧ s = t + c a b := by
  induction as with
  | nil => simp [scan, Counted.pure] at h
  | cons a as ih =>
      rcases merge_some h with hrest | hnext
      · obtain ⟨j, hj, t, ht, hs⟩ := ih hrest
        exact ⟨j, List.mem_cons_of_mem _ hj, t, ht, hs⟩
      · cases hp : prev a with
        | none => simp [hp, extend, Counted.pure] at hnext
        | some t =>
            refine ⟨a, List.mem_cons_self, t, hp, ?_⟩
            simpa [hp, extend, Counted.bind, Counted.add, Counted.pure] using hnext.symm

theorem candidate_le_scan {c : ℕ → ℕ → ℝ} {prev : ℕ → Option ℝ} {b : ℕ}
    {as : List ℕ} {a : ℕ} {s : ℝ} (ha : a ∈ as) (hp : prev a = some s) :
    ∃ t, (scan c prev b as).value = some t ∧ s + c a b ≤ t := by
  induction as with
  | nil => simp at ha
  | cons j js ih =>
      rcases List.mem_cons.mp ha with rfl | hrest
      · apply le_merge_right
        simp [hp, extend, Counted.add, Counted.bind, Counted.pure]
      · obtain ⟨t, ht, hst⟩ := ih hrest
        obtain ⟨u, hu, htu⟩ := le_merge_left (q := (extend (prev j) (c j b)).value) ht
        exact ⟨u, hu, hst.trans htu⟩

/-- Build a complete new endpoint row, reusing one stored previous row. -/
def row (c : ℕ → ℕ → ℝ) (prev : ℕ → Option ℝ) : ℕ → Counted (ℕ → Option ℝ)
  | 0 => Counted.pure (fun _ => none)
  | n + 1 => (row c prev n).bind fun table =>
      (scan c prev (n + 1) (List.range (n + 1))).bind fun v =>
        Counted.pure (Function.update table (n + 1) v)

theorem row_value (c : ℕ → ℕ → ℝ) (prev : ℕ → Option ℝ) (n : ℕ) :
    ∀ b ≤ n, (row c prev n).value b = (scan c prev b (List.range b)).value := by
  induction n with
  | zero =>
      intro b hb
      have : b = 0 := by omega
      subst b
      rfl
  | succ n ih =>
      intro b hb
      change Function.update (row c prev n).value (n + 1)
        (scan c prev (n + 1) (List.range (n + 1))).value b = _
      by_cases h : b = n + 1
      · subst b; rw [Function.update_self]
      · rw [Function.update_of_ne h]; exact ih b (by omega)

theorem row_work_le (c : ℕ → ℕ → ℝ) (prev : ℕ → Option ℝ) (n : ℕ) :
    (row c prev n).work ≤ n * (n + 1) := by
  induction n with
  | zero => simp [row, Counted.pure]
  | succ n ih =>
      change (row c prev n).work +
        ((scan c prev (n + 1) (List.range (n + 1))).work + 0) ≤ _
      have h := scan_work_le c prev (n + 1) (List.range (n + 1))
      simp only [List.length_range] at h
      nlinarith

/-- Reachable entries are genuine paths and dominate every path of this length. -/
def RowSpec (c : ℕ → ℕ → ℝ) (N k : ℕ) (table : ℕ → Option ℝ) : Prop :=
  (∀ b ≤ N, ∀ s, table b = some s → CostPath c b k s) ∧
  (∀ b ≤ N, ∀ s, CostPath c b k s → ∃ t, table b = some t ∧ s ≤ t)

def initialRow (b : ℕ) : Option ℝ := if b = 0 then some 0 else none

theorem initialRow_spec (c : ℕ → ℕ → ℝ) (N : ℕ) : RowSpec c N 0 initialRow := by
  constructor
  · intro b _ s hs
    by_cases hb : b = 0
    · subst b
      have hs0 : s = 0 := by simpa [initialRow] using hs.symm
      subst s; exact CostPath.zero
    · simp [initialRow, hb] at hs
  · intro b _ s hp
    cases hp
    exact ⟨0, by simp [initialRow], le_rfl⟩

theorem row_spec {c : ℕ → ℕ → ℝ} {N k : ℕ} {prev : ℕ → Option ℝ}
    (hp : RowSpec c N k prev) : RowSpec c N (k + 1) (row c prev N).value := by
  constructor
  · intro b hb s hs
    rw [row_value c prev N b hb] at hs
    obtain ⟨a, ha, t, ht, rfl⟩ := scan_some hs
    have hab := List.mem_range.mp ha
    exact CostPath.step hab (hp.1 a (by omega) t ht)
  · intro b hb s hs
    cases hs with
    | @step a b k s hab hpath =>
      obtain ⟨t, ht, hst⟩ := hp.2 a (by omega) s hpath
      obtain ⟨u, hu, htu⟩ := candidate_le_scan (c := c) (b := b)
        (List.mem_range.mpr hab) ht
      refine ⟨u, ?_, (add_le_add hst le_rfl).trans htu⟩
      rw [row_value c prev N b hb]
      exact hu

/-- Further charged real primitives used in path-score normalization. -/
def times (a b : ℝ) : Counted ℝ := ⟨a * b, 1⟩
def quotient (a b : ℝ) : Counted ℝ := ⟨a / b, 1⟩

def score (k : ℕ) (p : Option ℝ) : Counted ℝ :=
  match p with
  | none => Counted.pure 0
  | some s => (times 2 s).bind fun num =>
      (Counted.add (k : ℝ) 1).bind fun den => quotient num den

theorem score_work_le (k : ℕ) (p : Option ℝ) : (score k p).work ≤ 3 := by
  cases p <;> simp [score, times, quotient, Counted.pure, Counted.bind, Counted.add]

/-- Evaluate every reachable endpoint score, keeping the actual zero-path baseline. -/
def bestInRow (table : ℕ → Option ℝ) (k : ℕ) : List ℕ → Counted ℝ
  | [] => Counted.pure 0
  | b :: bs => (bestInRow table k bs).bind fun prev =>
      (score k (table b)).bind fun next => Counted.max prev next

theorem bestInRow_work_le (table : ℕ → Option ℝ) (k : ℕ) (bs : List ℕ) :
    (bestInRow table k bs).work ≤ 4 * bs.length := by
  induction bs with
  | nil => simp [bestInRow, Counted.pure]
  | cons b bs ih =>
      change (bestInRow table k bs).work + ((score k (table b)).work + 1) ≤ _
      have h := score_work_le k (table b)
      simp only [List.length_cons]
      omega

theorem bestInRow_nonneg (table : ℕ → Option ℝ) (k : ℕ) (bs : List ℕ) :
    0 ≤ (bestInRow table k bs).value := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih => exact ih.trans (le_max_left _ _)

theorem bestInRow_le {table : ℕ → Option ℝ} {k : ℕ} {bs : List ℕ} {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ b ∈ bs, ∀ s, table b = some s → 2 * s / ((k : ℝ) + 1) ≤ M) :
    (bestInRow table k bs).value ≤ M := by
  induction bs with
  | nil => exact hM
  | cons b bs ih =>
      apply max_le (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
      cases hb : table b with
      | none => simpa [hb, score, Counted.pure] using hM
      | some s => exact h b List.mem_cons_self s hb

theorem score_le_bestInRow {table : ℕ → Option ℝ} {k : ℕ} {bs : List ℕ}
    {b : ℕ} {s : ℝ} (hb : b ∈ bs) (hs : table b = some s) :
    2 * s / ((k : ℝ) + 1) ≤ (bestInRow table k bs).value := by
  induction bs with
  | nil => simp at hb
  | cons j js ih =>
      rcases List.mem_cons.mp hb with rfl | hrest
      · change _ ≤ max _ (score k (table b)).value
        rw [hs]
        exact le_max_right _ _
      · exact (ih hrest).trans (le_max_left _ _)

structure State where
  table : ℕ → Option ℝ
  best : ℝ

/-- Each pass uses the stored predecessor row exactly once, scans all new
endpoint scores once, and compares the new maximum with the previous maximum. -/
def program (c : ℕ → ℕ → ℝ) (N : ℕ) : ℕ → Counted State
  | 0 => Counted.pure ⟨initialRow, 0⟩
  | k + 1 => (program c N k).bind fun old =>
      (row c old.table N).bind fun table =>
        (bestInRow table (k + 1) (List.range (N + 1))).bind fun next =>
          (Counted.max old.best next).bind fun best => Counted.pure ⟨table, best⟩

theorem program_row_spec (c : ℕ → ℕ → ℝ) (N k : ℕ) :
    RowSpec c N k (program c N k).value.table := by
  induction k with
  | zero => exact initialRow_spec c N
  | succ k ih => exact row_spec ih

theorem program_nonneg (c : ℕ → ℕ → ℝ) (N k : ℕ) :
    0 ≤ (program c N k).value.best := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

theorem program_le_threshold (c : ℕ → ℕ → ℝ) (N k : ℕ) :
    (program c N k).value.best ≤ FiniteMenuThreshold.threshold c N := by
  induction k with
  | zero => exact FiniteMenuThreshold.threshold_nonneg c N
  | succ k ih =>
      apply max_le ih
      apply bestInRow_le (FiniteMenuThreshold.threshold_nonneg c N)
      intro b hb s hs
      have hbN : b ≤ N := by have := List.mem_range.mp hb; omega
      exact FiniteMenuThreshold.score_le_threshold hbN
        ((row_spec (program_row_spec c N k)).1 b hbN s hs)

theorem score_le_program (c : ℕ → ℕ → ℝ) (N k : ℕ) :
    ∀ b j s, b ≤ N → j ≤ k → CostPath c b j s →
      2 * s / ((j : ℝ) + 1) ≤ (program c N k).value.best := by
  induction k with
  | zero =>
      intro b j s _ hj hp
      have hj0 : j = 0 := by omega
      subst j
      cases hp
      norm_num [program, Counted.pure]
  | succ k ih =>
      intro b j s hb hj hp
      by_cases hjk : j ≤ k
      · exact (ih b j s hb hjk hp).trans (le_max_left _ _)
      · have hjk' : j = k + 1 := by omega
        subst j
        obtain ⟨t, ht, hst⟩ := (row_spec (program_row_spec c N k)).2 b hb s hp
        have hscore : 2 * s / (((k + 1 : ℕ) : ℝ) + 1) ≤
            2 * t / (((k + 1 : ℕ) : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hrow := score_le_bestInRow (k := k + 1)
          (List.mem_range.mpr (show b < N + 1 by omega)) ht
        exact (hscore.trans hrow).trans (le_max_right _ _)

/-- Value correctness: the length-indexed dynamic program computes exactly
all anchored increasing paths' normalized maximum, including the zero path. -/
theorem program_threshold (c : ℕ → ℕ → ℝ) (N : ℕ) :
    (program c N N).value.best = FiniteMenuThreshold.threshold c N := by
  apply le_antisymm (program_le_threshold c N N)
  obtain ⟨b, k, s, hb, hp, heq⟩ := FiniteMenuThreshold.threshold_attained c N
  rw [← heq]
  exact score_le_program c N N b k s hb (hp.length_le_end.trans hb) hp

/-- The linear-in-length factor is obtained from the executed row scans. -/
theorem program_work_le (c : ℕ → ℕ → ℝ) (N k : ℕ) :
    (program c N k).work ≤ k * (N * (N + 1) + 4 * (N + 1) + 1) := by
  induction k with
  | zero => simp [program, Counted.pure]
  | succ k ih =>
      change (program c N k).work +
        ((row c (program c N k).value.table N).work +
          ((bestInRow (row c (program c N k).value.table N).value (k + 1)
            (List.range (N + 1))).work + (1 + 0))) ≤ _
      have hr := row_work_le c (program c N k).value.table N
      have hs := bestInRow_work_le (row c (program c N k).value.table N).value
        (k + 1) (List.range (N + 1))
      simp only [List.length_range] at hs
      nlinarith

/-- An explicit cubic arithmetic-operation bound for the actual threshold
algorithm on N+1 vertices, valid also for N=0. -/
theorem threshold_work_le (c : ℕ → ℕ → ℝ) (N : ℕ) :
    (program c N N).work ≤ 6 * (N + 1) ^ 3 := by
  have h := program_work_le c N N
  calc
    (program c N N).work ≤ N * (N * (N + 1) + 4 * (N + 1) + 1) := h
    _ ≤ 6 * (N + 1) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3)]

end ItoPort.PathLengthDynamicProgrammingCost
