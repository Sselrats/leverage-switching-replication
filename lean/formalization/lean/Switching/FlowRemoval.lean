import Switching.CompactBalance
import Switching.FlowBypass

/-!
# Removing a label from the actual switching-flow vector

The incoming and outgoing incident measures are assumed equal. An actual
Radon–Nikodym bypass removes all edges incident to the selected label,
preserves compact-test balance and occupation, and decreases positive flat
switching cost when the common incident measure is nonzero.

The identification of the two incident measures from zero occupation and
compact-test balance is a separate measure-determination step.
-/

noncomputable section
namespace Switching.FlowRemoval

open MeasureTheory Set OccupationGap
open scoped BigOperators

variable {Label : Type*} [Fintype Label] [DecidableEq Label]

/-- Extend an off-diagonal edge array to a matrix with zero diagonal. -/
def matrix {V : Type*} [Zero V] (f : Edge Label → V) (i j : Label) : V :=
  if h : i ≠ j then f ⟨(i, j), h⟩ else 0

omit [Fintype Label] in
theorem matrix_self {V : Type*} [Zero V] (f : Edge Label → V) (i : Label) :
    matrix f i i = 0 := by simp [matrix]

theorem sum_matrix {V : Type*} [AddCommMonoid V] (f : Edge Label → V) :
    (∑ i, ∑ j, matrix f i j) = ∑ e, f e := by
  rw [← Fintype.sum_prod_type (fun p : Label × Label => matrix f p.1 p.2)]
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun p : Label × Label => p.1 ≠ p.2) (fun p => matrix f p.1 p.2)
  have hyes : (∑ e : Edge Label, matrix f e.val.1 e.val.2) = ∑ e, f e := by
    apply Finset.sum_congr rfl
    intro e _
    simp only [matrix, dite_eq_left e.property]
  have hno : (∑ e : {p : Label × Label // ¬p.1 ≠ p.2}, matrix f e.val.1 e.val.2) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    exact dite_eq_right e.property
  rw [hyes, hno, add_zero] at h
  exact h.symm

theorem sum_edge_target {V : Type*} [AddCommMonoid V] (f : Edge Label → V) (i : Label) :
    (∑ e, if e.val.2 = i then f e else 0) = ∑ j, matrix f j i := by
  rw [← sum_matrix]
  have heq : ∀ j l, matrix (fun e : Edge Label => if e.val.2 = i then f e else 0) j l =
      if l = i then matrix f j l else 0 := by
    intro j l
    by_cases hjl : j = l <;> by_cases hli : l = i <;> simp [matrix, hjl, hli]
  simp_rw [heq]
  simp

theorem sum_edge_source {V : Type*} [AddCommMonoid V] (f : Edge Label → V) (i : Label) :
    (∑ e, if e.val.1 = i then f e else 0) = ∑ j, matrix f i j := by
  rw [← sum_matrix]
  have heq : ∀ j l, matrix (fun e : Edge Label => if e.val.1 = i then f e else 0) j l =
      if j = i then matrix f j l else 0 := by
    intro j l
    by_cases hjl : j = l <;> by_cases hji : j = i <;> simp [matrix, hjl, hji]
  simp_rw [heq]
  rw [Finset.sum_comm]
  simp

/-- Delete the row and column of a matrix at the selected label. -/
def keep {V : Type*} [Zero V] (f : Label → Label → V) (k i j : Label) : V :=
  if i = k ∨ j = k then 0 else f i j

theorem keep_row_add {V : Type*} [AddCommMonoid V] (f : Label → Label → V)
    (k i : Label) (hik : i ≠ k) :
    (∑ j, keep f k i j) + f i k = ∑ j, f i j := by
  calc
    _ = ∑ j, (keep f k i j + if j = k then f i j else 0) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = ∑ j, f i j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hjk : j = k <;> simp [keep, hik, hjk]

theorem keep_column_add {V : Type*} [AddCommMonoid V] (f : Label → Label → V)
    (k i : Label) (hik : i ≠ k) :
    (∑ j, keep f k j i) + f k i = ∑ j, f j i := by
  calc
    _ = ∑ j, (keep f k j i + if j = k then f j i else 0) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = ∑ j, f j i := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hjk : j = k <;> simp [keep, hik, hjk]

theorem keep_total_add {V : Type*} [AddCommMonoid V] (f : Label → Label → V)
    (k : Label) (hkk : f k k = 0) :
    (∑ i, ∑ j, keep f k i j) + (∑ i, f i k) + (∑ j, f k j) = ∑ i, ∑ j, f i j := by
  have heq : ∀ i j, f i j = keep f k i j +
      (if j = k then f i j else 0) + (if i = k then f i j else 0) := by
    intro i j
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [keep, hi, hj, hkk]
  conv_rhs => arg 2; ext i; arg 2; ext j; rw [heq i j]
  simp only [Finset.sum_add_distrib]
  simp

def incoming (n : Edge Label → Measure ℝ) (k i : Label) : Measure ℝ := matrix n i k
def outgoing (n : Edge Label → Measure ℝ) (k i : Label) : Measure ℝ := matrix n k i

def remaining (n : Edge Label → Measure ℝ) (k : Label) (e : Edge Label) : Measure ℝ :=
  if e.val.1 = k ∨ e.val.2 = k then 0 else n e

def added (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    (i j : Label) : Measure ℝ := FlowBypass.offDiagonal a (incoming n k) (outgoing n k) i j

def modified (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    (e : Edge Label) : Measure ℝ := remaining n k e + added n k a e.val.1 e.val.2

instance matrix_finite (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (i j : Label) : IsFiniteMeasure (matrix n i j) := by
  unfold matrix
  split_ifs <;> infer_instance

instance remaining_finite (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (k : Label) (e : Edge Label) : IsFiniteMeasure (remaining n k e) := by
  unfold remaining
  split_ifs <;> infer_instance

theorem added_finite (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    [IsFiniteMeasure a] (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (i j : Label) : IsFiniteMeasure (added n k a i j) := by
  exact isFiniteMeasure_of_le a ((FlowBypass.offDiagonal_le a _ _ i j).trans
    (FlowBypass.coupling_le a _ _ hin hout i j))

theorem modified_finite (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (k : Label) (a : Measure ℝ) [IsFiniteMeasure a]
    (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (e : Edge Label) : IsFiniteMeasure (modified n k a e) := by
  have : IsFiniteMeasure (added n k a e.val.1 e.val.2) := added_finite n k a hin hout _ _
  unfold modified
  infer_instance

omit [Fintype Label] in
theorem matrix_modified (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    (i j : Label) :
    matrix (modified n k a) i j = keep (matrix n) k i j + added n k a i j := by
  by_cases hij : i = j
  · subst j
    simp [matrix, keep, added, FlowBypass.offDiagonal]
  · simp [matrix, modified, remaining, keep, hij]

theorem added_incident_zero (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    [IsFiniteMeasure a] (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (i j : Label) (h : i = k ∨ j = k) : added n k a i j = 0 := by
  apply le_antisymm _ bot_le
  apply (FlowBypass.offDiagonal_le a _ _ i j).trans
  rcases h with hi | hj
  · subst i
    have hr := FlowBypass.coupling_row a (incoming n k) (outgoing n k) hin hout k
    have hle := FlowBypass.component_le_sum (incoming n k k) _ hr j
    rw [show incoming n k k = 0 by simp [incoming, matrix]] at hle
    exact hle
  · subst j
    have hc := FlowBypass.coupling_column a (incoming n k) (outgoing n k) hin hout k
    have hle := FlowBypass.component_le_sum (outgoing n k k) _ hc i
    rw [show outgoing n k k = 0 by simp [outgoing, matrix]] at hle
    exact hle

/-- Every actual edge with an endpoint at the selected label is removed. -/
theorem modified_incident_zero (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    [IsFiniteMeasure a] (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (e : Edge Label) (h : e.val.1 = k ∨ e.val.2 = k) : modified n k a e = 0 := by
  simp [modified, remaining, h, added_incident_zero n k a hin hout _ _ h]

/-- The full modified matrix preserves incoming minus outgoing measure at every label. -/
theorem flow_balance (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    [IsFiniteMeasure a] (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (i : Label) :
    (∑ j, matrix (modified n k a) j i) + (∑ j, matrix n i j) =
      (∑ j, matrix (modified n k a) i j) + (∑ j, matrix n j i) := by
  simp_rw [matrix_modified, Finset.sum_add_distrib]
  by_cases hik : i = k
  · subst i
    have hrow : ∀ j, added n k a k j = 0 := fun j =>
      added_incident_zero n k a hin hout k j (Or.inl rfl)
    have hcol : ∀ j, added n k a j k = 0 := fun j =>
      added_incident_zero n k a hin hout j k (Or.inr rfl)
    simp only [hrow, hcol, keep, or_true, true_or, ite_true, Finset.sum_const_zero, zero_add]
    exact hout.trans hin.symm
  · rw [← keep_row_add (matrix n) k i hik, ← keep_column_add (matrix n) k i hik]
    have hb := FlowBypass.bypass_balance a (incoming n k) (outgoing n k) hin hout i
    change (∑ j, added n k a i j) + matrix n k i =
      (∑ j, added n k a j i) + matrix n i k at hb
    calc
      _ = (∑ j, keep (matrix n) k j i) + (∑ j, keep (matrix n) k i j) +
          ((∑ j, added n k a j i) + matrix n i k) := by simp only [add_assoc, add_left_comm, add_comm]
      _ = (∑ j, keep (matrix n) k j i) + (∑ j, keep (matrix n) k i j) +
          ((∑ j, added n k a i j) + matrix n k i) := by rw [hb]
      _ = _ := by simp only [add_assoc, add_left_comm, add_comm]

omit [Fintype Label] in
theorem matrix_integral (n : Edge Label → Measure ℝ) (φ : ℝ → ℝ) (i j : Label) :
    matrix (fun e => ∫ x, φ x ∂n e) i j = ∫ x, φ x ∂matrix n i j := by
  by_cases hij : i = j <;> simp [matrix, hij]

theorem labelBalance_eq_matrix (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (i : Label) (φ : CompactBalance.TestFunction) :
    CompactBalance.labelBalance F m n i φ =
      (∫ x, GeneratorIdentity.generator F φ x ∂m i) +
        (∫ x, φ x ∂(∑ j, matrix n j i)) - (∫ x, φ x ∂(∑ j, matrix n i j)) := by
  unfold CompactBalance.labelBalance
  rw [sum_edge_target, sum_edge_source]
  simp_rw [matrix_integral]
  rw [integral_finsetSum_measure (fun j _ => φ.integrable (matrix n j i)),
    integral_finsetSum_measure (fun j _ => φ.integrable (matrix n i j))]

/-- Occupation is unchanged. The incident measure equality alone suffices for
preservation of each compact-test balance value. -/
theorem labelBalance_preserved (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (k : Label) (a : Measure ℝ) [IsFiniteMeasure a]
    (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (i : Label) (φ : CompactBalance.TestFunction) :
    CompactBalance.labelBalance F m (modified n k a) i φ =
      CompactBalance.labelBalance F m n i φ := by
  have : ∀ e, IsFiniteMeasure (modified n k a e) := modified_finite n k a hin hout
  rw [labelBalance_eq_matrix, labelBalance_eq_matrix]
  have hb := congrArg (fun μ : Measure ℝ => ∫ x, φ x ∂μ) (flow_balance n k a hin hout i)
  rw [integral_add_measure (φ.integrable _) (φ.integrable _),
    integral_add_measure (φ.integrable _) (φ.integrable _)] at hb
  linarith

theorem satisfies_preserved (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (k : Label) (a : Measure ℝ) [IsFiniteMeasure a]
    (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (hbalance : CompactBalance.Satisfies F m n) :
    CompactBalance.Satisfies F m (modified n k a) := by
  intro i φ
  rw [labelBalance_preserved F m n k a hin hout]
  exact hbalance i φ

/-- The old incident flow is replaced by exactly the discarded-diagonal bypass. -/
theorem total_modified (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a) :
    (∑ e, modified n k a e) + a + a =
      (∑ e, n e) + FlowBypass.bypass a (incoming n k) (outgoing n k) := by
  have hk := keep_total_add (matrix n) k (matrix_self n k)
  change (∑ i, ∑ j, keep (matrix n) k i j) + (∑ i, incoming n k i) +
    (∑ j, outgoing n k j) = ∑ i, ∑ j, matrix n i j at hk
  rw [hin, hout, sum_matrix] at hk
  rw [← sum_matrix (modified n k a)]
  simp_rw [matrix_modified, Finset.sum_add_distrib]
  change ((∑ i, ∑ j, keep (matrix n) k i j) +
    FlowBypass.bypass a (incoming n k) (outgoing n k)) + a + a = _
  calc
    _ = ((∑ i, ∑ j, keep (matrix n) k i j) + a + a) +
        FlowBypass.bypass a (incoming n k) (outgoing n k) := by ac_rfl
    _ = _ := by rw [hk]

theorem switching_mass_identity (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (k : Label) (a : Measure ℝ) [IsFiniteMeasure a]
    (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a) :
    (∑ e, (modified n k a e).real univ) + 2 * a.real univ =
      (∑ e, (n e).real univ) + (FlowBypass.bypass a (incoming n k) (outgoing n k)).real univ := by
  have : ∀ e, IsFiniteMeasure (modified n k a e) := modified_finite n k a hin hout
  have : IsFiniteMeasure (FlowBypass.bypass a (incoming n k) (outgoing n k)) :=
    FlowBypass.bypass_finite a _ _ hin hout
  have ht := congrArg (fun μ : Measure ℝ => μ.real univ) (total_modified n k a hin hout)
  rw [measureReal_add_apply (μ₁ := (∑ e, modified n k a e) + a) (μ₂ := a),
    measureReal_add_apply (μ₁ := ∑ e, modified n k a e) (μ₂ := a),
    measureReal_add_apply (μ₁ := ∑ e, n e)
      (μ₂ := FlowBypass.bypass a (incoming n k) (outgoing n k))] at ht
  rw [← FlowBypass.family_real_mass (∑ e, modified n k a e) (modified n k a) rfl univ,
    ← FlowBypass.family_real_mass (∑ e, n e) n rfl univ] at ht
  linarith

theorem switching_mass_lt (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (k : Label) (a : Measure ℝ) [IsFiniteMeasure a]
    (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a) (ha : a ≠ 0) :
    (∑ e, (modified n k a e).real univ) < ∑ e, (n e).real univ := by
  have : NeZero a := ⟨ha⟩
  have hpos : 0 < a.real univ := measureReal_univ_pos
  have hid := switching_mass_identity n k a hin hout
  have hb := FlowBypass.bypass_mass_le a (incoming n k) (outgoing n k) hin hout
  linarith

/-- The actual occupation objective strictly improves, with the same occupation
measures and the same running reward at every label. -/
theorem objective_strictly_improves (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (k : Label) (a : Measure ℝ) [IsFiniteMeasure a]
    (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (R : Label → ℝ → ℝ) {cost : ℝ} (hcost : 0 < cost) (ha : a ≠ 0) :
    objective m n R cost < objective m (modified n k a) R cost := by
  have h := mul_lt_mul_of_pos_left (switching_mass_lt n k a hin hout ha) hcost
  unfold objective
  linarith

/-- A fixed-occupation optimizer among finite compact-balanced switching vectors
cannot have a nonzero common incident measure. -/
theorem optimizer_common_measure_zero (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (k : Label) (a : Measure ℝ) [IsFiniteMeasure a]
    (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (R : Label → ℝ → ℝ) {cost : ℝ} (hcost : 0 < cost)
    (hbalance : CompactBalance.Satisfies F m n)
    (hoptimal : ∀ n' : Edge Label → Measure ℝ, (∀ e, IsFiniteMeasure (n' e)) →
      CompactBalance.Satisfies F m n' → objective m n' R cost ≤ objective m n R cost) :
    a = 0 := by
  by_contra ha
  have hbetter := objective_strictly_improves m n k a hin hout R hcost ha
  have hle := hoptimal (modified n k a) (modified_finite n k a hin hout)
    (satisfies_preserved F m n k a hin hout hbalance)
  exact (not_lt_of_ge hle) hbetter

theorem incident_zero_of_common_zero (n : Edge Label → Measure ℝ) (k : Label)
    (hin : ∑ i, incoming n k i = 0) (hout : ∑ i, outgoing n k i = 0)
    (e : Edge Label) (he : e.val.1 = k ∨ e.val.2 = k) : n e = 0 := by
  apply le_antisymm _ bot_le
  rcases he with hs | ht
  · subst k
    have h := FlowBypass.component_le_sum 0 (outgoing n e.val.1) hout e.val.2
    change matrix n e.val.1 e.val.2 ≤ 0 at h
    rw [matrix, dite_eq_left e.property] at h
    exact h
  · subst k
    have h := FlowBypass.component_le_sum 0 (incoming n e.val.2) hin e.val.1
    change matrix n e.val.1 e.val.2 ≤ 0 at h
    rw [matrix, dite_eq_left e.property] at h
    exact h

/-- The optimizer's individual incident edges vanish, not only their total mass. -/
theorem optimizer_incident_zero (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (k : Label) (a : Measure ℝ) [IsFiniteMeasure a]
    (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (R : Label → ℝ → ℝ) {cost : ℝ} (hcost : 0 < cost)
    (hbalance : CompactBalance.Satisfies F m n)
    (hoptimal : ∀ n' : Edge Label → Measure ℝ, (∀ e, IsFiniteMeasure (n' e)) →
      CompactBalance.Satisfies F m n' → objective m n' R cost ≤ objective m n R cost)
    (e : Edge Label) (he : e.val.1 = k ∨ e.val.2 = k) : n e = 0 := by
  have ha := optimizer_common_measure_zero F m n k a hin hout R hcost hbalance hoptimal
  exact incident_zero_of_common_zero n k (hin.trans ha) (hout.trans ha) e he

/-- A zero-occupation label has equal incident integrals for every compact test. -/
theorem incident_test_equality (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)] (k : Label)
    (hm : m k = 0) (hbalance : CompactBalance.Satisfies F m n)
    (φ : CompactBalance.TestFunction) :
    (∫ x, φ x ∂(∑ i, incoming n k i)) = ∫ x, φ x ∂(∑ i, outgoing n k i) := by
  have h := hbalance k φ
  rw [labelBalance_eq_matrix, hm, integral_zero_measure, zero_add] at h
  exact sub_eq_zero.mp h

theorem common_null (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    (hin : ∑ i, incoming n k i = a) (s : Set ℝ) (hn : ∀ e, n e s = 0) : a s = 0 := by
  rw [← hin, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  unfold incoming matrix
  split_ifs with h
  · exact hn ⟨(i, k), h⟩
  · simp

theorem modified_null (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    [IsFiniteMeasure a] (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    {s : Set ℝ} (hs : MeasurableSet s) (hn : ∀ e, n e s = 0) (e : Edge Label) :
    modified n k a e s = 0 := by
  have hle : added n k a e.val.1 e.val.2 ≤ a :=
    (FlowBypass.offDiagonal_le a _ _ _ _).trans (FlowBypass.coupling_le a _ _ hin hout _ _)
  have hz : added n k a e.val.1 e.val.2 s = 0 :=
    le_antisymm ((Measure.le_iff.mp hle s hs).trans_eq (common_null n k a hin s hn)) bot_le
  have hr : remaining n k e s = 0 := by
    unfold remaining
    split_ifs
    · simp
    · exact hn e
  rw [modified, Measure.add_apply, hr, hz, add_zero]

theorem common_positive (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    (hin : ∑ i, incoming n k i = a) (hpos : ∀ e, ∀ᵐ x ∂n e, 0 < x) :
    ∀ᵐ x ∂a, 0 < x := by
  have hn : ∀ e, n e (Iic 0) = 0 := by
    intro e
    have h := hpos e
    rw [ae_iff] at h
    simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using h
  rw [ae_iff]
  simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using common_null n k a hin (Iic 0) hn

theorem modified_positive (n : Edge Label → Measure ℝ) (k : Label) (a : Measure ℝ)
    [IsFiniteMeasure a] (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (hpos : ∀ e, ∀ᵐ x ∂n e, 0 < x) : ∀ e, ∀ᵐ x ∂modified n k a e, 0 < x := by
  have hn : ∀ e, n e (Iic 0) = 0 := by
    intro e
    have h := hpos e
    rw [ae_iff] at h
    simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using h
  intro e
  rw [ae_iff]
  simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using
    modified_null n k a hin hout measurableSet_Iic hn e

/-- The same optimality conclusion within the actual positive-state flow class. -/
theorem supported_optimizer_common_measure_zero (F : ℝ) (m : Label → Measure ℝ)
    (n : Edge Label → Measure ℝ) [∀ e, IsFiniteMeasure (n e)]
    (k : Label) (a : Measure ℝ) [IsFiniteMeasure a]
    (hin : ∑ i, incoming n k i = a) (hout : ∑ i, outgoing n k i = a)
    (R : Label → ℝ → ℝ) {cost : ℝ} (hcost : 0 < cost)
    (hpos : ∀ e, ∀ᵐ x ∂n e, 0 < x) (hbalance : CompactBalance.Satisfies F m n)
    (hoptimal : ∀ n' : Edge Label → Measure ℝ, (∀ e, IsFiniteMeasure (n' e)) →
      (∀ e, ∀ᵐ x ∂n' e, 0 < x) → CompactBalance.Satisfies F m n' →
        objective m n' R cost ≤ objective m n R cost) : a = 0 := by
  by_contra ha
  have hbetter := objective_strictly_improves m n k a hin hout R hcost ha
  have hle := hoptimal (modified n k a) (modified_finite n k a hin hout)
    (modified_positive n k a hin hout hpos) (satisfies_preserved F m n k a hin hout hbalance)
  exact (not_lt_of_ge hle) hbetter

end Switching.FlowRemoval
end
