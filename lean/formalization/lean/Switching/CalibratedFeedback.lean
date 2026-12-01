import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic calibrated feedback and absence of finite accumulation

This file covers the deterministic claims in parts (a) and (b) of the
v5.5 supplement's calibrated-feedback lemma. The selector chooses an arbitrary
saturated target, not specifically the least target in the manuscript's
ordering. We prove its calibration, continuation, and idempotence. For a finite
label set and continuous biases we also prove openness of continuation sets
and closedness of switching sets. We do not assert Borel measurability of this
choice-based selector, stopping-time properties, generator identities, CIR
facts, or finiteness of expected switch counts.

The separation estimate follows from the displayed Lipschitz inequalities.
The non-accumulation conclusion is then proved from continuity and bounded
monotone convergence of real switching times; it is not an assumption.
-/

namespace Switching.CalibratedFeedback

open Filter
open scoped Topology

/-- All bias differences satisfy the intervention-cost bound at this state. -/
def Strip {ι X : Type*} (h : ι → X → ℝ) (cost : ℝ) (x : X) : Prop :=
  ∀ i j, h j x - h i x ≤ cost

/-- Including the current label in this strict inequality is harmless when
`cost > 0`; it agrees with the usual strict continuation condition. -/
def InContinuation {ι X : Type*} (h : ι → X → ℝ) (cost : ℝ) (x : X) (i : ι) : Prop :=
  ∀ j, h j x < h i x + cost

def IsMaximizer {ι X : Type*} (h : ι → X → ℝ) (x : X) (i : ι) : Prop :=
  ∀ j, h j x ≤ h i x

/-- A calibrated target is a global bias maximizer at the switching state. -/
theorem calibrated_maximizes {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i j : ι} (hstrip : Strip h cost x)
    (hcal : h j x = h i x + cost) : IsMaximizer h x j := by
  intro k
  have hk := hstrip i k
  linarith

theorem maximizer_in_continuation {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i : ι} (hcost : 0 < cost) (hmax : IsMaximizer h x i) :
    InContinuation h cost x i := by
  intro j
  have hj := hmax j
  linarith

/-- A calibrated switch cannot be followed by an immediate second switch
at the same state, because its target lies in strict continuation. -/
theorem calibrated_enters_continuation {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i j : ι} (hcost : 0 < cost) (hstrip : Strip h cost x)
    (hcal : h j x = h i x + cost) : InContinuation h cost x j :=
  maximizer_in_continuation hcost (calibrated_maximizes hstrip hcal)

theorem continuation_iff_no_saturated_target {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i : ι} (hstrip : Strip h cost x) :
    InContinuation h cost x i ↔ ¬ ∃ j, h j x = h i x + cost := by
  constructor
  · intro hc ⟨j, hj⟩
    have hlt := hc j
    linarith
  · intro hn j
    have hs := hstrip i j
    by_contra hnot
    exact hn ⟨j, by linarith⟩

/-- An explicit calibrated rule. Its arbitrary tie choice is intentional;
no measurability claim is made for this selector. -/
noncomputable def selector {ι X : Type*} (h : ι → X → ℝ) (cost : ℝ) (x : X) (i : ι) : ι := by
  classical
  exact if hs : ∃ j, h j x = h i x + cost then Classical.choose hs else i

theorem selector_stays_on_continuation {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i : ι} (hc : InContinuation h cost x i) : selector h cost x i = i := by
  classical
  have hs : ¬ ∃ j, h j x = h i x + cost := by
    rintro ⟨j, hj⟩
    have hlt := hc j
    linarith
  simp [selector, hs]

theorem selector_calibrated_when_changed {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i : ι} (hne : selector h cost x i ≠ i) :
    h (selector h cost x i) x = h i x + cost := by
  classical
  by_cases hs : ∃ j, h j x = h i x + cost
  · simpa [selector, hs] using Classical.choose_spec hs
  · simp [selector, hs] at hne

theorem selector_in_continuation {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i : ι} (hcost : 0 < cost) (hstrip : Strip h cost x) :
    InContinuation h cost x (selector h cost x i) := by
  classical
  by_cases hs : ∃ j, h j x = h i x + cost
  · simp only [selector, dite_eq_left hs]
    exact calibrated_enters_continuation hcost hstrip (Classical.choose_spec hs)
  · simpa [selector, hs] using (continuation_iff_no_saturated_target hstrip).2 hs

theorem selector_idempotent {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i : ι} (hcost : 0 < cost) (hstrip : Strip h cost x) :
    selector h cost x (selector h cost x i) = selector h cost x i :=
  selector_stays_on_continuation (selector_in_continuation hcost hstrip)

/-- The rule changes labels exactly on the complement of continuation. -/
theorem selector_eq_self_iff_continuation {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i : ι} (hcost : 0 < cost) (hstrip : Strip h cost x) :
    selector h cost x i = i ↔ InContinuation h cost x i := by
  constructor
  · intro heq
    have hc := selector_in_continuation (i := i) hcost hstrip
    rwa [heq] at hc
  · exact selector_stays_on_continuation

theorem selector_changes_iff {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i : ι} (hcost : 0 < cost) (hstrip : Strip h cost x) :
    selector h cost x i ≠ i ↔ ¬ InContinuation h cost x i :=
  not_congr (selector_eq_self_iff_continuation hcost hstrip)

theorem selector_maximizes_when_changed {ι X : Type*} {h : ι → X → ℝ} {cost : ℝ}
    {x : X} {i : ι} (hstrip : Strip h cost x) (hne : selector h cost x i ≠ i) :
    IsMaximizer h x (selector h cost x i) :=
  calibrated_maximizes hstrip (selector_calibrated_when_changed hne)

/-- Finiteness enters the topological claim through a finite intersection. -/
theorem continuation_isOpen {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (h : ι → X → ℝ) (cost : ℝ) (hcont : ∀ i, Continuous (h i)) (i : ι) :
    IsOpen {x | InContinuation h cost x i} := by
  have heq : {x | InContinuation h cost x i} =
      ⋂ j, {x | h j x < h i x + cost} := by
    ext x
    simp [InContinuation]
  rw [heq]
  exact isOpen_iInter_of_finite (fun j => isOpen_lt (hcont j) ((hcont i).add continuous_const))

theorem switching_set_isClosed {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (h : ι → X → ℝ) (cost : ℝ) (hcont : ∀ i, Continuous (h i)) (i : ι) :
    IsClosed {x | ¬ InContinuation h cost x i} :=
  (continuation_isOpen h cost hcont i).isClosed_compl

/-- Closedness holds for the actual set where the selector changes labels,
not only for an independently named continuation complement. -/
theorem selector_switching_set_isClosed {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (h : ι → X → ℝ) (cost : ℝ) (hcost : 0 < cost)
    (hstrip : ∀ x, Strip h cost x) (hcont : ∀ i, Continuous (h i)) (i : ι) :
    IsClosed {x | selector h cost x i ≠ i} := by
  have heq : {x | selector h cost x i ≠ i} = {x | ¬ InContinuation h cost x i} := by
    ext x
    exact selector_changes_iff hcost (hstrip x)
  rw [heq]
  exact switching_set_isClosed h cost hcont i

/-- A raw real-valued formulation of the common Lipschitz bound. -/
def CommonLipschitz {ι : Type*} (h : ι → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ i x y, |h i x - h i y| ≤ L * |x - y|

/-- The undivided separation estimate remains meaningful at `L = 0`. -/
theorem separation_undivided {ι : Type*} {h : ι → ℝ → ℝ} {L cost x y : ℝ}
    {i j : ι} (hlip : CommonLipschitz h L) (hmax : IsMaximizer h x i)
    (hcal : h j y = h i y + cost) : cost ≤ 2 * L * |y - x| := by
  have hi := (abs_le.mp (hlip i y x)).1
  have hj := (abs_le.mp (hlip j y x)).2
  have hm := hmax j
  linarith

theorem state_separation {ι : Type*} {h : ι → ℝ → ℝ} {L cost x y : ℝ}
    {i j : ι} (hL : 0 < L) (hlip : CommonLipschitz h L)
    (hmax : IsMaximizer h x i) (hcal : h j y = h i y + cost) :
    cost / (2 * L) ≤ |y - x| := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * L)).2
  have hs := separation_undivided hlip hmax hcal
  nlinarith

/-- At zero Lipschitz constant no calibrated switch can leave a label that
was a maximizer at any previous state. No division by zero is used. -/
theorem no_switch_from_maximizer_at_zero {ι : Type*} {h : ι → ℝ → ℝ}
    {cost x y : ℝ} {i j : ι} (hcost : 0 < cost) (hlip : CommonLipschitz h 0)
    (hmax : IsMaximizer h x i) : h j y ≠ h i y + cost := by
  intro hcal
  have hs := separation_undivided hlip hmax hcal
  simp only [mul_zero, zero_mul] at hs
  linarith

/-- Starting from an arbitrary initial label, at most the first calibrated
switch is possible when all biases have zero Lipschitz constant. -/
theorem no_second_switch_at_zero {ι : Type*} {h : ι → ℝ → ℝ}
    {cost x y : ℝ} {i j k : ι} (hcost : 0 < cost) (hlip : CommonLipschitz h 0)
    (hstrip : Strip h cost x) (hfirst : h j x = h i x + cost) :
    h k y ≠ h j y + cost :=
  no_switch_from_maximizer_at_zero hcost hlip (calibrated_maximizes hstrip hfirst)

/-- Continuity rules out positive separation along any sequence of times
converging to a finite real time. Monotonicity is not needed for this step. -/
theorem no_finite_accumulation_of_separation {X : ℝ → ℝ} {t : ℕ → ℝ} {T δ : ℝ}
    (hX : Continuous X) (hδ : 0 < δ) (ht : Tendsto t atTop (𝓝 T))
    (hsep : ∀ n, δ ≤ |X (t (n + 1)) - X (t n)|) : False := by
  have hx : Tendsto (fun n => X (t n)) atTop (𝓝 (X T)) :=
    hX.continuousAt.tendsto.comp ht
  have hxnext : Tendsto (fun n => X (t (n + 1))) atTop (𝓝 (X T)) :=
    hx.comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun n => |X (t (n + 1)) - X (t n)|) atTop (𝓝 0) := by
    simpa using (hxnext.sub hx).abs
  have hnonpos : δ ≤ 0 := ge_of_tendsto' hd hsep
  linarith

/-- In particular, monotone separated switching times cannot be bounded. -/
theorem separated_times_not_bddAbove {X : ℝ → ℝ} {t : ℕ → ℝ} {δ : ℝ}
    (hX : Continuous X) (hδ : 0 < δ) (hmono : Monotone t)
    (hsep : ∀ n, δ ≤ |X (t (n + 1)) - X (t n)|) :
    ¬ BddAbove (Set.range t) := by
  intro hb
  exact no_finite_accumulation_of_separation hX hδ (tendsto_atTop_ciSup hmono hb) hsep

theorem separated_times_tendsto_atTop {X : ℝ → ℝ} {t : ℕ → ℝ} {δ : ℝ}
    (hX : Continuous X) (hδ : 0 < δ) (hmono : Monotone t)
    (hsep : ∀ n, δ ≤ |X (t (n + 1)) - X (t n)|) : Tendsto t atTop atTop :=
  tendsto_atTop_atTop_of_monotone' hmono (separated_times_not_bddAbove hX hδ hmono hsep)

/-- Escape to infinity entails finitely many indexed switches before every
finite time. This is pathwise finiteness, not an expectation bound. -/
theorem finite_indices_before_of_tendsto {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (T : ℝ) :
    Set.Finite {n | t n ≤ T} := by
  have he : ∀ᶠ n in atTop, T < t n := ht.eventually (eventually_gt_atTop T)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  apply (Set.finite_lt_nat N).subset
  intro n hn
  by_contra hnot
  have hge : N ≤ n := le_of_not_gt hnot
  have hlt := hN n hge
  exact (not_lt_of_ge hn) hlt

/-- For a calibrated switching sequence the first label may be arbitrary.
Every later label is a maximizer by calibration and the strip inequality;
the tail therefore has the derived positive state separation. -/
theorem calibrated_times_tendsto_atTop {ι : Type*} {h : ι → ℝ → ℝ}
    {X : ℝ → ℝ} {t : ℕ → ℝ} {labels : ℕ → ι} {L cost : ℝ}
    (hcost : 0 < cost) (hL : 0 ≤ L) (hlip : CommonLipschitz h L)
    (hstrip : ∀ x, Strip h cost x) (hX : Continuous X) (hmono : Monotone t)
    (hcal : ∀ n, h (labels (n + 1)) (X (t (n + 1))) =
      h (labels n) (X (t (n + 1))) + cost) : Tendsto t atTop atTop := by
  by_cases hz : L = 0
  · subst L
    exact False.elim (no_second_switch_at_zero hcost hlip (hstrip _) (hcal 0) (hcal 1))
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hz)
    have hδ : 0 < cost / (2 * L) := div_pos hcost (by positivity)
    have htailmono : Monotone (fun n => t (n + 1)) := by
      intro a b hab
      exact hmono (Nat.add_le_add_right hab 1)
    have hsep : ∀ n, cost / (2 * L) ≤ |X (t ((n + 1) + 1)) - X (t (n + 1))| := by
      intro n
      exact state_separation hLpos hlip (calibrated_maximizes (hstrip _) (hcal n)) (hcal (n + 1))
    exact (tendsto_add_atTop_iff_nat 1).1
      (separated_times_tendsto_atTop hX hδ htailmono hsep)

/-- A deterministic, finite-time non-accumulation conclusion for the
calibrated sequence, including the zero-Lipschitz case. -/
theorem calibrated_finite_indices_before {ι : Type*} {h : ι → ℝ → ℝ}
    {X : ℝ → ℝ} {t : ℕ → ℝ} {labels : ℕ → ι} {L cost : ℝ}
    (hcost : 0 < cost) (hL : 0 ≤ L) (hlip : CommonLipschitz h L)
    (hstrip : ∀ x, Strip h cost x) (hX : Continuous X) (hmono : Monotone t)
    (hcal : ∀ n, h (labels (n + 1)) (X (t (n + 1))) =
      h (labels n) (X (t (n + 1))) + cost) (T : ℝ) :
    Set.Finite {n | t n ≤ T} :=
  finite_indices_before_of_tendsto
    (calibrated_times_tendsto_atTop hcost hL hlip hstrip hX hmono hcal) T

end Switching.CalibratedFeedback
