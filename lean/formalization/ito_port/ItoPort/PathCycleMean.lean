import Switching.FiniteMenuThreshold

/-!
# The pair-cost graph, its cycle means, and its least nonnegative potential

This module supplies a graph interpretation of the actual finite-path threshold.
An edge is either an increasing edge of weight `2*c a b`, or a return from a
positive vertex to zero of weight zero. Walks carry actual lists of edges;
their weights and lengths are computed from these lists. Thus the return edge
is counted, and is not built into a definition of the desired mean identity.

The results are finite deterministic graph statements. The concrete Gamma-cost
specialization uses the previously proved analytic anchor dominance. Neither
a stochastic occupation flow nor a stochastic-control conclusion is assumed.
-/

noncomputable section

namespace ItoPort.PathCycleMean

open Switching Switching.PathCertificate

/-- The directed graph from the manuscript; there are no loops at zero. -/
def Edge (N a b : ℕ) : Prop :=
  a ≤ N ∧ b ≤ N ∧ (a < b ∨ (b = 0 ∧ 0 < a))

def edgeWeight (c : ℕ → ℕ → ℝ) (e : ℕ × ℕ) : ℝ :=
  if e.1 < e.2 then 2 * c e.1 e.2 else 0

/-- The list records each traversal, including repetitions in a closed walk. -/
inductive Walk (N : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | nil {a : ℕ} (ha : a ≤ N) : Walk N a a []
  | snoc {a b d : ℕ} {es : List (ℕ × ℕ)}
      (previous : Walk N a b es) (edge : Edge N b d) :
      Walk N a d (es ++ [(b, d)])

def walkWeight (c : ℕ → ℕ → ℝ) (es : List (ℕ × ℕ)) : ℝ :=
  (es.map (edgeWeight c)).sum

def walkMean (c : ℕ → ℕ → ℝ) (es : List (ℕ × ℕ)) : ℝ :=
  walkWeight c es / (es.length : ℝ)

@[simp] theorem walkWeight_nil (c : ℕ → ℕ → ℝ) : walkWeight c [] = 0 := by
  simp [walkWeight]

@[simp] theorem walkWeight_snoc (c : ℕ → ℕ → ℝ)
    (es : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    walkWeight c (es ++ [e]) = walkWeight c es + edgeWeight c e := by
  simp [walkWeight]

/-- Actual path-to-edge-list conversion, proved by the path constructors. -/
theorem costPath_to_walk {c : ℕ → ℕ → ℝ} {N b k : ℕ} {s : ℝ}
    (hp : CostPath c b k s) (hb : b ≤ N) :
    ∃ es, Walk N 0 b es ∧ es.length = k ∧ walkWeight c es = 2 * s := by
  induction hp with
  | zero => exact ⟨[], Walk.nil (Nat.zero_le N), rfl, by simp⟩
  | @step a b k s hab hp ih =>
    obtain ⟨es, hes, hlen, hweight⟩ := ih ((Nat.le_of_lt hab).trans hb)
    refine ⟨es ++ [(a, b)], Walk.snoc hes ⟨(Nat.le_of_lt hab).trans hb, hb,
      Or.inl hab⟩, ?_, ?_⟩
    · simp [hlen]
    · simp [hweight, edgeWeight, hab]
      ring

/-- Appending the genuine return edge gives exactly `K+1` edges and the
manuscript path value. Positivity of `K` excludes the artificial zero path. -/
theorem costPath_to_cycle {c : ℕ → ℕ → ℝ} {N b k : ℕ} {s : ℝ}
    (hp : CostPath c b k s) (hb : b ≤ N) (hk : 0 < k) :
    ∃ es, Walk N 0 0 es ∧ es.length = k + 1 ∧ walkWeight c es = 2 * s ∧
      walkMean c es = 2 * s / ((k : ℝ) + 1) := by
  obtain ⟨es, hes, hlen, hw⟩ := costPath_to_walk hp hb
  have hb0 : 0 < b := lt_of_lt_of_le hk hp.length_le_end
  refine ⟨es ++ [(b, 0)], Walk.snoc hes ⟨hb, Nat.zero_le N, Or.inr ⟨rfl, hb0⟩⟩,
    by simp [hlen], ?_, ?_⟩
  · simp [hw, edgeWeight]
  · simp [walkMean, hw, edgeWeight, hlen, Nat.cast_add, Nat.cast_one]

/-- An actual list contains only increasing traversals. -/
def IncreasingEdges (es : List (ℕ × ℕ)) : Prop :=
  ∀ a b, (a, b) ∈ es → a < b

theorem costPath_to_increasing_walk {c : ℕ → ℕ → ℝ} {N b k : ℕ} {s : ℝ}
    (hp : CostPath c b k s) (hb : b ≤ N) :
    ∃ es, Walk N 0 b es ∧ IncreasingEdges es ∧
      es.length = k ∧ walkWeight c es = 2 * s := by
  induction hp with
  | zero => exact ⟨[], Walk.nil (Nat.zero_le N), by simp [IncreasingEdges], rfl, by simp⟩
  | @step a b k s hab hp ih =>
    obtain ⟨es, hes, hinc, hlen, hweight⟩ := ih ((Nat.le_of_lt hab).trans hb)
    refine ⟨es ++ [(a, b)], Walk.snoc hes ⟨(Nat.le_of_lt hab).trans hb, hb,
      Or.inl hab⟩, ?_, by simp [hlen], ?_⟩
    · intro i j hij
      rcases List.mem_append.mp hij with hij | hij
      · exact hinc i j hij
      · have h : (i, j) = (a, b) := by simpa using hij
        cases h
        exact hab
    · simp [hweight, edgeWeight, hab]
      ring

theorem increasing_walk_to_costPath {c : ℕ → ℕ → ℝ} {N b : ℕ}
    {es : List (ℕ × ℕ)} (hw : Walk N 0 b es) (hinc : IncreasingEdges es) :
    CostPath c b es.length (walkWeight c es / 2) := by
  induction hw with
  | nil ha => simpa using CostPath.zero (c := c)
  | @snoc b d es hw he ih =>
    have hprefix : IncreasingEdges es := fun i j hij =>
      hinc i j (List.mem_append_left _ hij)
    have hbd : b < d := hinc b d (by simp)
    have hp := CostPath.step hbd (ih hprefix)
    convert hp using 1
    · simp
    · simp only [walkWeight_snoc, edgeWeight, ite_eq_left hbd]
      ring

theorem Walk.end_le {N a b : ℕ} {es : List (ℕ × ℕ)} (hw : Walk N a b es) : b ≤ N := by
  cases hw with
  | nil ha => exact ha
  | snoc _ he => exact he.2.1

/-- Exact correspondence with the existing finite enumeration, proved in
both directions through edge lists and their computed sums. -/
theorem mem_allPaths_iff_increasing_walk (c : ℕ → ℕ → ℝ) (N b k : ℕ) (s : ℝ) :
    (b, k, s) ∈ GeometricMenu.allPaths c N ↔
      ∃ es, Walk N 0 b es ∧ IncreasingEdges es ∧
        es.length = k ∧ walkWeight c es = 2 * s := by
  rw [GeometricMenu.mem_allPaths_iff]
  constructor
  · rintro ⟨hb, hp⟩
    exact costPath_to_increasing_walk hp hb
  · rintro ⟨es, hw, hinc, hlen, hweight⟩
    refine ⟨hw.end_le, ?_⟩
    have hp := increasing_walk_to_costPath (c := c) hw hinc
    rw [hlen, hweight] at hp
    convert hp using 1
    ring

/-- Nonnegative graph potentials are anchored at zero. Every graph edge,
including every return edge, imposes its ordinary difference inequality. -/
def PotentialConstraints (c : ℕ → ℕ → ℝ) (N : ℕ) (lambda : ℝ)
    (p : ℕ → ℝ) : Prop :=
  p 0 = 0 ∧ (∀ b, b ≤ N → 0 ≤ p b) ∧
    ∀ a b, Edge N a b → edgeWeight c (a, b) - lambda ≤ p b - p a

def leastPotential (c : ℕ → ℕ → ℝ) (lambda : ℝ) (b : ℕ) : ℝ :=
  2 * potential c (lambda / 2) b

/-- The existing dynamic program is genuinely componentwise least among
nonnegative increasing-edge supersolutions; no upper bound is assumed. -/
theorem leastPotential_le {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    {p : ℕ → ℝ} (hnonneg : ∀ b, b ≤ N → 0 ≤ p b)
    (hinc : ∀ a b, a < b → b ≤ N → 2 * c a b - lambda ≤ p b - p a)
    {b : ℕ} (hb : b ≤ N) : leastPotential c lambda b ≤ p b := by
  have aux : ∀ b w, WeightedPath c (lambda / 2) b w → b ≤ N → 2 * w ≤ p b := by
    intro b w hp
    induction hp with
    | zero b => intro hb; simpa using hnonneg b hb
    | @step a b w hab hp ih =>
      intro hb
      have hi := ih ((Nat.le_of_lt hab).trans hb)
      have he := hinc a b hab hb
      linarith
  exact aux b _ (potential_attained c (lambda / 2) b) hb

theorem leastPotential_constraints {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hthreshold : FiniteMenuThreshold.threshold c N ≤ lambda) :
    PotentialConstraints c N lambda (leastPotential c lambda) := by
  have hlambda := (FiniteMenuThreshold.threshold_nonneg c N).trans hthreshold
  have hupper := (FiniteMenuThreshold.threshold_le_iff_potential_bound hdom).mp hthreshold
  refine ⟨by simp [leastPotential], fun b _ => mul_nonneg (by norm_num)
    (potential_nonneg c (lambda / 2) b), ?_⟩
  intro a b he
  rcases he with ⟨ha, hb, hab | ⟨rfl, ha0⟩⟩
  · have hi := edge_le_potential c (lambda / 2) hab
    simp only [edgeWeight, ite_eq_left hab, leastPotential]
    linarith
  · have hi := hupper a ha
    simp only [edgeWeight, Nat.not_lt_zero, ite_false, leastPotential, potential_zero,
      mul_zero]
    linarith

/-- Telescoping along the actual edge list bounds every walk, without
assuming simplicity or an increasing-path representation. -/
theorem walkWeight_le {c : ℕ → ℕ → ℝ} {N a b : ℕ} {lambda : ℝ}
    {p : ℕ → ℝ} {es : List (ℕ × ℕ)} (hw : Walk N a b es)
    (hpot : ∀ a b, Edge N a b → edgeWeight c (a, b) - lambda ≤ p b - p a) :
    walkWeight c es ≤ (es.length : ℝ) * lambda + p b - p a := by
  induction hw with
  | nil ha => simp
  | @snoc b d es hw he ih =>
    have he' := hpot b d he
    rw [walkWeight_snoc]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith

theorem cycleMean_le {c : ℕ → ℕ → ℝ} {N a : ℕ} {lambda : ℝ}
    {p : ℕ → ℝ} {es : List (ℕ × ℕ)} (hw : Walk N a a es)
    (hne : es ≠ []) (hpot : PotentialConstraints c N lambda p) :
    walkMean c es ≤ lambda := by
  have hw' := walkWeight_le hw hpot.2.2
  have hlen : 0 < (es.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  apply (div_le_iff₀ hlen).mpr
  linarith

theorem threshold_le_of_constraints {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    {p : ℕ → ℝ} (hlambda : 0 ≤ lambda) (hpot : PotentialConstraints c N lambda p) :
    FiniteMenuThreshold.threshold c N ≤ lambda := by
  apply FiniteMenuThreshold.threshold_le_iff_nonempty_paths.mpr
  refine ⟨hlambda, ?_⟩
  intro b k s hb hp hk
  obtain ⟨es, hes, hlen, _, hm⟩ := costPath_to_cycle hp hb hk
  have hne : es ≠ [] := by intro he; simp [he] at hlen
  have hbound := cycleMean_le hes hne hpot
  rw [hm] at hbound
  have h := (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp hbound
  nlinarith

/-- The path threshold is exactly feasibility of the graph dual, and the
explicit recurrence supplies its least nonnegative feasible potential. -/
theorem threshold_le_iff_exists_potential {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    (hlambda : 0 ≤ lambda)
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b) :
    FiniteMenuThreshold.threshold c N ≤ lambda ↔
      ∃ p, PotentialConstraints c N lambda p := by
  exact ⟨fun h => ⟨_, leastPotential_constraints hdom h⟩,
    fun ⟨_, hp⟩ => threshold_le_of_constraints hlambda hp⟩

theorem leastPotential_le_feasible {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    {p : ℕ → ℝ} (hp : PotentialConstraints c N lambda p) {b : ℕ} (hb : b ≤ N) :
    leastPotential c lambda b ≤ p b := by
  apply leastPotential_le hp.2.1 _ hb
  intro a b hab hb
  have h := hp.2.2 a b ⟨(Nat.le_of_lt hab).trans hb, hb, Or.inl hab⟩
  simpa [edgeWeight, hab] using h

/-- All nonempty closed walks, with repeated vertices permitted. -/
def cycleMeans (c : ℕ → ℕ → ℝ) (N : ℕ) : Set ℝ :=
  {v | ∃ a es, Walk N a a es ∧ es ≠ [] ∧ walkMean c es = v}

/-- The finite enumeration really supplies a maximizing graph cycle; the
positive threshold condition removes its zero-edge bookkeeping record. -/
theorem threshold_mem_cycleMeans {c : ℕ → ℕ → ℝ} {N : ℕ}
    (hpos : 0 < FiniteMenuThreshold.threshold c N) :
    FiniteMenuThreshold.threshold c N ∈ cycleMeans c N := by
  obtain ⟨b, k, s, hb, hp, heq⟩ := FiniteMenuThreshold.threshold_attained c N
  have hk : 0 < k := by
    cases hp with
    | zero => simp at heq; linarith
    | step _ _ => omega
  obtain ⟨es, hes, hlen, _, hm⟩ := costPath_to_cycle hp hb hk
  refine ⟨0, es, hes, ?_, hm.trans heq⟩
  intro he
  simp [he] at hlen

/-- A maximum over the existing finite path enumeration equals the maximum
over actual nonempty closed graph walks, not merely a defined path score. -/
theorem threshold_isGreatest_cycleMeans {c : ℕ → ℕ → ℝ} {N : ℕ}
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hpos : 0 < FiniteMenuThreshold.threshold c N) :
    IsGreatest (cycleMeans c N) (FiniteMenuThreshold.threshold c N) := by
  refine ⟨threshold_mem_cycleMeans hpos, ?_⟩
  rintro v ⟨a, es, hw, hne, rfl⟩
  exact cycleMean_le hw hne (leastPotential_constraints hdom le_rfl)


/-- The threshold criterion is equivalent to the cycle inequalities for
every actual closed walk. The return traversal is present in `es.length`. -/
theorem threshold_le_iff_cycle_inequalities {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hpos : 0 < FiniteMenuThreshold.threshold c N) :
    FiniteMenuThreshold.threshold c N ≤ lambda ↔
      ∀ a es, Walk N a a es → es ≠ [] →
        walkWeight c es ≤ (es.length : ℝ) * lambda := by
  constructor
  · intro h a es hw _
    have hwalk := walkWeight_le hw (leastPotential_constraints hdom h).2.2
    linarith
  · intro h
    obtain ⟨a, es, hw, hne, hm⟩ := threshold_mem_cycleMeans hpos
    have hlen : 0 < (es.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
    rw [← hm]
    apply (div_le_iff₀ hlen).mpr
    simpa only [mul_comm] using h a es hw hne

/-! ## Actual finite balanced edge flows -/

/-- A unit mass on one directed edge. -/
def edgeMass (e : ℕ × ℕ) (a b : ℕ) : ℝ :=
  if a = e.1 ∧ b = e.2 then 1 else 0

/-- Traversal counts computed from the actual edge list. -/
def edgeCounts (es : List (ℕ × ℕ)) (a b : ℕ) : ℝ :=
  (es.map (fun e => edgeMass e a b)).sum

def normalizedFlow (es : List (ℕ × ℕ)) (a b : ℕ) : ℝ :=
  edgeCounts es a b / (es.length : ℝ)

def flowValue (c : ℕ → ℕ → ℝ) (N : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
    f a b * edgeWeight c (a, b)

/-- A nonnegative unit-mass flow on the actual graph, balanced at each vertex. -/
def BalancedFlow (N : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ a b, 0 ≤ f a b) ∧ (∀ a b, ¬ Edge N a b → f a b = 0) ∧
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), f a b) = 1 ∧
    ∀ a, a ≤ N → (∑ b ∈ Finset.range (N + 1), f a b) =
      ∑ b ∈ Finset.range (N + 1), f b a

@[simp] theorem edgeCounts_nil (a b : ℕ) : edgeCounts [] a b = 0 := by
  simp [edgeCounts]

@[simp] theorem edgeCounts_snoc (es : List (ℕ × ℕ)) (e : ℕ × ℕ) (a b : ℕ) :
    edgeCounts (es ++ [e]) a b = edgeCounts es a b + edgeMass e a b := by
  simp [edgeCounts]

theorem edgeCounts_nonneg (es : List (ℕ × ℕ)) (a b : ℕ) :
    0 ≤ edgeCounts es a b := by
  unfold edgeCounts
  apply List.sum_nonneg
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  unfold edgeMass
  split <;> norm_num

private theorem sum_edgeMass_row {N a b : ℕ} (hb : b ≤ N) (v : ℕ) :
    (∑ j ∈ Finset.range (N + 1), edgeMass (a, b) v j) =
      if v = a then 1 else 0 := by
  by_cases hv : v = a
  · simp [edgeMass, hv, Finset.mem_range.mpr (Nat.lt_succ_of_le hb)]
  · simp [edgeMass, hv]

private theorem sum_edgeMass_col {N a b : ℕ} (ha : a ≤ N) (v : ℕ) :
    (∑ i ∈ Finset.range (N + 1), edgeMass (a, b) i v) =
      if v = b then 1 else 0 := by
  by_cases hv : v = b
  · simp [edgeMass, hv, Finset.mem_range.mpr (Nat.lt_succ_of_le ha)]
  · simp [edgeMass, hv]

private theorem sum_edgeMass {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      edgeMass (a, b) i j) = 1 := by
  simp_rw [sum_edgeMass_row hb]
  simp [Finset.mem_range.mpr (Nat.lt_succ_of_le ha)]

private theorem edgeMass_value (c : ℕ → ℕ → ℝ) {N a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) :
    flowValue c N (edgeMass (a, b)) = edgeWeight c (a, b) := by
  simp [flowValue, edgeMass, ite_and, Finset.mem_range.mpr (Nat.lt_succ_of_le ha),
    Finset.mem_range.mpr (Nat.lt_succ_of_le hb)]

/-- Conservation is proved by telescoping incidence counts along the walk. -/
theorem edgeCounts_divergence {N a b : ℕ} {es : List (ℕ × ℕ)}
    (hw : Walk N a b es) (v : ℕ) :
    (∑ j ∈ Finset.range (N + 1), edgeCounts es v j) -
      (∑ i ∈ Finset.range (N + 1), edgeCounts es i v) =
      (if v = a then 1 else 0) - (if v = b then 1 else 0) := by
  induction hw with
  | nil ha => simp
  | @snoc b d es hw he ih =>
    simp_rw [edgeCounts_snoc, Finset.sum_add_distrib]
    rw [sum_edgeMass_row he.2.1, sum_edgeMass_col he.1]
    linarith

theorem edgeCounts_total {N a b : ℕ} {es : List (ℕ × ℕ)}
    (hw : Walk N a b es) :
    (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      edgeCounts es i j) = (es.length : ℝ) := by
  induction hw with
  | nil ha => simp
  | @snoc b d es hw he ih =>
    simp_rw [edgeCounts_snoc, Finset.sum_add_distrib]
    rw [ih, sum_edgeMass he.1 he.2.1]
    simp

theorem edgeCounts_supported {N a b : ℕ} {es : List (ℕ × ℕ)}
    (hw : Walk N a b es) (i j : ℕ) (hij : ¬ Edge N i j) : edgeCounts es i j = 0 := by
  induction hw with
  | nil ha => simp
  | @snoc b d es hw he ih =>
    rw [edgeCounts_snoc, ih]
    have hne : ¬ (i = b ∧ j = d) := by
      rintro ⟨rfl, rfl⟩
      exact hij he
    simp [edgeMass, hne]

theorem edgeCounts_value {c : ℕ → ℕ → ℝ} {N a b : ℕ} {es : List (ℕ × ℕ)}
    (hw : Walk N a b es) : flowValue c N (edgeCounts es) = walkWeight c es := by
  induction hw with
  | nil ha => simp [flowValue]
  | @snoc b d es hw he ih =>
    simp only [flowValue, edgeCounts_snoc, add_mul, Finset.sum_add_distrib,
      walkWeight_snoc] at *
    rw [ih]
    congr 1
    exact edgeMass_value c he.1 he.2.1

/-- Each actual closed walk yields a feasible normalized balanced flow.
Repeated traversals are counted with their multiplicities. -/
theorem normalizedFlow_balanced {N a : ℕ} {es : List (ℕ × ℕ)}
    (hw : Walk N a a es) (hne : es ≠ []) : BalancedFlow N (normalizedFlow es) := by
  have hlen : 0 < (es.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  refine ⟨fun i j => div_nonneg (edgeCounts_nonneg es i j) hlen.le,
    fun i j hij => ?_, ?_, ?_⟩
  · simp [normalizedFlow, edgeCounts_supported hw i j hij]
  · simp_rw [normalizedFlow, ← Finset.sum_div]
    rw [edgeCounts_total hw, div_self hlen.ne']
  · intro v _
    simp_rw [normalizedFlow, ← Finset.sum_div]
    congr 1
    have h := edgeCounts_divergence hw v
    simp only [sub_self] at h
    linarith

/-- The objective of the constructed flow is its actual edge-list mean. -/
theorem normalizedFlow_value {c : ℕ → ℕ → ℝ} {N a b : ℕ}
    {es : List (ℕ × ℕ)} (hw : Walk N a b es) :
    flowValue c N (normalizedFlow es) = walkMean c es := by
  unfold flowValue normalizedFlow
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  exact congrArg (fun v => v / (es.length : ℝ)) (edgeCounts_value (c := c) hw)

/-- The potential contribution cancels by actual finite flow conservation. -/
theorem flow_potential_sum_eq_zero {N : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : BalancedFlow N f) (p : ℕ → ℝ) :
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      f a b * (p b - p a)) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_mul]
  simp_rw [mul_comm (f a _) (p a)]
  rw [← Finset.mul_sum, mul_comm]
  rw [hf.2.2.2 a (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]

/-- Weak duality for every finite normalized balanced flow, proved by
edgewise multiplication and finite-sum cancellation. -/
theorem flowValue_le {c : ℕ → ℕ → ℝ} {N : ℕ} {lambda : ℝ}
    {p : ℕ → ℝ} {f : ℕ → ℕ → ℝ} (hf : BalancedFlow N f)
    (hp : PotentialConstraints c N lambda p) : flowValue c N f ≤ lambda := by
  have hedge : ∀ a b, f a b * edgeWeight c (a, b) ≤
      f a b * (lambda + (p b - p a)) := by
    intro a b
    by_cases he : Edge N a b
    · apply mul_le_mul_of_nonneg_left _ (hf.1 a b)
      have h := hp.2.2 a b he
      linarith
    · simp [hf.2.1 a b he]
  have hs := Finset.sum_le_sum (s := Finset.range (N + 1)) fun a _ =>
    Finset.sum_le_sum (s := Finset.range (N + 1)) fun b _ => hedge a b
  change flowValue c N f ≤ _ at hs
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  rw [hf.2.2.1, one_mul, flow_potential_sum_eq_zero hf p, add_zero] at hs
  exact hs

def flowValues (c : ℕ → ℕ → ℝ) (N : ℕ) : Set ℝ :=
  {v | ∃ f, BalancedFlow N f ∧ flowValue c N f = v}

/-- The normalized balanced-flow primal attains the exact path threshold.
The proof constructs a cycle flow and a matching potential, rather than
assuming a cycle decomposition or a linear-programming duality theorem. -/
theorem threshold_isGreatest_flowValues {c : ℕ → ℕ → ℝ} {N : ℕ}
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hpos : 0 < FiniteMenuThreshold.threshold c N) :
    IsGreatest (flowValues c N) (FiniteMenuThreshold.threshold c N) := by
  obtain ⟨a, es, hw, hne, hm⟩ := threshold_mem_cycleMeans hpos
  refine ⟨⟨normalizedFlow es, normalizedFlow_balanced hw hne, ?_⟩, ?_⟩
  · exact (normalizedFlow_value hw).trans hm
  · rintro v ⟨f, hf, rfl⟩
    exact flowValue_le hf (leastPotential_constraints hdom le_rfl)


/-! ## Attained primal-dual equality, including the actual Gamma costs -/

/-- The usual graph dual permits arbitrary real potentials; only differences
matter, and no nonnegativity or pre-assumed cycle bound is imposed here. -/
def dualLevels (c : ℕ → ℕ → ℝ) (N : ℕ) : Set ℝ :=
  {lambda | ∃ p : ℕ → ℝ, ∀ a b, Edge N a b →
    edgeWeight c (a, b) - lambda ≤ p b - p a}

theorem threshold_le_of_edge_inequalities {c : ℕ → ℕ → ℝ} {N : ℕ}
    {lambda : ℝ} {p : ℕ → ℝ}
    (hpos : 0 < FiniteMenuThreshold.threshold c N)
    (hp : ∀ a b, Edge N a b → edgeWeight c (a, b) - lambda ≤ p b - p a) :
    FiniteMenuThreshold.threshold c N ≤ lambda := by
  obtain ⟨a, es, hw, hne, hm⟩ := threshold_mem_cycleMeans hpos
  have hlen : 0 < (es.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  have hw' := walkWeight_le hw hp
  rw [← hm]
  apply (div_le_iff₀ hlen).mpr
  linarith

/-- The graph linear-programming dual has a minimum, with no nonnegative
constraint on its optimization variables. The minimum has an explicit
nonnegative, zero-anchored representative supplied by the recurrence. -/
theorem threshold_isLeast_dualLevels {c : ℕ → ℕ → ℝ} {N : ℕ}
    (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hpos : 0 < FiniteMenuThreshold.threshold c N) :
    IsLeast (dualLevels c N) (FiniteMenuThreshold.threshold c N) := by
  refine ⟨⟨leastPotential c _, (leastPotential_constraints hdom le_rfl).2.2⟩, ?_⟩
  rintro lambda ⟨p, hp⟩
  exact threshold_le_of_edge_inequalities hpos hp

theorem threshold_le_iff_dual_feasible {c : ℕ → ℕ → ℝ} {N : ℕ}
    {lambda : ℝ} (hdom : ∀ a b, a < b → b ≤ N → c a b ≤ c 0 b)
    (hpos : 0 < FiniteMenuThreshold.threshold c N) :
    FiniteMenuThreshold.threshold c N ≤ lambda ↔ lambda ∈ dualLevels c N := by
  constructor
  · intro h
    exact ⟨leastPotential c lambda, (leastPotential_constraints hdom h).2.2⟩
  · rintro ⟨p, hp⟩
    exact threshold_le_of_edge_inequalities hpos hp

/-- The strictly positive actual anchor pair cost excludes the zero path.
No positive-threshold hypothesis is left in the Gamma specialization. -/
theorem gammaThreshold_pos {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta) (hN : 1 ≤ N)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) :
    0 < FiniteMenuThreshold.gammaThreshold F eta level N := by
  let c := FiniteMenuThreshold.costs F eta level
  have hc : 0 < c 0 1 := PairCost.cost_pos
    (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF)) hF heta
    (horder 0 1 (by omega) hN) hpremium
  have hp : CostPath c 1 1 (c 0 1) := by
    simpa using CostPath.step (c := c) (by omega : 0 < 1) CostPath.zero
  have hscore := FiniteMenuThreshold.score_le_threshold hN hp
  change 0 < FiniteMenuThreshold.threshold c N
  norm_num only [Nat.cast_one] at hscore
  linarith

/-- Actual integral pair costs discharge anchor dominance and positivity.
The existing manuscript threshold is simultaneously the maximum closed-walk
mean, the attained normalized balanced-flow value, and the minimum of the
unrestricted graph-potential dual. This is a deterministic graph LP result;
it does not identify these abstract graph flows with state occupation measures. -/
theorem gamma_primal_dual {F eta : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta) (hN : 1 ≤ N)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) :
    IsGreatest (cycleMeans (FiniteMenuThreshold.costs F eta level) N)
      (FiniteMenuThreshold.gammaThreshold F eta level N) ∧
    IsGreatest (flowValues (FiniteMenuThreshold.costs F eta level) N)
      (FiniteMenuThreshold.gammaThreshold F eta level N) ∧
    IsLeast (dualLevels (FiniteMenuThreshold.costs F eta level) N)
      (FiniteMenuThreshold.gammaThreshold F eta level N) := by
  have hdom : ∀ a b, a < b → b ≤ N →
      FiniteMenuThreshold.costs F eta level a b ≤ FiniteMenuThreshold.costs F eta level 0 b :=
    fun a b hab hb => AnalyticMenuCertificate.gamma_cost_anchor_dominance
      hF heta horder hpremium hab hb
  have hpos := gammaThreshold_pos hF heta hN horder hpremium
  exact ⟨threshold_isGreatest_cycleMeans hdom hpos,
    threshold_isGreatest_flowValues hdom hpos, threshold_isLeast_dualLevels hdom hpos⟩

/-- At every cost above the actual threshold, the constructed potential is
feasible and componentwise least among all nonnegative feasible potentials. -/
theorem gamma_least_potential {F eta lambda : ℝ} {level : ℕ → ℝ} {N : ℕ}
    (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ lambda) :
    PotentialConstraints (FiniteMenuThreshold.costs F eta level) N lambda
      (leastPotential (FiniteMenuThreshold.costs F eta level) lambda) ∧
    ∀ p, PotentialConstraints (FiniteMenuThreshold.costs F eta level) N lambda p →
      ∀ b, b ≤ N → leastPotential (FiniteMenuThreshold.costs F eta level) lambda b ≤ p b := by
  refine ⟨leastPotential_constraints (fun a b hab hb =>
    AnalyticMenuCertificate.gamma_cost_anchor_dominance hF heta horder hpremium hab hb)
    hcost, ?_⟩
  intro p hp b hb
  exact leastPotential_le_feasible hp hb

end ItoPort.PathCycleMean
