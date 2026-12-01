import ItoPort.PathCycleMean

/-!
# Finite decomposition of balanced pair-graph flows

This module constructs cycles from positive edges of a finite balanced flow,
subtracts a maximal nonnegative multiple of their actual traversal counts,
and decomposes the flow by induction on its finite support. The graph and
normalized cycle flows are those of `PathCycleMean`; no flow-decomposition
or graph-duality conclusion is assumed.
-/

noncomputable section
namespace ItoPort.PathCycleDecomposition

open PathCycleMean

/-- Finite graph circulation without fixing its total mass. -/
structure Circulation (N : ℕ) (f : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ f a b
  supported : ∀ a b, ¬ Edge N a b → f a b = 0
  balance : ∀ a, a ≤ N → (∑ b ∈ Finset.range (N + 1), f a b) =
    ∑ b ∈ Finset.range (N + 1), f b a

theorem BalancedFlow.circulation {N : ℕ} {f : ℕ → ℕ → ℝ} (hf : BalancedFlow N f) :
    Circulation N f := ⟨hf.1, hf.2.1, hf.2.2.2⟩

theorem Circulation.edge_of_pos {N : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : Circulation N f) {a b : ℕ} (hab : 0 < f a b) : Edge N a b := by
  by_contra he
  rw [hf.supported a b he] at hab
  exact lt_irrefl _ hab

theorem Circulation.outgoing_of_incoming {N : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : Circulation N f) {a b : ℕ} (hab : 0 < f a b) : ∃ d, 0 < f b d := by
  have he := hf.edge_of_pos hab
  have hs : 0 < ∑ i ∈ Finset.range (N + 1), f i b :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => hf.nonneg i b)).mpr
      ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le he.1), hab⟩
  rw [← hf.balance b he.2.1] at hs
  obtain ⟨d, _, hd⟩ := (Finset.sum_pos_iff_of_nonneg (fun d _ => hf.nonneg b d)).mp hs
  exact ⟨d, hd⟩

theorem Circulation.incoming_of_outgoing {N : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : Circulation N f) {a b : ℕ} (hab : 0 < f a b) : ∃ d, 0 < f d a := by
  have he := hf.edge_of_pos hab
  have hs : 0 < ∑ i ∈ Finset.range (N + 1), f a i :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => hf.nonneg a i)).mpr
      ⟨b, Finset.mem_range.mpr (Nat.lt_succ_of_le he.2.1), hab⟩
  rw [hf.balance a he.1] at hs
  obtain ⟨d, _, hd⟩ := (Finset.sum_pos_iff_of_nonneg (fun d _ => hf.nonneg d a)).mp hs
  exact ⟨d, hd⟩

/-- Backtracking incoming positive edges strictly decreases the vertex index
until zero. Thus this is an actual path, not a reachability assumption. -/
theorem Circulation.positive_increasing_path {N : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : Circulation N f) {b d : ℕ} (hbd : 0 < f b d) :
    ∃ es, Walk N 0 b es ∧ IncreasingEdges es ∧
      ∀ i j, (i, j) ∈ es → 0 < f i j := by
  induction b using Nat.strong_induction_on generalizing d with
  | h b ih =>
    by_cases hb : b = 0
    · subst b
      exact ⟨[], Walk.nil (Nat.zero_le N), by simp [IncreasingEdges], by simp⟩
    obtain ⟨a, ha⟩ := hf.incoming_of_outgoing hbd
    have he := hf.edge_of_pos ha
    have hab : a < b := he.2.2.resolve_right (by simp [hb])
    obtain ⟨es, hw, hi, hp⟩ := ih a hab ha
    refine ⟨es ++ [(a, b)], Walk.snoc hw he, ?_, ?_⟩
    · intro i j hij
      rcases List.mem_append.mp hij with hij | hij
      · exact hi i j hij
      · have h : (i, j) = (a, b) := by simpa using hij
        cases h
        exact hab
    · intro i j hij
      rcases List.mem_append.mp hij with hij | hij
      · exact hp i j hij
      · have h : (i, j) = (a, b) := by simpa using hij
        cases h
        exact ha

/-- The largest vertex carrying an outgoing positive edge must return to zero. -/
theorem Circulation.positive_return {N : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : Circulation N f) (hpos : ∃ a b, 0 < f a b) : ∃ b, 0 < b ∧ 0 < f b 0 := by
  classical
  let active := (Finset.range (N + 1)).filter (fun a => ∃ b, 0 < f a b)
  have hne : active.Nonempty := by
    obtain ⟨a, b, hab⟩ := hpos
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hf.edge_of_pos hab).1), b, hab⟩⟩
  let a := active.max' hne
  have ha := Finset.max'_mem active hne
  obtain ⟨b, hab⟩ := (Finset.mem_filter.mp ha).2
  have he := hf.edge_of_pos hab
  rcases he.2.2 with hab' | ⟨rfl, ha0⟩
  · obtain ⟨d, hd⟩ := hf.outgoing_of_incoming hab
    have hb : b ∈ active := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he.2.1), d, hd⟩
    have hba : b ≤ a := Finset.le_max' active b hb
    omega
  · exact ⟨a, ha0, hab⟩

/-- The cycle has an increasing path from zero and exactly one return edge. -/
def Cycle (N : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∃ b path, 0 < b ∧ Walk N 0 b path ∧ IncreasingEdges path ∧
    es = path ++ [(b, 0)]

theorem Cycle.walk {N : ℕ} {es : List (ℕ × ℕ)} (hc : Cycle N es) : Walk N 0 0 es := by
  obtain ⟨b, path, hb, hw, _, rfl⟩ := hc
  exact Walk.snoc hw ⟨hw.end_le, Nat.zero_le N, Or.inr ⟨rfl, hb⟩⟩

theorem Cycle.nonempty {N : ℕ} {es : List (ℕ × ℕ)} (hc : Cycle N es) : es ≠ [] := by
  obtain ⟨b, path, _, _, _, rfl⟩ := hc
  simp

/-- Every departure vertex of an increasing walk lies below its endpoint. -/
theorem increasing_sources_lt_end {N a b : ℕ} {es : List (ℕ × ℕ)}
    (hw : Walk N a b es) (hi : IncreasingEdges es) :
    ∀ v ∈ es.map Prod.fst, v < b := by
  induction hw with
  | nil ha => simp
  | @snoc b d es hw he ih =>
    have hpath : IncreasingEdges es := fun i j hij => hi i j (List.mem_append_left _ hij)
    have hbd : b < d := hi b d (by simp)
    intro v hv
    simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact (ih hpath v hv).trans hbd
    · exact hbd

theorem increasing_sources_pairwise {N a b : ℕ} {es : List (ℕ × ℕ)}
    (hw : Walk N a b es) (hi : IncreasingEdges es) :
    (es.map Prod.fst).Pairwise (· < ·) := by
  induction hw with
  | nil ha => simp
  | @snoc b d es hw he ih =>
    have hpath : IncreasingEdges es := fun i j hij => hi i j (List.mem_append_left _ hij)
    simp only [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨ih hpath, by simp, ?_⟩
    intro v hv z hz
    have hz' : z = b := by simpa using hz
    subst z
    exact increasing_sources_lt_end hw hpath v hv

/-- The constructed cycles are simple: before the final return to zero,
their departure vertices are strictly increasing and hence never repeated. -/
theorem Cycle.sources_pairwise {N : ℕ} {es : List (ℕ × ℕ)} (hc : Cycle N es) :
    (es.map Prod.fst).Pairwise (· < ·) := by
  obtain ⟨b, path, hb, hw, hi, rfl⟩ := hc
  simp only [List.map_append, List.map_singleton, List.pairwise_append]
  refine ⟨increasing_sources_pairwise hw hi, by simp, ?_⟩
  intro v hv z hz
  have hz' : z = b := by simpa using hz
  subst z
  exact increasing_sources_lt_end hw hi v hv

theorem Cycle.sources_nodup {N : ℕ} {es : List (ℕ × ℕ)} (hc : Cycle N es) :
    (es.map Prod.fst).Nodup := hc.sources_pairwise.nodup

/-- Every nonzero circulation contains an explicitly constructed positive cycle. -/
theorem Circulation.positive_cycle {N : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : Circulation N f) (hpos : ∃ a b, 0 < f a b) :
    ∃ es, Cycle N es ∧ ∀ i j, (i, j) ∈ es → 0 < f i j := by
  obtain ⟨b, hb, hb0⟩ := hf.positive_return hpos
  obtain ⟨path, hw, hi, hp⟩ := hf.positive_increasing_path hb0
  refine ⟨path ++ [(b, 0)], ⟨b, path, hb, hw, hi, rfl⟩, ?_⟩
  intro i j hij
  rcases List.mem_append.mp hij with hij | hij
  · exact hp i j hij
  · have h : (i, j) = (b, 0) := by simpa using hij
    cases h
    exact hb0


@[simp] theorem edgeCounts_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) :
    edgeCounts (e :: es) a b = edgeMass e a b + edgeCounts es a b := by
  simp [edgeCounts]

theorem edgeCounts_pos_iff (es : List (ℕ × ℕ)) (a b : ℕ) :
    0 < edgeCounts es a b ↔ (a, b) ∈ es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    by_cases he : e = (a, b)
    · subst e
      rw [edgeCounts_cons]
      have hn := edgeCounts_nonneg es a b
      simp only [edgeMass, and_self, ite_true]
      constructor
      · intro _; simp
      · intro _; linarith
    · have he' : ¬ (a = e.1 ∧ b = e.2) := by
        rintro ⟨ha, hb⟩
        exact he (Prod.ext ha.symm hb.symm)
      simpa [edgeCounts_cons, edgeMass, he', Ne.symm he] using ih

def support (N : ℕ) (f : ℕ → ℕ → ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)).product (Finset.range (N + 1))).filter
    (fun e => 0 < f e.1 e.2)

@[simp] theorem mem_support {N a b : ℕ} {f : ℕ → ℕ → ℝ} :
    (a, b) ∈ support N f ↔ a ≤ N ∧ b ≤ N ∧ 0 < f a b := by
  simp [support, and_assoc]

def residual (f : ℕ → ℕ → ℝ) (es : List (ℕ × ℕ)) (alpha : ℝ) (a b : ℕ) : ℝ :=
  f a b - alpha * edgeCounts es a b

theorem residual_circulation {N : ℕ} {f : ℕ → ℕ → ℝ}
    {es : List (ℕ × ℕ)} {alpha : ℝ} (hf : Circulation N f) (hc : Cycle N es)
    (hbound : ∀ a b, alpha * edgeCounts es a b ≤ f a b) :
    Circulation N (residual f es alpha) := by
  refine ⟨fun a b => sub_nonneg.mpr (hbound a b), ?_, ?_⟩
  · intro a b he
    simp [residual, hf.supported a b he, edgeCounts_supported hc.walk a b he]
  · intro a ha
    have hbal := edgeCounts_divergence hc.walk a
    have heq : (∑ b ∈ Finset.range (N + 1), edgeCounts es a b) =
        ∑ b ∈ Finset.range (N + 1), edgeCounts es b a := by linarith
    simp_rw [residual, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hf.balance a ha, heq]

/-- A concrete positive multiple of the extracted cycle can be subtracted;
at least one positive edge disappears and no new positive edge appears. -/
theorem exists_cycle_subtraction {N : ℕ} {f : ℕ → ℕ → ℝ}
    {es : List (ℕ × ℕ)} (hf : Circulation N f) (hc : Cycle N es)
    (hpositive : ∀ i j, (i, j) ∈ es → 0 < f i j) :
    ∃ alpha, 0 < alpha ∧ Circulation N (residual f es alpha) ∧
      support N (residual f es alpha) ⊂ support N f := by
  classical
  let s := support N (edgeCounts es)
  have hs : s.Nonempty := by
    obtain ⟨b, path, hb, hw, hi, rfl⟩ := hc
    refine ⟨(b, 0), mem_support.mpr ⟨hw.end_le, Nat.zero_le N, ?_⟩⟩
    exact (edgeCounts_pos_iff _ b 0).mpr (by simp)
  let ratio : ℕ × ℕ → ℝ := fun e => f e.1 e.2 / edgeCounts es e.1 e.2
  let alpha := s.inf' hs ratio
  obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_inf' hs ratio
  have hec : 0 < edgeCounts es e.1 e.2 := (mem_support.mp he).2.2
  have hef : 0 < f e.1 e.2 := hpositive _ _ ((edgeCounts_pos_iff _ _ _).mp hec)
  have ha : 0 < alpha := by
    change 0 < s.inf' hs ratio
    rw [heq]
    exact div_pos hef hec
  have hbound : ∀ a b, alpha * edgeCounts es a b ≤ f a b := by
    intro a b
    by_cases hpos : 0 < edgeCounts es a b
    · have hedge : Edge N a b := by
        by_contra hne
        rw [edgeCounts_supported hc.walk a b hne] at hpos
        exact lt_irrefl _ hpos
      have hm : (a, b) ∈ s := mem_support.mpr ⟨hedge.1, hedge.2.1, hpos⟩
      exact (le_div_iff₀ hpos).mp (Finset.inf'_le ratio hm)
    · have hz : edgeCounts es a b = 0 := le_antisymm (le_of_not_gt hpos)
        (edgeCounts_nonneg es a b)
      simpa [hz] using hf.nonneg a b
  refine ⟨alpha, ha, residual_circulation hf hc hbound, ?_⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨haN, hbN, hpos⟩ := mem_support.mp hab
    refine mem_support.mpr ⟨haN, hbN, ?_⟩
    have hn := mul_nonneg ha.le (edgeCounts_nonneg es a b)
    change 0 < f a b - alpha * edgeCounts es a b at hpos
    linarith
  · intro hsame
    have hem : e ∈ support N f := mem_support.mpr
      ⟨(mem_support.mp he).1, (mem_support.mp he).2.1, hef⟩
    rw [← hsame] at hem
    have hrespos := (mem_support.mp hem).2.2
    have hz : residual f es alpha e.1 e.2 = 0 := by
      change f e.1 e.2 - (s.inf' hs ratio) * edgeCounts es e.1 e.2 = 0
      rw [heq]
      change f e.1 e.2 - (f e.1 e.2 / edgeCounts es e.1 e.2) * edgeCounts es e.1 e.2 = 0
      rw [div_mul_cancel₀ _ hec.ne', sub_self]
    rw [hz] at hrespos
    exact lt_irrefl _ hrespos


/-- A finite linear combination of the previously constructed normalized
cycle flows. Coefficients and cycle lists are explicit data. -/
def combination : List (ℝ × List (ℕ × ℕ)) → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | (beta, es) :: rest, a, b => beta * normalizedFlow es a b + combination rest a b

/-- The support-cardinality induction constructs a finite positive combination
for every circulation, including the zero circulation (the empty sum). -/
theorem Circulation.exists_cycle_combination {N : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : Circulation N f) :
    ∃ terms : List (ℝ × List (ℕ × ℕ)),
      (∀ term ∈ terms, 0 < term.1 ∧ Cycle N term.2) ∧
      ∀ a b, f a b = combination terms a b := by
  classical
  have aux : ∀ n : ℕ, ∀ f : ℕ → ℕ → ℝ, Circulation N f →
      (support N f).card = n →
      ∃ terms : List (ℝ × List (ℕ × ℕ)),
        (∀ term ∈ terms, 0 < term.1 ∧ Cycle N term.2) ∧
        ∀ a b, f a b = combination terms a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hf hn
      by_cases hz : ∀ a b, f a b = 0
      · exact ⟨[], by simp, fun a b => by simpa [combination] using hz a b⟩
      have hpos : ∃ a b, 0 < f a b := by
        push Not at hz
        obtain ⟨a, b, hab⟩ := hz
        exact ⟨a, b, lt_of_le_of_ne (hf.nonneg a b) (Ne.symm hab)⟩
      obtain ⟨es, hc, hp⟩ := hf.positive_cycle hpos
      obtain ⟨alpha, ha, hres, hshrink⟩ := exists_cycle_subtraction hf hc hp
      have hlt : (support N (residual f es alpha)).card < n := by
        rw [← hn]
        exact Finset.card_lt_card hshrink
      obtain ⟨rest, hrest, heq⟩ := ih _ hlt (residual f es alpha) hres rfl
      have hlen : 0 < (es.length : ℝ) := by
        exact_mod_cast List.length_pos_iff.mpr hc.nonempty
      let beta := alpha * (es.length : ℝ)
      refine ⟨(beta, es) :: rest, ?_, ?_⟩
      · intro term ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨mul_pos ha hlen, hc⟩
        · exact hrest term ht
      · intro a b
        change f a b = beta * normalizedFlow es a b + combination rest a b
        have hscale : beta * normalizedFlow es a b = alpha * edgeCounts es a b := by
          dsimp [beta, normalizedFlow]
          field_simp
        rw [hscale, ← heq a b]
        simp [residual]
  exact aux _ f hf rfl

def totalMass (N : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), f a b

/-- Each normalized cycle has mass one, so the total mass of the actual
combination is exactly the sum of its coefficients. -/
theorem totalMass_combination {N : ℕ} {terms : List (ℝ × List (ℕ × ℕ))}
    (hc : ∀ term ∈ terms, Cycle N term.2) :
    totalMass N (combination terms) = (terms.map Prod.fst).sum := by
  induction terms with
  | nil => simp [totalMass, combination]
  | cons term rest ih =>
    obtain ⟨beta, es⟩ := term
    have hcycle := hc (beta, es) (by simp)
    have hbal := normalizedFlow_balanced hcycle.walk hcycle.nonempty
    have hrest : ∀ term ∈ rest, Cycle N term.2 := fun term ht => hc term (by simp [ht])
    have hi := ih hrest
    change (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (beta * normalizedFlow es a b + combination rest a b)) = beta + (rest.map Prod.fst).sum
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hbal.2.2.1, mul_one]
    exact congrArg (fun v => beta + v) hi

/-- Every normalized balanced flow on the pair-cost graph is an explicit
finite convex combination of normalized increasing-path-and-return cycles.
The coefficients are strictly positive; zero coefficients are simply omitted. -/
theorem BalancedFlow.exists_convex_cycle_decomposition {N : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : BalancedFlow N f) :
    ∃ terms : List (ℝ × List (ℕ × ℕ)),
      (∀ term ∈ terms, 0 < term.1 ∧ Cycle N term.2) ∧
      (terms.map Prod.fst).sum = 1 ∧
      ∀ a b, f a b = combination terms a b := by
  obtain ⟨terms, ht, heq⟩ := (BalancedFlow.circulation hf).exists_cycle_combination
  refine ⟨terms, ht, ?_, heq⟩
  have hmass := totalMass_combination (fun term hterm => (ht term hterm).2)
  have hfun : f = combination terms := funext fun a => funext (heq a)
  have htotal : totalMass N f = 1 := hf.2.2.1
  rw [hfun, hmass] at htotal
  exact htotal

end ItoPort.PathCycleDecomposition
