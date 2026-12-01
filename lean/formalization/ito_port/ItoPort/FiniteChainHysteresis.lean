import ItoPort.HysteresisPolicy

/-!
# State-dependent exits for a finite chain of adjacent hysteresis bands

Labels are `Fin (N+1)` and adjacent bands are indexed by `Fin N`. In label
`r.castSucc`, crossing the lower root `u r` leads to `r.succ`; in label
`r.succ`, crossing the upper root `w r` leads to `r.castSucc`.
The endpoint labels have only their available one-sided exit.

The next time is the actual first hit of the closed exit set after the supplied
stopping time. Its target depends on the current stopping-time-measurable label.
This dependence is proved measurable, rather than encoded as an assumed
stopping-time field. The next label is a measurable function of the actual
stopped state, and the recursive times and indexed labels are constructed.

The finite-time boundary statements explicitly require the starting state to
be in its closed continuation region. No finite hitting, expected-count,
recurrence, initial alignment cost, or policy gain is asserted.
-/

noncomputable section

namespace ItoPort.FiniteChainHysteresis

open MeasureTheory Set Filter
open scoped NNReal Topology

variable {Ω : Type*} {N : ℕ} {X : ℝ≥0 → Ω → ℝ}

/-- Closed continuation inequalities, including the one-sided endpoint labels. -/
def ContinuationClosed (u w : Fin N → ℝ) (k : Fin (N + 1)) (x : ℝ) : Prop :=
  (∀ r, k = r.castSucc → u r ≤ x) ∧ (∀ r, k = r.succ → x ≤ w r)

/-- Strict continuation inequalities; both endpoint conventions are retained. -/
def ContinuationOpen (u w : Fin N → ℝ) (k : Fin (N + 1)) (x : ℝ) : Prop :=
  (∀ r, k = r.castSucc → u r < x) ∧ (∀ r, k = r.succ → x < w r)

theorem ContinuationOpen.closed {u w : Fin N → ℝ} {k : Fin (N + 1)} {x : ℝ}
    (h : ContinuationOpen u w k x) : ContinuationClosed u w k x :=
  ⟨fun r hr => (h.1 r hr).le, fun r hr => (h.2 r hr).le⟩

/-- The genuine two-sided closed exit target, with missing endpoint exits omitted. -/
def exitSet (u w : Fin N → ℝ) (k : Fin (N + 1)) : Set ℝ :=
  (⋃ r : Fin N, {x | k = r.castSucc ∧ x ≤ u r}) ∪
    ⋃ r : Fin N, {x | k = r.succ ∧ w r ≤ x}

theorem mem_exitSet (u w : Fin N → ℝ) (k : Fin (N + 1)) (x : ℝ) :
    x ∈ exitSet u w k ↔
      (∃ r, k = r.castSucc ∧ x ≤ u r) ∨ (∃ r, k = r.succ ∧ w r ≤ x) := by
  simp [exitSet]

theorem ContinuationOpen.not_mem_exitSet {u w : Fin N → ℝ}
    {k : Fin (N + 1)} {x : ℝ} (h : ContinuationOpen u w k x) :
    x ∉ exitSet u w k := by
  rw [mem_exitSet]
  rintro (⟨r, hk, hx⟩ | ⟨r, hk, hx⟩)
  · exact (not_lt_of_ge hx) (h.1 r hk)
  · exact (not_lt_of_ge hx) (h.2 r hk)

theorem isClosed_exitSet (u w : Fin N → ℝ) (k : Fin (N + 1)) :
    IsClosed (exitSet u w k) := by
  apply IsClosed.union
  · apply isClosed_iUnion_of_finite
    intro r
    by_cases h : k = r.castSucc
    · simp only [h, true_and]
      exact isClosed_le continuous_id continuous_const
    · simp [h]
  · apply isClosed_iUnion_of_finite
    intro r
    by_cases h : k = r.succ
    · simp only [h, true_and]
      exact isClosed_le continuous_const continuous_id
    · simp [h]

/-- A random current label chooses its actual closed exit set. -/
def nextTime (X : ℝ≥0 → Ω → ℝ) (u w : Fin N → ℝ)
    (L : Ω → Fin (N + 1)) (S : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X (exitSet u w (L ω)) S ω

theorem start_le_nextTime (u w : Fin N → ℝ) (L : Ω → Fin (N + 1))
    (S : Ω → WithTop ℝ≥0) (ω : Ω) : S ω ≤ nextTime X u w L S ω :=
  ThresholdHittingPolicy.start_le_hitAfterStopping _ S ω

theorem nextTime_of_top (u w : Fin N → ℝ) (L : Ω → Fin (N + 1))
    {S : Ω → WithTop ℝ≥0} {ω : Ω} (hS : S ω = ⊤) :
    nextTime X u w L S ω = ⊤ :=
  ThresholdHittingPolicy.hitAfterStopping_of_top _ hS

theorem finite_nextTime_mem (u w : Fin N → ℝ) (L : Ω → Fin (N + 1))
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (ht : nextTime X u w L S ω = (t : WithTop ℝ≥0)) :
    X t ω ∈ exitSet u w (L ω) :=
  ThresholdHittingPolicy.finite_hitAfterStopping_mem (isClosed_exitSet _ _ _) hcont ht

/-- Before the first exit, the actual state satisfies strict continuation
inequalities. This conclusion itself does not assume initial alignment. -/
theorem continuation_before_nextTime (u w : Fin N → ℝ) (L : Ω → Fin (N + 1))
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (hstart : S ω ≤ (t : WithTop ℝ≥0))
    (hnext : (t : WithTop ℝ≥0) < nextTime X u w L S ω) :
    (∀ r, L ω = r.castSucc → u r < X t ω) ∧
      (∀ r, L ω = r.succ → X t ω < w r) := by
  have hnot : X t ω ∉ exitSet u w (L ω) := by
    intro hm
    have hh := (ThresholdHittingPolicy.hitAfterStopping_le_iff
      (isClosed_exitSet u w (L ω)) hcont S t ω).mpr ⟨t, hstart, le_rfl, hm⟩
    exact (not_lt_of_ge hh) hnext
  rw [mem_exitSet] at hnot
  constructor
  · intro r hk
    exact lt_of_not_ge (fun h => hnot (Or.inl ⟨r, hk, h⟩))
  · intro r hk
    exact lt_of_not_ge (fun h => hnot (Or.inr ⟨r, hk, h⟩))

/-- A finite aligned first exit reaches an exact lower or upper root, rather
than merely a point in the exterior closed target. -/
theorem nextTime_boundary (u w : Fin N → ℝ) (L : Ω → Fin (N + 1))
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} {a t : ℝ≥0} {ω : Ω}
    (hS : S ω = (a : WithTop ℝ≥0))
    (hinit : ContinuationClosed u w (L ω) (X a ω))
    (ht : nextTime X u w L S ω = (t : WithTop ℝ≥0)) :
    (∃ r, L ω = r.castSucc ∧ X t ω = u r) ∨
      (∃ r, L ω = r.succ ∧ X t ω = w r) := by
  have hat : a ≤ t := WithTop.coe_le_coe.mp
    (hS.symm ▸ (start_le_nextTime u w L S ω).trans ht.le)
  have hhit : hittingAfter X (exitSet u w (L ω)) a ω = (t : WithTop ℝ≥0) := by
    rw [← ht]
    exact (ThresholdHittingPolicy.hitAfterStopping_of_coe _ hS).symm
  have hm := (mem_exitSet u w (L ω) (X t ω)).mp (finite_nextTime_mem u w L hcont ht)
  rcases hm with ⟨r, hk, hx⟩ | ⟨r, hk, hx⟩
  · obtain ⟨s, hs, heq⟩ := intermediate_value_Icc' hat (hcont ω).continuousOn
      ⟨hx, hinit.1 r hk⟩
    have hmem : X s ω ∈ exitSet u w (L ω) :=
      (mem_exitSet _ _ _ _).mpr (Or.inl ⟨r, hk, heq.le⟩)
    have hts : t ≤ s := WithTop.coe_le_coe.mp
      (hhit ▸ hittingAfter_le_of_mem hs.1 hmem)
    have hst := le_antisymm hs.2 hts
    exact Or.inl ⟨r, hk, hst ▸ heq⟩
  · obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hat (hcont ω).continuousOn
      ⟨hinit.2 r hk, hx⟩
    have hmem : X s ω ∈ exitSet u w (L ω) :=
      (mem_exitSet _ _ _ _).mpr (Or.inr ⟨r, hk, heq.ge⟩)
    have hts : t ≤ s := WithTop.coe_le_coe.mp
      (hhit ▸ hittingAfter_le_of_mem hs.1 hmem)
    have hst := le_antisymm hs.2 hts
    exact Or.inr ⟨r, hk, hst ▸ heq⟩

/-- A total adjacent transition rule; values outside a genuine finite exit
are merely the total representative used in the recursion. -/
def nextMode (u : Fin N → ℝ) (k : Fin (N + 1)) (x : ℝ) : Fin (N + 1) :=
  if hk : k.val < N then
    if x ≤ u ⟨k.val, hk⟩ then ⟨k.val + 1, Nat.succ_lt_succ hk⟩
      else ⟨k.val - 1, (Nat.sub_le _ _).trans_lt k.isLt⟩
  else ⟨k.val - 1, (Nat.sub_le _ _).trans_lt k.isLt⟩

theorem nextMode_up (u : Fin N → ℝ) (r : Fin N) {x : ℝ} (hx : x ≤ u r) :
    nextMode u r.castSucc x = r.succ := by
  apply Fin.ext
  simp [nextMode, r.isLt, hx]

theorem nextMode_down (u : Fin N → ℝ) (r : Fin N) {x : ℝ}
    (hno : ∀ s, r.succ = s.castSucc → u s < x) :
    nextMode u r.succ x = r.castSucc := by
  apply Fin.ext
  by_cases hk : r.val + 1 < N
  · have hx : ¬ x ≤ u ⟨r.val + 1, hk⟩ :=
      not_le_of_gt (hno ⟨r.val + 1, hk⟩ (Fin.ext rfl))
    simp [nextMode, hk, hx]
  · simp [nextMode, hk]

/-- Lower and upper thresholds of the same continuation interval are ordered
by the manuscript's reverse ordering of adjacent pair bands. -/
theorem lower_lt_upper (u w : Fin N → ℝ)
    (hsep : ∀ r s, r < s → w s < u r)
    (hband : ∀ r, u r < w r) {r s : Fin N} (hk : r.succ = s.castSucc) :
    u s < w r := by
  have hrs : r < s := by
    have hv := congrArg Fin.val hk
    change r.val + 1 = s.val at hv
    change r.val < s.val
    omega
  exact (hband s).trans ((hsep r s hrs).trans (hband r))

/-- At each aligned finite exit, the total transition rule really jumps to
the adjacent label specified by the exact boundary reached. -/
theorem nextMode_at_boundary (u w : Fin N → ℝ)
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    {k : Fin (N + 1)} {x : ℝ}
    (hb : (∃ r, k = r.castSucc ∧ x = u r) ∨ (∃ r, k = r.succ ∧ x = w r)) :
    (∃ r, k = r.castSucc ∧ x = u r ∧ nextMode u k x = r.succ) ∨
      (∃ r, k = r.succ ∧ x = w r ∧ nextMode u k x = r.castSucc) := by
  rcases hb with ⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩
  · exact Or.inl ⟨r, rfl, rfl, nextMode_up u r le_rfl⟩
  · exact Or.inr ⟨r, rfl, rfl, nextMode_down u r
      (fun s hs => lower_lt_upper u w hsep hband hs)⟩

/-- An actual boundary jump lands strictly inside the new label's continuation
region. Thus repeated immediate jumps cannot occur after an aligned exit. -/
theorem nextMode_continuationOpen (u w : Fin N → ℝ)
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    {k : Fin (N + 1)} {x : ℝ}
    (hb : (∃ r, k = r.castSucc ∧ x = u r) ∨ (∃ r, k = r.succ ∧ x = w r)) :
    ContinuationOpen u w (nextMode u k x) x := by
  rcases nextMode_at_boundary u w hsep hband hb with
    ⟨r, _, rfl, he⟩ | ⟨r, _, rfl, he⟩
  · rw [he]
    constructor
    · intro s hs
      have hrs : r < s := by
        have hv := congrArg Fin.val hs
        change r.val + 1 = s.val at hv
        change r.val < s.val
        omega
      exact (hband s).trans (hsep r s hrs)
    · intro s hs
      have hrs : r = s := Fin.ext (by
        have hv := congrArg Fin.val hs
        change r.val + 1 = s.val + 1 at hv
        omega)
      simpa only [← hrs] using hband r
  · rw [he]
    constructor
    · intro s hs
      have hrs : r = s := Fin.ext (congrArg (fun q : Fin (N + 1) => q.val) hs)
      simpa only [← hrs] using hband r
    · intro s hs
      have hsr : s < r := by
        have hv := congrArg Fin.val hs
        change r.val = s.val + 1 at hv
        change s.val < r.val
        omega
      exact (hsep s r hsr).trans (hband s)

/-- The next indexed label uses the actual stopped state. -/
def nextLabel (X : ℝ≥0 → Ω → ℝ) (u w : Fin N → ℝ)
    (L : Ω → Fin (N + 1)) (S : Ω → WithTop ℝ≥0) (ω : Ω) : Fin (N + 1) :=
  nextMode u (L ω) (stoppedValue X (nextTime X u w L S) ω)

theorem nextLabel_of_finite (u w : Fin N → ℝ) (L : Ω → Fin (N + 1))
    {S : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (ht : nextTime X u w L S ω = (t : WithTop ℝ≥0)) :
    nextLabel X u w L S ω = nextMode u (L ω) (X t ω) := by
  simp only [nextLabel, stoppedValue, ht]
  rfl

section Stopping

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Actual random-label closed-target selection preserves the stopping-time
property because the selected label is measurable at the starting time. -/
theorem nextTime_isStoppingTime (u w : Fin N → ℝ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime 𝓕 S)
    {L : Ω → Fin (N + 1)} (hL : Measurable[hS.measurableSpace] L) :
    IsStoppingTime 𝓕 (nextTime X u w L S) := by
  intro T
  have hf (k : Fin (N + 1)) := ThresholdHittingPolicy.hitAfterStopping_isStoppingTime
    (isClosed_exitSet u w k) hX hcont hS
  have heq : {ω | nextTime X u w L S ω ≤ (T : WithTop ℝ≥0)} =
      ⋃ k : Fin (N + 1), ({ω | L ω = k} ∩ {ω | S ω ≤ (T : WithTop ℝ≥0)}) ∩
        {ω | ThresholdHittingPolicy.hitAfterStopping X (exitSet u w k) S ω ≤
          (T : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨L ω, ⟨rfl, (start_le_nextTime u w L S ω).trans h⟩, h⟩
    · rintro ⟨k, ⟨hk, _⟩, hh⟩
      simpa only [nextTime, hk] using hh
  rw [heq]
  apply MeasurableSet.iUnion
  intro k
  exact ((hL (measurableSet_singleton k)).2 T).inter ((hf k).measurableSet_le T)

theorem measurable_nextMode (u : Fin N → ℝ) :
    Measurable (fun p : Fin (N + 1) × ℝ => nextMode u p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro k
  by_cases hk : k.val < N
  · simp only [nextMode, dite_eq_left hk]
    exact Measurable.ite (measurableSet_le measurable_id (measurable_const' (fun _ _ => rfl)))
      (measurable_const' (fun _ _ => Fin.ext rfl))
      (measurable_const' (fun _ _ => Fin.ext rfl))
  · simp only [nextMode, dite_eq_right hk]
    exact measurable_const' (fun _ _ => Fin.ext rfl)

/-- The new label is measurable at the actual next exit, including on paths
where that exit is infinite. -/
theorem nextLabel_measurable_at (u w : Fin N → ℝ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime 𝓕 S)
    {L : Ω → Fin (N + 1)} (hL : Measurable[hS.measurableSpace] L) :
    Measurable[(nextTime_isStoppingTime u w hX hcont hS hL).measurableSpace]
      (nextLabel X u w L S) := by
  have hnext := nextTime_isStoppingTime u w hX hcont hS hL
  have hLnext : Measurable[hnext.measurableSpace] L :=
    hL.mono (hS.measurableSpace_mono hnext (start_le_nextTime u w L S)) le_rfl
  have hstate := measurable_stoppedValue (hX.isStronglyProgressive_of_continuous hcont) hnext
  exact (measurable_nextMode u).comp (hLnext.prodMk hstate)

end Stopping

/-- Actual time/label recursion. Its mathematical conclusions are not fields
of the construction. Index zero is the pre-intervention initial label. -/
def history (X : ℝ≥0 → Ω → ℝ) (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1)) :
    ℕ → (Ω → WithTop ℝ≥0) × (Ω → Fin (N + 1))
  | 0 => (fun _ => (0 : ℝ≥0), L₀)
  | n + 1 =>
      (nextTime X u w (history X u w L₀ n).2 (history X u w L₀ n).1,
       nextLabel X u w (history X u w L₀ n).2 (history X u w L₀ n).1)

def times (X : ℝ≥0 → Ω → ℝ) (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (n : ℕ) : Ω → WithTop ℝ≥0 :=
  (history X u w L₀ n).1

def labels (X : ℝ≥0 → Ω → ℝ) (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (n : ℕ) : Ω → Fin (N + 1) :=
  (history X u w L₀ n).2

@[simp] theorem times_zero (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1)) (ω : Ω) :
    times X u w L₀ 0 ω = (0 : ℝ≥0) := rfl

@[simp] theorem labels_zero (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1)) :
    labels X u w L₀ 0 = L₀ := rfl

theorem times_succ (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1)) (n : ℕ) :
    times X u w L₀ (n + 1) =
      nextTime X u w (labels X u w L₀ n) (times X u w L₀ n) := rfl

theorem labels_succ (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1)) (n : ℕ) :
    labels X u w L₀ (n + 1) =
      nextLabel X u w (labels X u w L₀ n) (times X u w L₀ n) := rfl

theorem times_mono (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1)) (ω : Ω) :
    Monotone (fun n => times X u w L₀ n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  exact start_le_nextTime u w _ _ ω

theorem finite_predecessor (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X u w L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    ∃ a : ℝ≥0, times X u w L₀ n ω = (a : WithTop ℝ≥0) ∧ a ≤ t := by
  have hle := (times_mono u w L₀ ω (Nat.le_succ n)).trans ht.le
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  exact ⟨a, ha.symm, WithTop.coe_le_coe.mp (ha.le.trans hle)⟩

/-- Closed alignment is preserved at every actual finite recursive time. -/
theorem aligned_at_finite (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    (n : ℕ) {t : ℝ≥0} (ht : times X u w L₀ n ω = (t : WithTop ℝ≥0)) :
    ContinuationClosed u w (labels X u w L₀ n ω) (X t ω) := by
  induction n generalizing t with
  | zero =>
    have ht0 : t = 0 := WithTop.coe_injective ht.symm
    simpa only [ht0, labels_zero] using hinit
  | succ n ih =>
    obtain ⟨a, ha, _⟩ := finite_predecessor u w L₀ ht
    have hb := nextTime_boundary u w (labels X u w L₀ n) hcont ha (ih ha) ht
    have ho := (nextMode_continuationOpen u w hsep hband hb).closed
    rw [labels_succ, nextLabel_of_finite u w (labels X u w L₀ n) (S := times X u w L₀ n) ht]
    exact ho

/-- Every actual positive finite exit reaches a precise adjacent root. -/
theorem switch_boundary (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {t : ℝ≥0} (ht : times X u w L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    (∃ r, labels X u w L₀ n ω = r.castSucc ∧ X t ω = u r) ∨
      (∃ r, labels X u w L₀ n ω = r.succ ∧ X t ω = w r) := by
  obtain ⟨a, ha, _⟩ := finite_predecessor u w L₀ ht
  exact nextTime_boundary u w _ hcont ha
    (aligned_at_finite u w L₀ hsep hband hcont hinit n ha) ht

/-- The actual recursive label jumps to its adjacent neighbor at the exact root. -/
theorem switch_adjacent (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {t : ℝ≥0} (ht : times X u w L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    (∃ r, labels X u w L₀ n ω = r.castSucc ∧ X t ω = u r ∧
      labels X u w L₀ (n + 1) ω = r.succ) ∨
    (∃ r, labels X u w L₀ n ω = r.succ ∧ X t ω = w r ∧
      labels X u w L₀ (n + 1) ω = r.castSucc) := by
  rw [labels_succ, nextLabel_of_finite u w (labels X u w L₀ n) (S := times X u w L₀ n) ht]
  exact nextMode_at_boundary u w hsep hband
    (switch_boundary u w L₀ hsep hband hcont hinit ht)

/-- After every actual finite switch the state is strictly inside its new
continuation region, including when the first switch occurs at zero. -/
theorem switch_continuationOpen (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {t : ℝ≥0} (ht : times X u w L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    ContinuationOpen u w (labels X u w L₀ (n + 1) ω) (X t ω) := by
  rw [labels_succ, nextLabel_of_finite u w (labels X u w L₀ n) (S := times X u w L₀ n) ht]
  exact nextMode_continuationOpen u w hsep hband
    (switch_boundary u w L₀ hsep hband hcont hinit ht)

/-- Consecutive actual finite exits have different states: the previous state
is strictly inside the current continuation region and the next is in its exit set. -/
theorem consecutive_switch_states_ne (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {s t : ℝ≥0}
    (hs : times X u w L₀ (n + 1) ω = (s : WithTop ℝ≥0))
    (ht : times X u w L₀ (n + 2) ω = (t : WithTop ℝ≥0)) : X t ω ≠ X s ω := by
  have hinside := switch_continuationOpen u w L₀ hsep hband hcont hinit hs
  have hout := finite_nextTime_mem u w (labels X u w L₀ (n + 1)) hcont
    (S := times X u w L₀ (n + 1)) ht
  intro heq
  rw [heq] at hout
  exact hinside.not_mem_exitSet hout

/-- Local finiteness is proved from the actual recursion. If infinitely many
hits lay before a finite horizon, their monotone times would converge. Their
states lie in the finite root set, so continuity would make them eventually
constant, contradicting the actual strict-interior/next-exit distinction. -/
theorem noAccumulation (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω)) :
    SwitchingCount.NoAccumulation (times X u w L₀) ω := by
  intro T
  have hex : ∃ n : ℕ, (T : WithTop ℝ≥0) < times X u w L₀ (n + 1) ω := by
    by_contra hn
    have hbound (n : ℕ) : times X u w L₀ (n + 1) ω ≤ (T : WithTop ℝ≥0) :=
      le_of_not_gt (fun h => hn ⟨n, h⟩)
    let t : ℕ → ℝ≥0 := fun n => (times X u w L₀ (n + 1) ω).untopD 0
    have hcoe (n : ℕ) : (t n : WithTop ℝ≥0) = times X u w L₀ (n + 1) ω := by
      cases he : times X u w L₀ (n + 1) ω with
      | top => exact (WithTop.not_top_le_coe T (he ▸ hbound n)).elim
      | coe a => simp only [t, he]; rfl
    have hm : Monotone t := by
      intro n m hnm
      apply WithTop.coe_le_coe.mp
      rw [hcoe n, hcoe m]
      exact times_mono u w L₀ ω (Nat.add_le_add_right hnm 1)
    have hb : BddAbove (Set.range t) := by
      refine ⟨T, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact WithTop.coe_le_coe.mp ((hcoe n).le.trans (hbound n))
    have hx : Tendsto (fun n => X (t n) ω) atTop (𝓝 (X (⨆ n, t n) ω)) :=
      (hcont ω).continuousAt.tendsto.comp (tendsto_atTop_ciSup hm hb)
    let A : Set ℝ := Set.range u ∪ Set.range w
    have hA : A.Finite := (Set.finite_range u).union (Set.finite_range w)
    have hmem (n : ℕ) : X (t n) ω ∈ A := by
      rcases switch_boundary u w L₀ hsep hband hcont hinit (hcoe n).symm with
        ⟨r, _, hr⟩ | ⟨r, _, hr⟩
      · exact Or.inl ⟨r, hr.symm⟩
      · exact Or.inr ⟨r, hr.symm⟩
    have hevent : ∀ᶠ n : ℕ in atTop, X (t n) ω = X (⨆ n, t n) ω := by
      have hclosed : IsClosed (A \ {X (⨆ n, t n) ω}) := hA.sdiff.isClosed
      have hnhds : (A \ {X (⨆ n, t n) ω})ᶜ ∈ 𝓝 (X (⨆ n, t n) ω) :=
        hclosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [hx.eventually hnhds] with n hn
      by_contra hne
      exact hn ⟨hmem n, hne⟩
    have hnxt : ∀ᶠ n : ℕ in atTop, X (t (n + 1)) ω = X (⨆ n, t n) ω :=
      (tendsto_add_atTop_nat 1).eventually hevent
    obtain ⟨n, hn, hnext⟩ := (hevent.and hnxt).exists
    exact consecutive_switch_states_ne u w L₀ hsep hband hcont hinit
      (hcoe n).symm (hcoe (n + 1)).symm (hnext.trans hn.symm)
  obtain ⟨n, hn⟩ := hex
  exact ⟨n, fun m hnm =>
    hn.trans_le (times_mono u w L₀ ω (Nat.add_le_add_right hnm 1))⟩

section RecursiveStopping

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem history_stopping_measurable (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hL₀ : Measurable[𝓕 0] L₀) (n : ℕ) :
    ∃ h : IsStoppingTime 𝓕 (times X u w L₀ n),
      Measurable[h.measurableSpace] (labels X u w L₀ n) := by
  induction n with
  | zero =>
    refine ⟨isStoppingTime_const 𝓕 (0 : ℝ≥0), ?_⟩
    change Measurable[(isStoppingTime_const 𝓕 (0 : ℝ≥0)).measurableSpace] L₀
    rw [IsStoppingTime.measurableSpace_const]
    exact hL₀
  | succ n ih =>
    obtain ⟨ht, hl⟩ := ih
    exact ⟨nextTime_isStoppingTime u w hX hcont ht hl,
      nextLabel_measurable_at u w hX hcont ht hl⟩

theorem times_isStoppingTime (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hL₀ : Measurable[𝓕 0] L₀) (n : ℕ) :
    IsStoppingTime 𝓕 (times X u w L₀ n) :=
  (history_stopping_measurable u w L₀ hX hcont hL₀ n).choose

theorem labels_measurable_at (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hL₀ : Measurable[𝓕 0] L₀) (n : ℕ) :
    Measurable[(times_isStoppingTime u w L₀ hX hcont hL₀ n).measurableSpace]
      (labels X u w L₀ n) :=
  (history_stopping_measurable u w L₀ hX hcont hL₀ n).choose_spec

end RecursiveStopping

/-- The actual post-intervention finite-menu label. -/
def process (X : ℝ≥0 → Ω → ℝ) (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1)) :
    ℝ≥0 → Ω → Fin (N + 1) :=
  SwitchingLabel.process (times X u w L₀) (labels X u w L₀)

theorem finite_indices (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω)) (T : ℝ≥0) :
    (SwitchingCount.indices (times X u w L₀) T ω).Finite :=
  SwitchingCount.finite_indices (noAccumulation u w L₀ hsep hband hcont hinit) T

/-- The actual current label always occupies its continuation region. The
strict version also accounts for switches that take place exactly at time zero. -/
theorem occupied_region (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω)) (t : ℝ≥0) :
    ContinuationOpen u w (process X u w L₀ t ω) (X t ω) := by
  have hm : Monotone (fun n => times X u w L₀ (n + 1) ω) :=
    fun _ _ hnm => times_mono u w L₀ ω (Nat.add_le_add_right hnm 1)
  have hn := noAccumulation u w L₀ hsep hband hcont hinit
  have hs : times X u w L₀ (SwitchingCount.count (times X u w L₀) t ω) ω ≤
      (t : WithTop ℝ≥0) := by
    by_cases hc : SwitchingCount.count (times X u w L₀) t ω = 0
    · rw [hc, times_zero]
      exact WithTop.coe_le_coe.mpr bot_le
    · have hmem : SwitchingCount.count (times X u w L₀) t ω ∈
          SwitchingCount.indices (times X u w L₀) t ω := by
        rw [SwitchingCount.indices_eq_Ioc hm hn t]
        exact ⟨by omega, le_rfl⟩
      exact hmem.2
  exact continuation_before_nextTime u w _ hcont hs
    (SwitchingLabel.next_time_gt hm hn t)

theorem process_cadlag (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω)) :
    IsCadlag (fun t => process X u w L₀ t ω) :=
  SwitchingLabel.process_cadlag _
    (fun _ _ hnm => times_mono u w L₀ ω (Nat.add_le_add_right hnm 1))
    (noAccumulation u w L₀ hsep hband hcont hinit)

theorem next_switch_gt (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {t : ℝ≥0} (ht : times X u w L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    (t : WithTop ℝ≥0) < times X u w L₀ (n + 2) ω := by
  apply lt_of_not_ge
  intro hle
  have heq : times X u w L₀ (n + 2) ω = (t : WithTop ℝ≥0) := by
    apply le_antisymm hle
    rw [← ht]
    exact times_mono u w L₀ ω (by omega)
  exact consecutive_switch_states_ne u w L₀ hsep hband hcont hinit ht heq rfl

theorem count_at_switch (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {t : ℝ≥0} (ht : times X u w L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    SwitchingCount.count (times X u w L₀) t ω = n + 1 := by
  have hm : Monotone (fun k => times X u w L₀ (k + 1) ω) :=
    fun _ _ h => times_mono u w L₀ ω (Nat.add_le_add_right h 1)
  have hno := noAccumulation u w L₀ hsep hband hcont hinit
  have hnmem : n + 1 ∈ SwitchingCount.indices (times X u w L₀) t ω :=
    ⟨by omega, ht.le⟩
  rw [SwitchingCount.indices_eq_Ioc hm hno t] at hnmem
  have hupper : SwitchingCount.count (times X u w L₀) t ω ≤ n + 1 := by
    by_contra h
    have hnextmem : n + 2 ∈ SwitchingCount.indices (times X u w L₀) t ω := by
      rw [SwitchingCount.indices_eq_Ioc hm hno t]
      exact ⟨by omega, by omega⟩
    exact (not_lt_of_ge hnextmem.2) (next_switch_gt u w L₀ hsep hband hcont hinit ht)
  exact le_antisymm hupper hnmem.2

theorem process_at_switch (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {t : ℝ≥0} (ht : times X u w L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    process X u w L₀ t ω = labels X u w L₀ (n + 1) ω := by
  change labels X u w L₀ (SwitchingCount.count (times X u w L₀) t ω) ω = _
  rw [count_at_switch u w L₀ hsep hband hcont hinit ht]

section ProcessMeasurability

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem measurable_count (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hL₀ : Measurable[𝓕 0] L₀) (T : ℝ≥0) :
    Measurable (SwitchingCount.count (times X u w L₀) T) :=
  SwitchingCount.measurable_count_of_stoppingTime _ 𝓕
    (fun n _ => times_isStoppingTime u w L₀ hX hcont hL₀ n) T

theorem measurable_uncurry_process (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hL₀ : Measurable[𝓕 0] L₀) :
    Measurable (Function.uncurry (process X u w L₀)) :=
  SwitchingLabel.measurable_uncurry_process_of_stoppingTime _ _ 𝓕
    (fun n _ => times_isStoppingTime u w L₀ hX hcont hL₀ n) hL₀
    (fun n _ => labels_measurable_at u w L₀ hX hcont hL₀ n)

theorem stronglyAdapted_process (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hL₀ : Measurable[𝓕 0] L₀) (hinit : ∀ ω, ContinuationClosed u w (L₀ ω) (X 0 ω)) :
    StronglyAdapted 𝓕 (process X u w L₀) :=
  SwitchingLabel.stronglyAdapted_process _ _ 𝓕
    (fun n _ => times_isStoppingTime u w L₀ hX hcont hL₀ n) hL₀
    (fun n _ => labels_measurable_at u w L₀ hX hcont hL₀ n)
    (fun ω _ _ hnm => times_mono u w L₀ ω (Nat.add_le_add_right hnm 1))
    (fun ω => noAccumulation u w L₀ hsep hband hcont (hinit ω))

end ProcessMeasurability

end ItoPort.FiniteChainHysteresis
