import ItoPort.NestedHysteresisCount

/-!
# Intrinsic changes of the encoded label equal the binary switch events

The label's changes are defined from its actual path, independently of the
binary event sets: arbitrarily close strictly earlier times have a different
label. Local finite switching makes these exactly its left jumps. We prove
that this intrinsic set is the finite union of the actual binary events,
then transfer the already established event-cardinality sum.
-/

noncomputable section
namespace ItoPort.NestedHysteresisJumpCount
open MeasureTheory Set
open scoped NNReal BigOperators

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {N : ℕ}

def LeftChange {E : Type*} (p : ℝ≥0 → E) (t : ℝ≥0) : Prop :=
  ∀ a, a < t → ∃ s, a < s ∧ s < t ∧ p s ≠ p t

def jumpSet (p : ℝ≥0 → Fin (N + 1)) (T : ℝ≥0) : Set ℝ≥0 :=
  {t | 0 < t ∧ t ≤ T ∧ LeftChange p t}

def intrinsicCount (p : ℝ≥0 → Fin (N + 1)) (T : ℝ≥0) : ℕ :=
  (jumpSet p T).ncard

private theorem label_ne_of_bit_ne {Y Z : Fin N → Bool}
    (hY : ∀ r s, r < s → Y s = true → Y r = true)
    (hZ : ∀ r s, r < s → Z s = true → Z r = true)
    {r : Fin N} (hbit : Y r ≠ Z r) :
    NestedHysteresisEncoding.label Y ≠ NestedHysteresisEncoding.label Z := by
  intro he
  have hy := NestedHysteresisEncoding.high_iff_lt_label hY r
  have hz := NestedHysteresisEncoding.high_iff_lt_label hZ r
  rw [he] at hy
  have hh : Y r = true ↔ Z r = true := hy.trans hz.symm
  cases h₁ : Y r <;> cases h₂ : Z r <;> simp_all

/-- Away from its actual event set, one binary path is constant on a full
left neighborhood of the horizon. This is derived from its actual count. -/
theorem pair_constant_left {u w : ℝ} (hband : u < w)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {t T : ℝ≥0}
    (ht : 0 < t) (htT : t ≤ T)
    (hno : t ∉ NestedHysteresisCount.pairEvents X u w T ω) :
    ∃ a, a < t ∧ ∀ s, a ≤ s → s ≤ t →
      HysteresisPolicy.process X u w true s ω = HysteresisPolicy.process X u w true t ω := by
  let n := SwitchingCount.count (HysteresisPolicy.times X u w true) t ω
  have hm : Monotone (fun k => HysteresisPolicy.times X u w true (k + 1) ω) :=
    fun _ _ hij => HysteresisPolicy.times_mono u w true ω (Nat.add_le_add_right hij 1)
  have hna := HysteresisPolicy.noAccumulation hband true hcont ω
  have hs : HysteresisPolicy.times X u w true n ω ≤ (t : WithTop ℝ≥0) := by
    by_cases hn : n = 0
    · rw [hn, HysteresisPolicy.times_zero]
      exact WithTop.coe_le_coe.mpr bot_le
    · have hi : n ∈ SwitchingCount.indices (HysteresisPolicy.times X u w true) t ω := by
        rw [SwitchingCount.indices_eq_Ioc hm hna t]
        exact ⟨by omega, le_rfl⟩
      exact hi.2
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hs)
  have hat : a ≤ t := WithTop.coe_le_coe.mp (ha ▸ hs)
  have halt : a < t := by
    apply lt_of_le_of_ne hat
    intro he
    have hn : 1 ≤ n := by
      by_contra hn
      have hz : n = 0 := by omega
      rw [hz, HysteresisPolicy.times_zero] at ha
      have ha0 : a = 0 := WithTop.coe_injective ha
      exact (ne_of_gt ht) (he.symm.trans ha0)
    apply hno
    exact (NestedHysteresisCount.mem_pairEvents hband hcont).mpr
      ⟨n, hn, ha.symm.trans (congrArg (fun q : ℝ≥0 => (q : WithTop ℝ≥0)) he), htT⟩
  refine ⟨a, halt, ?_⟩
  intro s has hst
  have hp := NestedHysteresisEvents.process_on_interval hband hcont
    (n := n) (s := s) (by rw [← ha]; exact WithTop.coe_le_coe.mpr has)
    ((WithTop.coe_le_coe.mpr hst).trans_lt (SwitchingLabel.next_time_gt hm hna t))
  exact hp

variable {u w : Fin N → ℝ}
    (hband : ∀ r, u r < w r)
    (hu : ∀ r s, r < s → u s < u r)
    (hw : ∀ r s, r < s → w s < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ∀ r, X 0 ω ≤ u r)

include hband hu hw hcont hinit in
/-- A genuine binary switch changes the actual encoded label. The changed
bit and nesting force different labels even without counting events. -/
theorem leftChange_of_event {T t : ℝ≥0}
    (hevent : t ∈ NestedHysteresisCount.mergedEvents X u w T ω) :
    LeftChange (fun s => NestedHysteresisEncoding.process X u w s ω) t := by
  classical
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hevent
  obtain ⟨n, hn, hnt, _⟩ := (NestedHysteresisCount.mem_pairEvents (hband r) hcont).mp hr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨b, hb, hbt⟩ := NestedHysteresisEvents.previous_time_lt
    (hband r) hcont (hinit r) hnt
  intro a hat
  obtain ⟨s, hleft, hst⟩ := exists_between (max_lt hat hbt)
  refine ⟨s, (le_max_left _ _).trans_lt hleft, hst, ?_⟩
  have hbefore := NestedHysteresisEvents.process_on_interval (hband r) hcont
    (n := n) (s := s) (by rw [hb]; exact WithTop.coe_le_coe.mpr ((le_max_right _ _).trans hleft.le))
    (by rw [hnt]; exact WithTop.coe_lt_coe.mpr hst)
  have hafter := HysteresisPolicy.process_at_switch (hband r) true hcont hnt
  apply label_ne_of_bit_ne
    (NestedHysteresisEncoding.indicators_nested hband hu hw hcont
      (fun r => (hinit r).trans (hband r).le) s)
    (NestedHysteresisEncoding.indicators_nested hband hu hw hcont
      (fun r => (hinit r).trans (hband r).le) t) (r := r)
  change HysteresisPolicy.process X (u r) (w r) true s ω ≠
    HysteresisPolicy.process X (u r) (w r) true t ω
  rw [hbefore, hafter]
  exact (HysteresisPolicy.phase_succ_ne true n).symm

include hband hcont in
/-- At a non-event, finitely many actual binary left neighborhoods have a
common left neighborhood, so the encoded label cannot change there. -/
theorem event_of_leftChange {T t : ℝ≥0} (ht : 0 < t) (htT : t ≤ T)
    (hchange : LeftChange (fun s => NestedHysteresisEncoding.process X u w s ω) t) :
    t ∈ NestedHysteresisCount.mergedEvents X u w T ω := by
  classical
  by_contra hn
  have hno (r : Fin N) : t ∉ NestedHysteresisCount.pairEvents X (u r) (w r) T ω := by
    intro hr
    exact hn (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hr⟩)
  have hex (r : Fin N) := pair_constant_left (hband r) hcont ht htT (hno r)
  let a (r : Fin N) := Classical.choose (hex r)
  have ha (r : Fin N) := Classical.choose_spec (hex r)
  let b := Finset.univ.sup a
  have hbt : b < t := (Finset.sup_lt_iff ht).mpr (fun r _ => (ha r).1)
  obtain ⟨s, hbs, hst, hne⟩ := hchange b hbt
  apply hne
  apply congrArg NestedHysteresisEncoding.label
  funext r
  exact (ha r).2 s ((Finset.le_sup (f := a) (Finset.mem_univ r)).trans hbs.le) hst.le

include hband hu hw hcont hinit in
/-- Exact intrinsic jump set of the actual encoded path, including its
finiteness. The definition of `jumpSet` never refers to binary event times. -/
theorem jumpSet_eq_events (T : ℝ≥0) :
    jumpSet (fun t => NestedHysteresisEncoding.process X u w t ω) T =
      (NestedHysteresisCount.mergedEvents X u w T ω : Set ℝ≥0) := by
  classical
  ext t
  constructor
  · rintro ⟨ht, htT, hc⟩
    exact event_of_leftChange hband hcont ht htT hc
  · intro he
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp he
    obtain ⟨n, hn, hnt, htT⟩ := (NestedHysteresisCount.mem_pairEvents (hband r) hcont).mp hr
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨a, _, hat⟩ := NestedHysteresisEvents.previous_time_lt (hband r) hcont (hinit r) hnt
    exact ⟨(bot_le : (0 : ℝ≥0) ≤ a).trans_lt hat, htT,
      leftChange_of_event hband hu hw hcont hinit he⟩

include hband hu hw hcont hinit in
/-- The literal count identity from the binary path construction: the number
of actual label changes equals the sum of the actual pair switch counts. -/
theorem intrinsicCount_eq_sum (T : ℝ≥0) :
    intrinsicCount (fun t => NestedHysteresisEncoding.process X u w t ω) T =
      ∑ r : Fin N, SwitchingCount.count (HysteresisPolicy.times X (u r) (w r) true) T ω := by
  rw [intrinsicCount, jumpSet_eq_events hband hu hw hcont hinit]
  simpa only [Set.ncard_coe_finset] using
    NestedHysteresisCount.mergedEvents_card hband hu hw hcont hinit T

end ItoPort.NestedHysteresisJumpCount
