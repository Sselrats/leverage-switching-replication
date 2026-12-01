import ItoPort.FiniteChainHysteresis
import ItoPort.CIRSwitchingControl

/-!
# Actual adjacent switching with overlapping compatible bands

Labels 0, 1, 2 represent physical levels 1, 2, 3. The strict order is
`gamma < u < zeta < beta`: the pair bands overlap. Label 0 hits `u` and
switches to 1; label 2 hits `zeta` and switches to 1; label 1 hits `gamma`
or `beta` and switches respectively to 2 or 0.

This adapts the internal `FourThresholdPolicy` first-hit construction with
the different lower transition. The continuation regions, exact transitions,
stopping-label measurability and nonaccumulation are proved from actual
continuous adapted paths. In particular, no disjoint-band assumption or
assumed holding, jump, expected-count or gain conclusion is used.
-/

noncomputable section
namespace ItoPort.CompatibleAdjacentPolicy
open MeasureTheory Set Filter
open scoped NNReal Topology

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

def ContinuationClosed (gamma u zeta beta : ℝ) (k : Fin 3) (y : ℝ) : Prop :=
  (k = 0 → u ≤ y) ∧ (k = 1 → gamma ≤ y ∧ y ≤ beta) ∧ (k = 2 → y ≤ zeta)

def ContinuationOpen (gamma u zeta beta : ℝ) (k : Fin 3) (y : ℝ) : Prop :=
  (k = 0 → u < y) ∧ (k = 1 → gamma < y ∧ y < beta) ∧ (k = 2 → y < zeta)

theorem ContinuationOpen.closed {gamma u zeta beta y : ℝ} {k : Fin 3}
    (h : ContinuationOpen gamma u zeta beta k y) :
    ContinuationClosed gamma u zeta beta k y :=
  ⟨fun hk => (h.1 hk).le, fun hk => ⟨(h.2.1 hk).1.le, (h.2.1 hk).2.le⟩,
    fun hk => (h.2.2 hk).le⟩

def Boundary (gamma u zeta beta : ℝ) (k : Fin 3) (y : ℝ) : Prop :=
  (k = 0 ∧ y = u) ∨ (k = 2 ∧ y = zeta) ∨
    (k = 1 ∧ y = gamma) ∨ (k = 1 ∧ y = beta)

def Transition (gamma u zeta beta : ℝ) (before after : Fin 3) (y : ℝ) : Prop :=
  (before = 0 ∧ after = 1 ∧ y = u) ∨
  (before = 2 ∧ after = 1 ∧ y = zeta) ∨
  (before = 1 ∧ after = 2 ∧ y = gamma) ∨
  (before = 1 ∧ after = 0 ∧ y = beta)

def exitSet (gamma u zeta beta : ℝ) (k : Fin 3) : Set ℝ :=
  {y | Boundary gamma u zeta beta k y}

theorem isClosed_exitSet (gamma u zeta beta : ℝ) (k : Fin 3) :
    IsClosed (exitSet gamma u zeta beta k) := by
  fin_cases k <;> simp [exitSet, Boundary]
  exact isClosed_singleton.union isClosed_singleton

theorem ContinuationOpen.not_mem_exitSet {gamma u zeta beta y : ℝ} {k : Fin 3}
    (h : ContinuationOpen gamma u zeta beta k y) : y ∉ exitSet gamma u zeta beta k := by
  rintro (⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩)
  · exact lt_irrefl _ (h.1 hk)
  · exact lt_irrefl _ (h.2.2 hk)
  · exact lt_irrefl _ (h.2.1 hk).1
  · exact lt_irrefl _ (h.2.1 hk).2

def nextMode (gamma : ℝ) (k : Fin 3) (y : ℝ) : Fin 3 :=
  if k = 0 then 1 else if k = 2 then 1 else if y ≤ gamma then 2 else 0

theorem nextMode_transition {gamma u zeta beta y : ℝ} {k : Fin 3}
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (hb : Boundary gamma u zeta beta k y) :
    Transition gamma u zeta beta k (nextMode gamma k y) y := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [Transition, nextMode]
  · simp [Transition, nextMode]
  · simp [Transition, nextMode]
  · simp [Transition, nextMode, not_le.mpr (hgu.trans (huz.trans hzb))]

theorem Transition.changes {gamma u zeta beta y : ℝ} {k l : Fin 3}
    (h : Transition gamma u zeta beta k l y) : l ≠ k := by
  rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide

/-- Every actual transition changes the index by exactly one. -/
theorem Transition.adjacent {gamma u zeta beta y : ℝ} {k l : Fin 3}
    (h : Transition gamma u zeta beta k l y) :
    l.val = k.val + 1 ∨ k.val = l.val + 1 := by
  rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> norm_num

theorem Transition.continuationOpen {gamma u zeta beta y : ℝ} {k l : Fin 3}
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (h : Transition gamma u zeta beta k l y) :
    ContinuationOpen gamma u zeta beta l y := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · simpa [ContinuationOpen] using And.intro hgu (huz.trans hzb)
  · simpa [ContinuationOpen] using And.intro (hgu.trans huz) hzb
  · simpa [ContinuationOpen] using hgu.trans huz
  · simpa [ContinuationOpen] using huz.trans hzb

def initialMode (u x : ℝ) : Fin 3 := if x < u then 2 else 0

theorem initialMode_aligned {gamma u zeta beta x : ℝ} (huz : u < zeta) :
    ContinuationClosed gamma u zeta beta (initialMode u x) x := by
  by_cases hx : x < u
  · simpa [initialMode, hx, ContinuationClosed] using (hx.trans huz).le
  · simpa [initialMode, hx, ContinuationClosed] using le_of_not_gt hx

def nextTime (X : ℝ≥0 → Ω → ℝ) (gamma u zeta beta : ℝ)
    (L : Ω → Fin 3) (S : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X (exitSet gamma u zeta beta (L ω)) S ω

theorem start_le_nextTime (gamma u zeta beta : ℝ) (L : Ω → Fin 3)
    (S : Ω → WithTop ℝ≥0) (ω : Ω) : S ω ≤ nextTime X gamma u zeta beta L S ω :=
  ThresholdHittingPolicy.start_le_hitAfterStopping _ S ω

theorem finite_nextTime_boundary (gamma u zeta beta : ℝ) (L : Ω → Fin 3)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (ht : nextTime X gamma u zeta beta L S ω = (t : WithTop ℝ≥0)) :
    Boundary gamma u zeta beta (L ω) (X t ω) :=
  ThresholdHittingPolicy.finite_hitAfterStopping_mem (isClosed_exitSet _ _ _ _ _) hcont ht

def nextLabel (X : ℝ≥0 → Ω → ℝ) (gamma u zeta beta : ℝ)
    (L : Ω → Fin 3) (S : Ω → WithTop ℝ≥0) (ω : Ω) : Fin 3 :=
  nextMode gamma (L ω) (stoppedValue X (nextTime X gamma u zeta beta L S) ω)

theorem nextLabel_of_finite (gamma u zeta beta : ℝ) (L : Ω → Fin 3)
    {S : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (ht : nextTime X gamma u zeta beta L S ω = (t : WithTop ℝ≥0)) :
    nextLabel X gamma u zeta beta L S ω = nextMode gamma (L ω) (X t ω) := by
  simp only [nextLabel, stoppedValue, ht]
  rfl

section Stopping
variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem nextTime_isStoppingTime (gamma u zeta beta : ℝ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime 𝓕 S)
    {L : Ω → Fin 3} (hL : Measurable[hS.measurableSpace] L) :
    IsStoppingTime 𝓕 (nextTime X gamma u zeta beta L S) := by
  intro T
  have hf (k : Fin 3) := ThresholdHittingPolicy.hitAfterStopping_isStoppingTime
    (isClosed_exitSet gamma u zeta beta k) hX hcont hS
  have heq : {ω | nextTime X gamma u zeta beta L S ω ≤ (T : WithTop ℝ≥0)} =
      ⋃ k : Fin 3, ({ω | L ω = k} ∩ {ω | S ω ≤ (T : WithTop ℝ≥0)}) ∩
        {ω | ThresholdHittingPolicy.hitAfterStopping X (exitSet gamma u zeta beta k) S ω ≤
          (T : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨L ω, ⟨rfl, (start_le_nextTime gamma u zeta beta L S ω).trans h⟩, h⟩
    · rintro ⟨k, ⟨hk, _⟩, hh⟩
      simpa only [nextTime, hk] using hh
  rw [heq]
  apply MeasurableSet.iUnion
  intro k
  exact ((hL (measurableSet_singleton k)).2 T).inter ((hf k).measurableSet_le T)

theorem measurable_nextMode (gamma : ℝ) :
    Measurable (fun p : Fin 3 × ℝ => nextMode gamma p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro k
  by_cases h0 : k = 0
  · simp [nextMode, h0]
  · by_cases h2 : k = 2
    · simp [nextMode, h2]
    · simpa only [nextMode, h0, ite_false, h2, id_eq] using
        (Measurable.ite (measurableSet_le measurable_id (measurable_const : Measurable (fun _ : ℝ => gamma)))
          (measurable_const : Measurable (fun _ : ℝ => (2 : Fin 3)))
          (measurable_const : Measurable (fun _ : ℝ => (0 : Fin 3))))

theorem nextLabel_measurable_at (gamma u zeta beta : ℝ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime 𝓕 S)
    {L : Ω → Fin 3} (hL : Measurable[hS.measurableSpace] L) :
    Measurable[(nextTime_isStoppingTime gamma u zeta beta hX hcont hS hL).measurableSpace]
      (nextLabel X gamma u zeta beta L S) := by
  have hnext := nextTime_isStoppingTime gamma u zeta beta hX hcont hS hL
  have hLnext : Measurable[hnext.measurableSpace] L :=
    hL.mono (hS.measurableSpace_mono hnext (start_le_nextTime gamma u zeta beta L S)) le_rfl
  have hstate := measurable_stoppedValue (hX.isStronglyProgressive_of_continuous hcont) hnext
  exact (measurable_nextMode gamma).comp (hLnext.prodMk hstate)
end Stopping

def history (X : ℝ≥0 → Ω → ℝ) (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3) :
    ℕ → (Ω → WithTop ℝ≥0) × (Ω → Fin 3)
  | 0 => (fun _ => (0 : ℝ≥0), L₀)
  | n + 1 => (nextTime X gamma u zeta beta (history X gamma u zeta beta L₀ n).2
      (history X gamma u zeta beta L₀ n).1,
      nextLabel X gamma u zeta beta (history X gamma u zeta beta L₀ n).2
      (history X gamma u zeta beta L₀ n).1)

def times (X : ℝ≥0 → Ω → ℝ) (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (n : ℕ) : Ω → WithTop ℝ≥0 := (history X gamma u zeta beta L₀ n).1

def labels (X : ℝ≥0 → Ω → ℝ) (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (n : ℕ) : Ω → Fin 3 := (history X gamma u zeta beta L₀ n).2

@[simp] theorem times_zero (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3) (ω : Ω) :
    times X gamma u zeta beta L₀ 0 ω = (0 : ℝ≥0) := rfl
@[simp] theorem labels_zero (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3) :
    labels X gamma u zeta beta L₀ 0 = L₀ := rfl

theorem times_succ (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3) (n : ℕ) :
    times X gamma u zeta beta L₀ (n + 1) =
      nextTime X gamma u zeta beta (labels X gamma u zeta beta L₀ n)
        (times X gamma u zeta beta L₀ n) := rfl

theorem labels_succ (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3) (n : ℕ) :
    labels X gamma u zeta beta L₀ (n + 1) =
      nextLabel X gamma u zeta beta (labels X gamma u zeta beta L₀ n)
        (times X gamma u zeta beta L₀ n) := rfl

theorem times_mono (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3) (ω : Ω) :
    Monotone (fun n => times X gamma u zeta beta L₀ n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  exact start_le_nextTime gamma u zeta beta _ _ ω

theorem switch_boundary (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X gamma u zeta beta L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    Boundary gamma u zeta beta (labels X gamma u zeta beta L₀ n ω) (X t ω) :=
  finite_nextTime_boundary gamma u zeta beta _ hcont ht

theorem switch_transition (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X gamma u zeta beta L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    Transition gamma u zeta beta (labels X gamma u zeta beta L₀ n ω)
      (labels X gamma u zeta beta L₀ (n + 1) ω) (X t ω) := by
  rw [labels_succ, nextLabel_of_finite gamma u zeta beta (labels X gamma u zeta beta L₀ n)
    (S := times X gamma u zeta beta L₀ n) ht]
  exact nextMode_transition hgu huz hzb (switch_boundary gamma u zeta beta L₀ hcont ht)

theorem switch_continuationOpen (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X gamma u zeta beta L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    ContinuationOpen gamma u zeta beta (labels X gamma u zeta beta L₀ (n + 1) ω) (X t ω) :=
  (switch_transition gamma u zeta beta L₀ hgu huz hzb hcont ht).continuationOpen hgu huz hzb

/-- Consecutive finite boundary hits cannot occur at the same state. -/
theorem consecutive_switch_states_ne (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {s t : ℝ≥0} {ω : Ω}
    (hs : times X gamma u zeta beta L₀ (n + 1) ω = (s : WithTop ℝ≥0))
    (ht : times X gamma u zeta beta L₀ (n + 2) ω = (t : WithTop ℝ≥0)) :
    X t ω ≠ X s ω := by
  have hinside := switch_continuationOpen gamma u zeta beta L₀ hgu huz hzb hcont hs
  have hout := switch_boundary gamma u zeta beta L₀ hcont ht
  intro heq
  rw [heq] at hout
  exact hinside.not_mem_exitSet hout

/-- Nonaccumulation follows from continuity and the actual finite boundary
set. It is not an input to the policy construction. -/
theorem noAccumulation (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    SwitchingCount.NoAccumulation (times X gamma u zeta beta L₀) ω := by
  intro T
  have hex : ∃ n : ℕ, (T : WithTop ℝ≥0) < times X gamma u zeta beta L₀ (n + 1) ω := by
    by_contra hn
    have hbound (n : ℕ) : times X gamma u zeta beta L₀ (n + 1) ω ≤ (T : WithTop ℝ≥0) :=
      le_of_not_gt (fun h => hn ⟨n, h⟩)
    let t : ℕ → ℝ≥0 := fun n => (times X gamma u zeta beta L₀ (n + 1) ω).untopD 0
    have hcoe (n : ℕ) : (t n : WithTop ℝ≥0) = times X gamma u zeta beta L₀ (n + 1) ω := by
      cases he : times X gamma u zeta beta L₀ (n + 1) ω with
      | top => exact (WithTop.not_top_le_coe T (he ▸ hbound n)).elim
      | coe u => simp only [t, he]; rfl
    have hm : Monotone t := by
      intro n m hnm
      apply WithTop.coe_le_coe.mp
      rw [hcoe n, hcoe m]
      exact times_mono gamma u zeta beta L₀ ω (Nat.add_le_add_right hnm 1)
    have hb : BddAbove (Set.range t) := by
      refine ⟨T, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact WithTop.coe_le_coe.mp ((hcoe n).le.trans (hbound n))
    have hx : Tendsto (fun n => X (t n) ω) atTop (𝓝 (X (⨆ n, t n) ω)) :=
      (hcont ω).continuousAt.tendsto.comp (tendsto_atTop_ciSup hm hb)
    let A : Set ℝ := {gamma, u, zeta, beta}
    have hA : A.Finite := by simp [A]
    have hmem (n : ℕ) : X (t n) ω ∈ A := by
      rcases switch_boundary gamma u zeta beta L₀ hcont (hcoe n).symm with
        ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩ <;> simp [A, hr]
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
    exact consecutive_switch_states_ne gamma u zeta beta L₀ hgu huz hzb hcont
      (hcoe n).symm (hcoe (n + 1)).symm (hnext.trans hn.symm)
  obtain ⟨n, hn⟩ := hex
  exact ⟨n, fun m hnm => hn.trans_le
    (times_mono gamma u zeta beta L₀ ω (Nat.add_le_add_right hnm 1))⟩

section RecursiveStopping
variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem history_stopping_measurable (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hL₀ : Measurable[𝓕 0] L₀) (n : ℕ) :
    ∃ h : IsStoppingTime 𝓕 (times X gamma u zeta beta L₀ n),
      Measurable[h.measurableSpace] (labels X gamma u zeta beta L₀ n) := by
  induction n with
  | zero =>
    refine ⟨isStoppingTime_const 𝓕 (0 : ℝ≥0), ?_⟩
    change Measurable[(isStoppingTime_const 𝓕 (0 : ℝ≥0)).measurableSpace] L₀
    rw [IsStoppingTime.measurableSpace_const]
    exact hL₀
  | succ n ih =>
    obtain ⟨ht, hl⟩ := ih
    exact ⟨nextTime_isStoppingTime gamma u zeta beta hX hcont ht hl,
      nextLabel_measurable_at gamma u zeta beta hX hcont ht hl⟩

theorem times_isStoppingTime (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hL₀ : Measurable[𝓕 0] L₀) (n : ℕ) :
    IsStoppingTime 𝓕 (times X gamma u zeta beta L₀ n) :=
  (history_stopping_measurable gamma u zeta beta L₀ hX hcont hL₀ n).choose

theorem labels_measurable_at (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hL₀ : Measurable[𝓕 0] L₀) (n : ℕ) :
    Measurable[(times_isStoppingTime gamma u zeta beta L₀ hX hcont hL₀ n).measurableSpace]
      (labels X gamma u zeta beta L₀ n) :=
  (history_stopping_measurable gamma u zeta beta L₀ hX hcont hL₀ n).choose_spec
end RecursiveStopping

/-- Before an actual boundary hit, continuous aligned paths remain strictly
inside the current continuation region. -/
theorem continuation_before_nextTime (gamma u zeta beta : ℝ) (L : Ω → Fin 3)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} {s t : ℝ≥0} {ω : Ω}
    (hS : S ω = (s : WithTop ℝ≥0))
    (hinit : ContinuationClosed gamma u zeta beta (L ω) (X s ω))
    (hstart : s ≤ t) (hnext : (t : WithTop ℝ≥0) < nextTime X gamma u zeta beta L S ω) :
    ContinuationOpen gamma u zeta beta (L ω) (X t ω) := by
  have hlower (c : ℝ) (hi : c ≤ X s ω) (hc : c ∈ exitSet gamma u zeta beta (L ω)) :
      c < X t ω := by
    by_contra h
    obtain ⟨v, hv, heq⟩ := intermediate_value_Icc' hstart (hcont ω).continuousOn
      ⟨le_of_not_gt h, hi⟩
    have hh := (ThresholdHittingPolicy.hitAfterStopping_le_iff
      (isClosed_exitSet gamma u zeta beta (L ω)) hcont S t ω).mpr
      ⟨v, by rw [hS]; exact WithTop.coe_le_coe.mpr hv.1, hv.2, by rw [show X v ω = c from heq]; exact hc⟩
    exact (not_lt_of_ge hh) hnext
  have hupper (c : ℝ) (hi : X s ω ≤ c) (hc : c ∈ exitSet gamma u zeta beta (L ω)) :
      X t ω < c := by
    by_contra h
    obtain ⟨v, hv, heq⟩ := intermediate_value_Icc hstart (hcont ω).continuousOn
      ⟨hi, le_of_not_gt h⟩
    have hh := (ThresholdHittingPolicy.hitAfterStopping_le_iff
      (isClosed_exitSet gamma u zeta beta (L ω)) hcont S t ω).mpr
      ⟨v, by rw [hS]; exact WithTop.coe_le_coe.mpr hv.1, hv.2, by rw [show X v ω = c from heq]; exact hc⟩
    exact (not_lt_of_ge hh) hnext
  exact ⟨fun hk => hlower u (hinit.1 hk) (Or.inl ⟨hk, rfl⟩),
    fun hk => ⟨hlower gamma (hinit.2.1 hk).1 (Or.inr (Or.inr (Or.inl ⟨hk, rfl⟩))),
      hupper beta (hinit.2.1 hk).2 (Or.inr (Or.inr (Or.inr ⟨hk, rfl⟩)))⟩,
    fun hk => hupper zeta (hinit.2.2 hk) (Or.inr (Or.inl ⟨hk, rfl⟩))⟩

theorem aligned_at_finite (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed gamma u zeta beta (L₀ ω) (X 0 ω))
    (n : ℕ) {t : ℝ≥0} (ht : times X gamma u zeta beta L₀ n ω = (t : WithTop ℝ≥0)) :
    ContinuationClosed gamma u zeta beta (labels X gamma u zeta beta L₀ n ω) (X t ω) := by
  cases n with
  | zero =>
    have ht0 : t = 0 := WithTop.coe_injective ht.symm
    simpa only [ht0, labels_zero] using hinit
  | succ n => exact (switch_continuationOpen gamma u zeta beta L₀ hgu huz hzb hcont ht).closed

def process (X : ℝ≥0 → Ω → ℝ) (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3) :
    ℝ≥0 → Ω → Fin 3 := SwitchingLabel.process (times X gamma u zeta beta L₀)
      (labels X gamma u zeta beta L₀)

/-- The actual post-intervention label is always in its strict holding region,
including u first switch at time zero. -/
theorem occupied_region (gamma u zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed gamma u zeta beta (L₀ ω) (X 0 ω)) (t : ℝ≥0) :
    ContinuationOpen gamma u zeta beta (process X gamma u zeta beta L₀ t ω) (X t ω) := by
  have hm : Monotone (fun n => times X gamma u zeta beta L₀ (n + 1) ω) :=
    fun _ _ hnm => times_mono gamma u zeta beta L₀ ω (Nat.add_le_add_right hnm 1)
  have hn := noAccumulation gamma u zeta beta L₀ hgu huz hzb hcont ω
  have hs : times X gamma u zeta beta L₀
      (SwitchingCount.count (times X gamma u zeta beta L₀) t ω) ω ≤ (t : WithTop ℝ≥0) := by
    by_cases hc : SwitchingCount.count (times X gamma u zeta beta L₀) t ω = 0
    · rw [hc, times_zero]
      exact WithTop.coe_le_coe.mpr bot_le
    · have hmem : SwitchingCount.count (times X gamma u zeta beta L₀) t ω ∈
          SwitchingCount.indices (times X gamma u zeta beta L₀) t ω := by
        rw [SwitchingCount.indices_eq_Ioc hm hn t]
        exact ⟨by omega, le_rfl⟩
      exact hmem.2
  obtain ⟨s, hsEq⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hs)
  have hst : s ≤ t := WithTop.coe_le_coe.mp (hsEq.le.trans hs)
  exact continuation_before_nextTime gamma u zeta beta _ hcont hsEq.symm
    (aligned_at_finite gamma u zeta beta L₀ hgu huz hzb hcont hinit _ hsEq.symm)
    hst (SwitchingLabel.next_time_gt hm hn t)

section ActualPolicy
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The actual admissible overlapping adjacent policy. Its source process can be
any continuous adapted state; positivity and CIR are used by later reward results. -/
def policy (gamma u zeta beta : ℝ) (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 (initialMode u x) where
  times := times X gamma u zeta beta (fun _ => initialMode u x)
  labels := labels X gamma u zeta beta (fun _ => initialMode u x)
  initial_time := times_zero gamma u zeta beta _
  initial_label := fun _ => rfl
  stopping := fun n _ => times_isStoppingTime gamma u zeta beta _ hX hcont measurable_const n
  label_measurable := fun n _ =>
    labels_measurable_at gamma u zeta beta _ hX hcont measurable_const n
  ordered := ae_of_all μ (fun ω _ _ hnm =>
    times_mono gamma u zeta beta _ ω (Nat.add_le_add_right hnm 1))
  no_accumulation := ae_of_all μ (noAccumulation gamma u zeta beta _ hgu huz hzb hcont)
  changes_label := by
    apply ae_of_all
    intro ω n hn
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hn.ne
    exact (switch_transition gamma u zeta beta _ hgu huz hzb hcont ht.symm).changes

@[simp] theorem policy_times (gamma u zeta beta : ℝ)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    (policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).times =
      times X gamma u zeta beta (fun _ => initialMode u x) := rfl

@[simp] theorem policy_labels (gamma u zeta beta : ℝ)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    (policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).labels =
      labels X gamma u zeta beta (fun _ => initialMode u x) := rfl

@[simp] theorem policy_process (gamma u zeta beta : ℝ)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    (policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).process =
      process X gamma u zeta beta (fun _ => initialMode u x) := rfl

/-- No holding premise is assumed: it follows from the actual recursion and
its deterministic initial state. -/
theorem policy_holding (gamma u zeta beta : ℝ)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ)
    (hinit : ∀ ω, X 0 ω = x) (t : ℝ≥0) (ω : Ω) :
    ContinuationOpen gamma u zeta beta
      ((policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).process t ω) (X t ω) := by
  apply occupied_region gamma u zeta beta _ hgu huz hzb hcont
  rw [hinit ω]
  exact initialMode_aligned huz

/-- Each actual finite positive-index intervention is one of the four exact adjacent
boundary transitions; no jump-calibration premise is used. -/
theorem policy_transition (gamma u zeta beta : ℝ)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ)
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : (policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).times (n + 1) ω =
      (t : WithTop ℝ≥0)) :
    Transition gamma u zeta beta
      ((policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).labels n ω)
      ((policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).labels (n + 1) ω) (X t ω) :=
  switch_transition gamma u zeta beta _ hgu huz hzb hcont ht
/-- The actual policy satisfies the adjacent-jump property required by
finite adjacent initialization, including positive-index time-zero switches. -/
theorem policy_adjacent (gamma u zeta beta : ℝ)
    (hgu : gamma < u) (huz : u < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    ∀ᵐ ω ∂μ, ∀ n,
      (policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).times (n + 1) ω < ⊤ →
      ((policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).labels (n + 1) ω).val =
          ((policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).labels n ω).val + 1 ∨
        ((policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).labels n ω).val =
          ((policy (μ := μ) gamma u zeta beta hgu huz hzb X hX hcont x).labels (n + 1) ω).val + 1 := by
  apply ae_of_all
  intro ω n hn
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hn.ne
  exact (policy_transition gamma u zeta beta hgu huz hzb X hX hcont x ht.symm).adjacent

end ActualPolicy

end ItoPort.CompatibleAdjacentPolicy
