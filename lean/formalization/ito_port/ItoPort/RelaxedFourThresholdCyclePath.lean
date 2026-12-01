import ItoPort.RelaxedFourThresholdPolicy
import ItoPort.FourThresholdHistoryShift
import ItoPort.FourThresholdCyclePath

/-! # Literal two- or three-switch cycles of the relaxed policy

The cycle starts in the middle label at z. The original recursive policy
is reused with gamma<z, a<z<beta, without gamma<a. A lower exit follows
high mode directly to z; an upper exit follows low mode to a and then high
mode to z. Finite endpoints are actual interventions, with exactly two or
three switches. Hitting zero is excluded by actual positive paths.

The reflected statements use the existing mirror-policy construction;
no claim about expected rewards, iid cycles, or recurrence is assumed here.
-/
noncomputable section
namespace ItoPort.RelaxedFourThresholdCyclePath
open MeasureTheory Set Filter
open scoped NNReal Topology
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- A second hit of the same closed target adds no extra elapsed time. -/
theorem hitAfterStopping_idem {A : Set ℝ} (hA : IsClosed A)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (S : Ω → WithTop ℝ≥0) (ω : Ω) :
    ThresholdHittingPolicy.hitAfterStopping X A
      (ThresholdHittingPolicy.hitAfterStopping X A S) ω =
      ThresholdHittingPolicy.hitAfterStopping X A S ω := by
  cases ht : ThresholdHittingPolicy.hitAfterStopping X A S ω with
  | top => exact ThresholdHittingPolicy.hitAfterStopping_of_top A ht
  | coe t =>
    rw [ThresholdHittingPolicy.hitAfterStopping_of_coe A ht]
    exact le_antisymm (hittingAfter_le_of_mem le_rfl
      (ThresholdHittingPolicy.finite_hitAfterStopping_mem hA hX ht)) (le_hittingAfter ω)

variable (gamma a z beta : ℝ)
local notation "τ" => FourThresholdPolicy.times X gamma a z beta (fun _ => 1)
local notation "ι" => FourThresholdPolicy.labels X gamma a z beta (fun _ => 1)

/-- The literal middle-mode first exit. -/
def exitTime (X : ℝ≥0 → Ω → ℝ) (gamma beta : ℝ) : Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X {gamma,beta} (fun _ => (0 : ℝ≥0))

@[simp] theorem first_time : τ 1 = exitTime X gamma beta := by
  funext ω
  change ThresholdHittingPolicy.hitAfterStopping X
    (FourThresholdPolicy.exitSet gamma a z beta 1) (fun _ => (0 : ℝ≥0)) ω = _
  rw [FourThresholdCyclePath.exitSet_one]
  rfl

/-- The lower branch has the exact history middle, high, middle. -/
theorem lower_branch {ω : Ω} {s : ℝ≥0}
    (hs : exitTime X gamma beta ω = (s : WithTop ℝ≥0)) (hγ : X s ω = gamma) :
    ι 1 ω = 2 ∧
    τ 2 ω = ThresholdHittingPolicy.hitAfterStopping X {z} (exitTime X gamma beta) ω ∧
    ι 2 ω = 1 := by
  have ht : τ 1 ω = (s : WithTop ℝ≥0) := by rw [first_time]; exact hs
  have hl : ι 1 ω = 2 := by
    rw [FourThresholdPolicy.labels_succ,
      FourThresholdPolicy.nextLabel_of_finite gamma a z beta (ι 0) (S := τ 0) ht]
    simp [FourThresholdPolicy.labels_zero,FourThresholdPolicy.nextMode,hγ]
  refine ⟨hl,?_,?_⟩
  · change ThresholdHittingPolicy.hitAfterStopping X
      (FourThresholdPolicy.exitSet gamma a z beta (ι 1 ω)) (τ 1) ω = _
    rw [hl,FourThresholdCyclePath.exitSet_two,first_time]
  · change FourThresholdPolicy.nextMode gamma (ι 1 ω) _ = 1
    simp [hl,FourThresholdPolicy.nextMode]

/-- The upper branch has the exact history middle, low, high, middle. -/
theorem upper_branch (hgb : gamma < beta) {ω : Ω} {s : ℝ≥0}
    (hs : exitTime X gamma beta ω = (s : WithTop ℝ≥0)) (hβ : X s ω = beta) :
    ι 1 ω = 0 ∧
    τ 2 ω = ThresholdHittingPolicy.hitAfterStopping X {a} (exitTime X gamma beta) ω ∧
    ι 2 ω = 2 ∧
    τ 3 ω = ThresholdHittingPolicy.hitAfterStopping X {z}
      (ThresholdHittingPolicy.hitAfterStopping X {a} (exitTime X gamma beta)) ω ∧
    ι 3 ω = 1 := by
  have ht : τ 1 ω = (s : WithTop ℝ≥0) := by rw [first_time]; exact hs
  have hl : ι 1 ω = 0 := by
    rw [FourThresholdPolicy.labels_succ,
      FourThresholdPolicy.nextLabel_of_finite gamma a z beta (ι 0) (S := τ 0) ht]
    simp [FourThresholdPolicy.labels_zero,FourThresholdPolicy.nextMode,hβ,not_le.mpr hgb]
  have ht2 : τ 2 ω = ThresholdHittingPolicy.hitAfterStopping X {a} (exitTime X gamma beta) ω := by
    change ThresholdHittingPolicy.hitAfterStopping X
      (FourThresholdPolicy.exitSet gamma a z beta (ι 1 ω)) (τ 1) ω = _
    rw [hl,FourThresholdCyclePath.exitSet_zero,first_time]
  have hl2 : ι 2 ω = 2 := by
    change FourThresholdPolicy.nextMode gamma (ι 1 ω) _ = 2
    simp [hl,FourThresholdPolicy.nextMode]
  refine ⟨hl,ht2,hl2,?_,?_⟩
  · change ThresholdHittingPolicy.hitAfterStopping X
      (FourThresholdPolicy.exitSet gamma a z beta (ι 2 ω)) (τ 2) ω = _
    rw [hl2,FourThresholdCyclePath.exitSet_two]
    exact ThresholdCycleShift.hitAfterStopping_congr (fun _ => rfl) {z} ht2
  · change FourThresholdPolicy.nextMode gamma (ι 2 ω) _ = 1
    simp [hl2,FourThresholdPolicy.nextMode]

/-- Actual finite-count semantics under the relaxed ordering. -/
theorem time_le_iff_le_count (L₀ : Ω → Fin 3)
    (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (t : ℝ≥0) (ω : Ω) (n : ℕ) :
    FourThresholdPolicy.times X gamma a z beta L₀ n ω ≤ (t : WithTop ℝ≥0) ↔
      n ≤ SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta L₀) t ω := by
  have hm : Monotone (fun n => FourThresholdPolicy.times X gamma a z beta L₀ (n+1) ω) :=
    fun _ _ h => FourThresholdPolicy.times_mono gamma a z beta L₀ ω (Nat.add_le_add_right h 1)
  have hn := RelaxedFourThresholdPolicy.noAccumulation gamma a z beta L₀ hgz haz hzb hX ω
  by_cases h0 : n=0
  · subst n
    simp only [FourThresholdPolicy.times_zero,WithTop.coe_le_coe,zero_le]
  · have hp : 1≤n := by omega
    have he := Set.ext_iff.mp (SwitchingCount.indices_eq_Ioc hm hn t) n
    change (1≤n ∧ _≤_) ↔ (0<n ∧ n≤_) at he
    simpa only [hp,Nat.pos_of_ne_zero h0,true_and] using he

theorem count_at_intervention (L₀ : Ω → Fin 3)
    (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {ω : Ω} {s : ℝ≥0}
    (hs : FourThresholdPolicy.times X gamma a z beta L₀ (n+1) ω = (s : WithTop ℝ≥0)) :
    SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta L₀) s ω = n+1 := by
  have hnext : (s : WithTop ℝ≥0) < FourThresholdPolicy.times X gamma a z beta L₀ (n+2) ω := by
    have hle : (s : WithTop ℝ≥0) ≤ FourThresholdPolicy.times X gamma a z beta L₀ (n+2) ω := by
      rw [←hs]
      exact FourThresholdPolicy.times_mono gamma a z beta L₀ ω (by omega)
    apply lt_of_le_of_ne hle
    intro he
    exact RelaxedFourThresholdPolicy.consecutive_switch_states_ne gamma a z beta L₀
      hgz haz hzb hX hs he.symm rfl
  have hiff := time_le_iff_le_count gamma a z beta L₀ hgz haz hzb hX s ω
  have hlo := (hiff (n+1)).mp hs.le
  have hhi : ¬n+2≤SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta L₀) s ω :=
    fun h => not_le.mpr hnext ((hiff (n+2)).mpr h)
  omega

theorem process_between (L₀ : Ω → Fin 3)
    (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {n : ℕ} {t : ℝ≥0}
    (hl : FourThresholdPolicy.times X gamma a z beta L₀ n ω ≤ (t : WithTop ℝ≥0))
    (hr : (t : WithTop ℝ≥0) < FourThresholdPolicy.times X gamma a z beta L₀ (n+1) ω) :
    FourThresholdPolicy.process X gamma a z beta L₀ t ω =
      FourThresholdPolicy.labels X gamma a z beta L₀ n ω := by
  have hlo := (time_le_iff_le_count gamma a z beta L₀ hgz haz hzb hX t ω n).mp hl
  have hhi : ¬n+1≤SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta L₀) t ω :=
    fun h => not_lt_of_ge ((time_le_iff_le_count gamma a z beta L₀ hgz haz hzb hX t ω (n+1)).mpr h) hr
  have hc : SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta L₀) t ω = n := by omega
  change FourThresholdPolicy.labels X gamma a z beta L₀
    (SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta L₀) t ω) ω = _
  rw [hc]

/-- Lower-exit return is an actual two-switch cycle, including its last entry. -/
theorem lower_cycle_count
    (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {s R : ℝ≥0}
    (hs : exitTime X gamma beta ω = (s : WithTop ℝ≥0)) (hγ : X s ω = gamma)
    (hR : ThresholdHittingPolicy.hitAfterStopping X {z} (exitTime X gamma beta) ω =
      (R : WithTop ℝ≥0)) :
    τ 2 ω = (R : WithTop ℝ≥0) ∧ ι 2 ω = 1 ∧ SwitchingCount.count τ R ω = 2 := by
  have h := lower_branch gamma a z beta hs hγ
  exact ⟨h.2.1.trans hR,h.2.2,count_at_intervention gamma a z beta (fun _ => 1)
    hgz haz hzb hX (h.2.1.trans hR)⟩

/-- Upper-exit return is an actual three-switch cycle. -/
theorem upper_cycle_count
    (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {s R : ℝ≥0}
    (hs : exitTime X gamma beta ω = (s : WithTop ℝ≥0)) (hβ : X s ω = beta)
    (hR : ThresholdHittingPolicy.hitAfterStopping X {z}
      (ThresholdHittingPolicy.hitAfterStopping X {a} (exitTime X gamma beta)) ω =
      (R : WithTop ℝ≥0)) :
    τ 3 ω = (R : WithTop ℝ≥0) ∧ ι 3 ω = 1 ∧ SwitchingCount.count τ R ω = 3 := by
  have h := upper_branch gamma a z beta (hgz.trans hzb) hs hβ
  exact ⟨h.2.2.2.1.trans hR,h.2.2.2.2,count_at_intervention gamma a z beta (fun _ => 1)
    hgz haz hzb hX (h.2.2.2.1.trans hR)⟩

omit gamma a z beta in
/-- The entrance zero is never selected as an attained exit on positive paths. -/
theorem zero_exit_state (beta : ℝ) (hX : ∀ ω, Continuous (fun t => X t ω))
    (hpositive : ∀ t ω, 0 < X t ω) {ω : Ω} {s : ℝ≥0}
    (hs : exitTime X 0 beta ω = (s : WithTop ℝ≥0)) : X s ω = beta := by
  have hm := ThresholdHittingPolicy.finite_hitAfterStopping_mem
    (isClosed_singleton.union isClosed_singleton) hX hs
  rcases (show X s ω = 0 ∨ X s ω = beta by simpa only [mem_union,mem_insert_iff,mem_singleton_iff] using hm) with h0 | hb
  · exact False.elim ((hpositive s ω).ne' h0)
  · exact hb



/-- Holding labels are those of the actual counted history, on each half-open
holding interval. -/
theorem lower_holding
    (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {s t : ℝ≥0}
    (hs : exitTime X gamma beta ω = (s : WithTop ℝ≥0)) (hγ : X s ω = gamma)
    (hst : s≤t)
    (ht : (t : WithTop ℝ≥0) < ThresholdHittingPolicy.hitAfterStopping X {z}
      (exitTime X gamma beta) ω) :
    FourThresholdPolicy.process X gamma a z beta (fun _ => 1) t ω = 2 := by
  have hb := lower_branch gamma a z beta hs hγ
  have hp := process_between gamma a z beta (fun _ => 1) hgz haz hzb hX (n := 1)
    (by rw [first_time,hs]; exact WithTop.coe_le_coe.mpr hst) (hb.2.1 ▸ ht)
  exact hp.trans hb.1

omit gamma a z beta in
/-- Reflection changes a singleton target by the same sign, even at infinity. -/
theorem hit_neg_singleton (b : ℝ) (S : Ω → WithTop ℝ≥0) (ω : Ω) :
    ThresholdHittingPolicy.hitAfterStopping (fun t ω => -X t ω) {-b} S ω =
      ThresholdHittingPolicy.hitAfterStopping X {b} S ω := by
  unfold ThresholdHittingPolicy.hitAfterStopping
  split_ifs
  · rfl
  · have he : (∃ j, (S ω).untopD 0 ≤ j ∧ -X j ω ∈ ({-b} : Set ℝ)) =
        (∃ j, (S ω).untopD 0 ≤ j ∧ X j ω ∈ ({b} : Set ℝ)) := by
      simp only [mem_singleton_iff,neg_inj]
    unfold hittingAfter
    rw [he]
    split_ifs
    · congr 2
      ext j
      simp only [mem_ofPred_eq,mem_singleton_iff,neg_inj]
    · rfl

omit gamma a z beta in
theorem hit_neg_pair (gamma beta : ℝ) (S : Ω → WithTop ℝ≥0) (ω : Ω) :
    ThresholdHittingPolicy.hitAfterStopping (fun t ω => -X t ω) {-beta,-gamma} S ω =
      ThresholdHittingPolicy.hitAfterStopping X {gamma,beta} S ω := by
  unfold ThresholdHittingPolicy.hitAfterStopping
  split_ifs
  · rfl
  · have he : (∃ j, (S ω).untopD 0 ≤ j ∧ -X j ω ∈ ({-beta,-gamma} : Set ℝ)) =
        (∃ j, (S ω).untopD 0 ≤ j ∧ X j ω ∈ ({gamma,beta} : Set ℝ)) := by
      simp only [mem_insert_iff,mem_singleton_iff,neg_inj,or_comm]
    unfold hittingAfter
    rw [he]
    split_ifs
    · congr 2
      ext j
      simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff,neg_inj,or_comm]
    · rfl

/-- Literal mirror history: the exact reflected state recursion used by
`RelaxedFourThresholdPolicy.mirrorPolicy`, at a middle-label cycle entry. -/
def mirrorTimes (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ) : ℕ → Ω → WithTop ℝ≥0 :=
  FourThresholdPolicy.times (fun t ω => -X t ω) (-beta) (-b) (-z) (-gamma) (fun _ => 1)

def mirrorLabels (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ) (n : ℕ) (ω : Ω) : Fin 3 :=
  RelaxedFourThresholdPolicy.swapMode
    (FourThresholdPolicy.labels (fun t ω => -X t ω) (-beta) (-b) (-z) (-gamma) (fun _ => 1) n ω)

omit a in
@[simp] theorem mirror_first_time (b : ℝ) : mirrorTimes X gamma z b beta 1 = exitTime X gamma beta := by
  funext ω
  rw [mirrorTimes,first_time]
  exact hit_neg_pair gamma beta _ ω

omit a in
/-- Mirror lower exit has three switches and visits b before returning to z. -/
theorem mirror_lower_branch (b : ℝ) (hgb : gamma < beta) {ω : Ω} {s : ℝ≥0}
    (hs : exitTime X gamma beta ω = (s : WithTop ℝ≥0)) (hγ : X s ω = gamma) :
    mirrorLabels X gamma z b beta 1 ω = 2 ∧
    mirrorTimes X gamma z b beta 2 ω =
      ThresholdHittingPolicy.hitAfterStopping X {b} (exitTime X gamma beta) ω ∧
    mirrorLabels X gamma z b beta 2 ω = 0 ∧
    mirrorTimes X gamma z b beta 3 ω = ThresholdHittingPolicy.hitAfterStopping X {z}
      (ThresholdHittingPolicy.hitAfterStopping X {b} (exitTime X gamma beta)) ω ∧
    mirrorLabels X gamma z b beta 3 ω = 1 := by
  have he : exitTime (fun t ω => -X t ω) (-beta) (-gamma) = exitTime X gamma beta := by
    funext v
    exact hit_neg_pair gamma beta _ v
  have h := upper_branch (X := fun t ω => -X t ω) (-beta) (-b) (-z) (-gamma)
    (neg_lt_neg hgb) (by rw [he]; exact hs) (congrArg Neg.neg hγ)
  have h2 := h.2.1
  have h3 := h.2.2.2.1
  rw [he,hit_neg_singleton] at h2
  rw [he] at h3
  have hinner : ThresholdHittingPolicy.hitAfterStopping (fun t ω => -X t ω) {-b}
      (exitTime X gamma beta) = ThresholdHittingPolicy.hitAfterStopping X {b} (exitTime X gamma beta) := by
    funext v
    exact hit_neg_singleton b _ v
  rw [hinner,hit_neg_singleton] at h3
  refine ⟨?_,h2,?_,h3,?_⟩
  · simp only [mirrorLabels,h.1,RelaxedFourThresholdPolicy.swapMode_zero]
  · simp only [mirrorLabels,h.2.2.1,RelaxedFourThresholdPolicy.swapMode_two]
  · simp only [mirrorLabels,h.2.2.2.2,RelaxedFourThresholdPolicy.swapMode_one]

omit a in
/-- Mirror upper exit returns directly to z in two switches. -/
theorem mirror_upper_branch (b : ℝ) {ω : Ω} {s : ℝ≥0}
    (hs : exitTime X gamma beta ω = (s : WithTop ℝ≥0)) (hβ : X s ω = beta) :
    mirrorLabels X gamma z b beta 1 ω = 0 ∧
    mirrorTimes X gamma z b beta 2 ω =
      ThresholdHittingPolicy.hitAfterStopping X {z} (exitTime X gamma beta) ω ∧
    mirrorLabels X gamma z b beta 2 ω = 1 := by
  have he : exitTime (fun t ω => -X t ω) (-beta) (-gamma) = exitTime X gamma beta := by
    funext v
    exact hit_neg_pair gamma beta _ v
  have h := lower_branch (X := fun t ω => -X t ω) (-beta) (-b) (-z) (-gamma)
    (by rw [he]; exact hs) (congrArg Neg.neg hβ)
  have h2 := h.2.1
  rw [he,hit_neg_singleton] at h2
  refine ⟨?_,h2,?_⟩
  · simp only [mirrorLabels,h.1,RelaxedFourThresholdPolicy.swapMode_two]
  · simp only [mirrorLabels,h.2.2,RelaxedFourThresholdPolicy.swapMode_one]

omit a in
theorem mirror_lower_cycle_count (b : ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {s R : ℝ≥0}
    (hs : exitTime X gamma beta ω = (s : WithTop ℝ≥0)) (hγ : X s ω = gamma)
    (hR : ThresholdHittingPolicy.hitAfterStopping X {z}
      (ThresholdHittingPolicy.hitAfterStopping X {b} (exitTime X gamma beta)) ω = (R : WithTop ℝ≥0)) :
    mirrorTimes X gamma z b beta 3 ω = (R : WithTop ℝ≥0) ∧
    mirrorLabels X gamma z b beta 3 ω = 1 ∧
    SwitchingCount.count (mirrorTimes X gamma z b beta) R ω = 3 := by
  have h := mirror_lower_branch gamma z beta b (hgz.trans hzbeta) hs hγ
  refine ⟨h.2.2.2.1.trans hR,h.2.2.2.2,?_⟩
  exact count_at_intervention (-beta) (-b) (-z) (-gamma) (fun _ => 1)
    (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz) (fun ω => (hX ω).neg)
    (h.2.2.2.1.trans hR)

omit a in
theorem mirror_upper_cycle_count (b : ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {s R : ℝ≥0}
    (hs : exitTime X gamma beta ω = (s : WithTop ℝ≥0)) (hβ : X s ω = beta)
    (hR : ThresholdHittingPolicy.hitAfterStopping X {z} (exitTime X gamma beta) ω = (R : WithTop ℝ≥0)) :
    mirrorTimes X gamma z b beta 2 ω = (R : WithTop ℝ≥0) ∧
    mirrorLabels X gamma z b beta 2 ω = 1 ∧
    SwitchingCount.count (mirrorTimes X gamma z b beta) R ω = 2 := by
  have h := mirror_upper_branch gamma z beta b hs hβ
  refine ⟨h.2.1.trans hR,h.2.2,?_⟩
  exact count_at_intervention (-beta) (-b) (-z) (-gamma) (fun _ => 1)
    (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz) (fun ω => (hX ω).neg)
    (h.2.1.trans hR)

end ItoPort.RelaxedFourThresholdCyclePath
