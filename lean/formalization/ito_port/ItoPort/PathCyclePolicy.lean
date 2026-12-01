import ItoPort.PathCyclePoisson
import ItoPort.HysteresisPolicy
import ItoPort.SwitchingTelescoping
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Actual sequential hitting policy for an ordered improving cycle

The phase index is minus the intervention count modulo `k+1`: the cycle is
`0 → k → k-1 → ... → 1 → 0`, exactly the convention of `PathCyclePoisson`.
Every intervention time is an actual sequential singleton hitting time.
Separated consecutive targets imply pathwise local finiteness without any
recurrence, finite-hitting or expected-cycle hypothesis.

The cycle may start at any deterministic rotation. For an initial state `x`,
the explicit rotation starts at phase zero if `entry ≤ x`, and at phase `k`
otherwise. A first intervention at zero is retained. The actual post-switch
phase is adapted and càdlàg and stays on its strictly occupied side. Every
counted bias jump equals its switching cost, including finite index truncations.
No expected count or stochastic verification identity is asserted, and changing
an externally specified initial label into the chosen phase is a separate finite
initialization problem.
-/

noncomputable section
namespace ItoPort.PathCyclePolicy

open MeasureTheory Set Filter Switching.PathCycleOccupation
open scoped NNReal Topology Fin.NatCast

variable {k : ℕ} {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- Reverse cyclic phase, including the pre-intervention phase zero. -/
def phase (k n : ℕ) : Fin (k + 1) := -(n : Fin (k + 1))

@[simp] theorem phase_zero (k : ℕ) : phase k 0 = 0 := by simp [phase]

theorem destination_eq_sub_one (i : Fin (k + 1)) : destination i = i - 1 := by
  apply Fin.ext
  rw [Fin.coe_sub_one]
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] theorem phase_succ (k n : ℕ) :
    phase k (n + 1) = destination (phase k n) := by
  simp [phase, destination_eq_sub_one, sub_eq_add_neg, add_comm]

/-- The phase depends only on the actual count modulo the cycle length. -/
theorem phase_mod (k n : ℕ) : phase k (n % (k + 1)) = phase k n := by
  apply congrArg Neg.neg
  apply Fin.ext
  simp

theorem phase_periodic (k n : ℕ) : phase k (n + (k + 1)) = phase k n := by
  simp [phase]

theorem phase_succ_ne (hk : 0 < k) (n : ℕ) : phase k (n + 1) ≠ phase k n := by
  rw [phase_succ]
  exact (destination_ne hk _).symm

/-- Outgoing threshold of the current phase. -/
def target (entry : ℝ) (crossing : Fin k → ℝ) (n : ℕ) : ℝ :=
  switchPoint entry crossing (phase k n)

theorem target_periodic (entry : ℝ) (crossing : Fin k → ℝ) (n : ℕ) :
    target entry crossing (n + (k + 1)) = target entry crossing n := by
  simp only [target, phase_periodic]

/-- Actual recursive hitting times, with index zero anchored at time zero. -/
def times (X : ℝ≥0 → Ω → ℝ) (entry : ℝ) (crossing : Fin k → ℝ) :
    ℕ → Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.times X (target entry crossing)

/-- Actual post-intervention phase at a finite horizon. -/
def process (X : ℝ≥0 → Ω → ℝ) (entry : ℝ) (crossing : Fin k → ℝ) :
    ℝ≥0 → Ω → Fin (k + 1) :=
  SwitchingLabel.process (times X entry crossing) (fun n _ => phase k n)

/-- The occupied open side of each outgoing threshold. Positivity of the state
is separate, and is supplied explicitly when the CIR generator is used. -/
def occupied (entry : ℝ) (crossing : Fin k → ℝ) (i : Fin (k + 1)) (x : ℝ) : Prop :=
  if i = 0 then entry < x else x < switchPoint entry crossing i

@[simp] theorem occupied_zero (entry x : ℝ) (crossing : Fin k → ℝ) :
    occupied entry crossing 0 x ↔ entry < x := by simp [occupied]

@[simp] theorem occupied_succ (entry x : ℝ) (crossing : Fin k → ℝ) (i : Fin k) :
    occupied entry crossing i.succ x ↔ x < crossing i := by simp [occupied]

/-- Every upward leg starts strictly below its outgoing threshold. -/
theorem boundary_succ_lt (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (i : Fin k) : boundary entry crossing i.succ < crossing i := by
  by_cases hi : i.val + 1 < k
  · let j : Fin k := ⟨i.val + 1, hi⟩
    have he : i.succ = j.castSucc := Fin.ext rfl
    rw [he, boundary_castSucc]
    exact hcross i j rfl
  · have he : i.succ = Fin.last k := Fin.ext (by simp; omega)
    rw [he, boundary_last]
    exact hentry i

theorem boundary_occupied (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (i : Fin (k + 1)) : occupied entry crossing i (boundary entry crossing i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [occupied_zero, boundary_zero hk] using hentry ⟨0, hk⟩
  · simpa only [occupied_succ] using boundary_succ_lt entry crossing hentry hcross j

theorem switchPoint_ne_boundary (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (i : Fin (k + 1)) : switchPoint entry crossing i ≠ boundary entry crossing i := by
  have hb := boundary_occupied hk entry crossing hentry hcross i
  refine Fin.cases ?_ (fun j => ?_) i hb
  · simpa only [occupied_zero, switchPoint_zero] using (fun h : entry < boundary entry crossing 0 => h.ne)
  · intro h
    exact (occupied_succ entry _ crossing j |>.mp h).ne.symm

/-- Finiteness of the cycle turns its strict leg separations into one positive
uniform gap, including the wrap-around transition. -/
theorem exists_target_gap (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ |target entry crossing (n + 1) - target entry crossing n| := by
  classical
  let d (i : Fin (k + 1)) :=
    |switchPoint entry crossing (destination i) - switchPoint entry crossing i|
  have hd (i : Fin (k + 1)) : 0 < d i := by
    dsimp [d]
    rw [abs_pos, sub_ne_zero, switchPoint_eq_boundary_destination entry crossing i]
    exact switchPoint_ne_boundary hk entry crossing hentry hcross _
  let s := Finset.univ.image d
  have hs : s.Nonempty := ⟨d 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  refine ⟨s.min' hs, ?_, fun n => ?_⟩
  · apply (Finset.lt_min'_iff _ _).mpr
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hd i
  · simp only [target, phase_succ]
    change s.min' hs ≤ d (phase k n)
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨phase k n, Finset.mem_univ _, rfl⟩)

@[simp] theorem times_zero (entry : ℝ) (crossing : Fin k → ℝ) (ω : Ω) :
    times X entry crossing 0 ω = (0 : ℝ≥0) := rfl

theorem times_mono (entry : ℝ) (crossing : Fin k → ℝ) (ω : Ω) :
    Monotone (fun n => times X entry crossing n ω) :=
  ThresholdHittingPolicy.times_mono _ ω

theorem noAccumulation (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    SwitchingCount.NoAccumulation (times X entry crossing) ω := by
  obtain ⟨δ, hδ, hgap⟩ := exists_target_gap hk entry crossing hentry hcross
  exact ThresholdHittingPolicy.times_noAccumulation _ hcont hδ hgap ω

theorem finite_indices (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) (T : ℝ≥0) :
    (SwitchingCount.indices (times X entry crossing) T ω).Finite :=
  SwitchingCount.finite_indices (noAccumulation hk entry crossing hentry hcross hcont ω) T

theorem state_at_switch (entry : ℝ) (crossing : Fin k → ℝ)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X entry crossing (n + 1) ω = (t : WithTop ℝ≥0)) :
    X t ω = switchPoint entry crossing (phase k n) :=
  ThresholdHittingPolicy.finite_times_succ_eq_target _ hcont ht

theorem state_at_switch_post_phase (entry : ℝ) (crossing : Fin k → ℝ)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X entry crossing (n + 1) ω = (t : WithTop ℝ≥0)) :
    X t ω = boundary entry crossing (phase k (n + 1)) := by
  rw [state_at_switch entry crossing hcont ht, phase_succ]
  exact switchPoint_eq_boundary_destination _ _ _

theorem first_switch_zero (entry : ℝ) (crossing : Fin k → ℝ) {ω : Ω}
    (hx : X 0 ω = entry) : times X entry crossing 1 ω = (0 : ℝ≥0) := by
  apply ThresholdHittingPolicy.times_one_eq_zero_of_initial
  simpa only [target, phase_zero, switchPoint_zero] using hx

theorem times_eq_top_of_le (entry : ℝ) (crossing : Fin k → ℝ)
    {n m : ℕ} {ω : Ω} (hn : times X entry crossing n ω = ⊤) (hnm : n ≤ m) :
    times X entry crossing m ω = ⊤ :=
  ThresholdHittingPolicy.timesFrom_eq_top_of_le _ _ hn hnm

/-- Rotation of the same deterministic periodic target sequence. -/
def targetOffset (entry : ℝ) (crossing : Fin k → ℝ) (offset n : ℕ) : ℝ :=
  target entry crossing (n + offset)

def timesOffset (X : ℝ≥0 → Ω → ℝ) (entry : ℝ) (crossing : Fin k → ℝ)
    (offset : ℕ) : ℕ → Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.times X (targetOffset entry crossing offset)

def processOffset (X : ℝ≥0 → Ω → ℝ) (entry : ℝ) (crossing : Fin k → ℝ)
    (offset : ℕ) : ℝ≥0 → Ω → Fin (k + 1) :=
  SwitchingLabel.process (timesOffset X entry crossing offset) (fun n _ => phase k (n + offset))

@[simp] theorem timesOffset_zero (entry : ℝ) (crossing : Fin k → ℝ) :
    timesOffset X entry crossing 0 = times X entry crossing := rfl

@[simp] theorem processOffset_zero (entry : ℝ) (crossing : Fin k → ℝ) :
    processOffset X entry crossing 0 = process X entry crossing := rfl

@[simp] theorem timesOffset_index_zero (entry : ℝ) (crossing : Fin k → ℝ)
    (offset : ℕ) (ω : Ω) : timesOffset X entry crossing offset 0 ω = (0 : ℝ≥0) := rfl

theorem timesOffset_mono (entry : ℝ) (crossing : Fin k → ℝ) (offset : ℕ) (ω : Ω) :
    Monotone (fun n => timesOffset X entry crossing offset n ω) :=
  ThresholdHittingPolicy.times_mono _ ω

theorem noAccumulation_offset (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (offset : ℕ) (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    SwitchingCount.NoAccumulation (timesOffset X entry crossing offset) ω := by
  obtain ⟨δ, hδ, hgap⟩ := exists_target_gap hk entry crossing hentry hcross
  apply ThresholdHittingPolicy.times_noAccumulation _ hcont hδ
  intro n
  simpa only [targetOffset, Nat.add_right_comm n 1 offset] using hgap (n + offset)

theorem finite_indices_offset (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (offset : ℕ) (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) (T : ℝ≥0) :
    (SwitchingCount.indices (timesOffset X entry crossing offset) T ω).Finite :=
  SwitchingCount.finite_indices
    (noAccumulation_offset hk entry crossing hentry hcross offset hcont ω) T

theorem state_at_switch_offset (entry : ℝ) (crossing : Fin k → ℝ) (offset : ℕ)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : timesOffset X entry crossing offset (n + 1) ω = (t : WithTop ℝ≥0)) :
    X t ω = switchPoint entry crossing (phase k (n + offset)) :=
  ThresholdHittingPolicy.finite_times_succ_eq_target _ hcont ht

theorem state_at_switch_post_phase_offset (entry : ℝ) (crossing : Fin k → ℝ)
    (offset : ℕ) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : timesOffset X entry crossing offset (n + 1) ω = (t : WithTop ℝ≥0)) :
    X t ω = boundary entry crossing (phase k (n + 1 + offset)) := by
  rw [state_at_switch_offset entry crossing offset hcont ht,
    Nat.add_right_comm n 1 offset, phase_succ]
  exact switchPoint_eq_boundary_destination _ _ _

/-- Every finite positive-index switch is followed by a strictly later switch,
although the first switch may itself occur at zero. -/
theorem next_switch_gt_offset (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (offset : ℕ) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : timesOffset X entry crossing offset (n + 1) ω = (t : WithTop ℝ≥0)) :
    (t : WithTop ℝ≥0) < timesOffset X entry crossing offset (n + 2) ω := by
  apply lt_of_not_ge
  intro hle
  have heq : timesOffset X entry crossing offset (n + 2) ω = (t : WithTop ℝ≥0) := by
    apply le_antisymm hle
    rw [← ht]
    exact timesOffset_mono entry crossing offset ω (by omega)
  have hfirst := state_at_switch_post_phase_offset entry crossing offset hcont ht
  have hsecond := state_at_switch_offset entry crossing offset hcont heq
  exact switchPoint_ne_boundary hk entry crossing hentry hcross _ (hsecond.symm.trans hfirst)

theorem count_at_switch_offset (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (offset : ℕ) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : timesOffset X entry crossing offset (n + 1) ω = (t : WithTop ℝ≥0)) :
    SwitchingCount.count (timesOffset X entry crossing offset) t ω = n + 1 := by
  have hm : Monotone (fun j => timesOffset X entry crossing offset (j + 1) ω) :=
    fun _ _ h => timesOffset_mono entry crossing offset ω (Nat.add_le_add_right h 1)
  have hno := noAccumulation_offset hk entry crossing hentry hcross offset hcont ω
  have hnmem : n + 1 ∈ SwitchingCount.indices (timesOffset X entry crossing offset) t ω :=
    ⟨by omega, ht.le⟩
  rw [SwitchingCount.indices_eq_Ioc hm hno t] at hnmem
  have hupper : SwitchingCount.count (timesOffset X entry crossing offset) t ω ≤ n + 1 := by
    by_contra h
    have hnextmem : n + 2 ∈ SwitchingCount.indices (timesOffset X entry crossing offset) t ω := by
      rw [SwitchingCount.indices_eq_Ioc hm hno t]
      exact ⟨by omega, by omega⟩
    exact (not_lt_of_ge hnextmem.2)
      (next_switch_gt_offset hk entry crossing hentry hcross offset hcont ht)
  exact le_antisymm hupper hnmem.2

theorem process_at_switch_offset (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (offset : ℕ) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : timesOffset X entry crossing offset (n + 1) ω = (t : WithTop ℝ≥0)) :
    processOffset X entry crossing offset t ω = phase k (n + 1 + offset) := by
  change phase k (SwitchingCount.count (timesOffset X entry crossing offset) t ω + offset) = _
  rw [count_at_switch_offset hk entry crossing hentry hcross offset hcont ht]

/-- Weak initial side alignment permits an intervention at time zero. -/
def aligned (entry : ℝ) (crossing : Fin k → ℝ) (i : Fin (k + 1)) (x : ℝ) : Prop :=
  if i = 0 then entry ≤ x else x ≤ switchPoint entry crossing i

theorem occupied_aligned (entry : ℝ) (crossing : Fin k → ℝ)
    {i : Fin (k + 1)} {x : ℝ} (h : occupied entry crossing i x) :
    aligned entry crossing i x := by
  unfold occupied at h
  unfold aligned
  split_ifs at * <;> exact h.le

/-- The actual path stays strictly on the occupied side until its next hit.
The endpoint hit belongs to the next phase through the actual count. -/
theorem holding_region_offset (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (offset : ℕ) (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : aligned entry crossing (phase k offset) (X 0 ω)) (n : ℕ) (t : ℝ≥0)
    (hstart : timesOffset X entry crossing offset n ω ≤ (t : WithTop ℝ≥0))
    (hnext : (t : WithTop ℝ≥0) < timesOffset X entry crossing offset (n + 1) ω) :
    occupied entry crossing (phase k (n + offset)) (X t ω) := by
  have hfinite : timesOffset X entry crossing offset n ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hstart
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hat : a ≤ t := WithTop.coe_le_coe.mp (ha ▸ hstart)
  have halign : aligned entry crossing (phase k (n + offset)) (X a ω) := by
    cases n with
    | zero =>
      have ha0 : a = 0 := WithTop.coe_injective
        (ha.trans (timesOffset_index_zero entry crossing offset ω))
      simpa only [ha0, Nat.zero_add] using hinit
    | succ n =>
      rw [state_at_switch_post_phase_offset entry crossing offset hcont ha.symm]
      exact occupied_aligned entry crossing (boundary_occupied hk entry crossing hentry hcross _)
  have hh : timesOffset X entry crossing offset (n + 1) ω =
      hittingAfter X {targetOffset entry crossing offset n} a ω :=
    ThresholdHittingPolicy.hitAfterStopping_of_coe _ ha.symm
  rw [hh] at hnext
  have hne : X t ω ≠ targetOffset entry crossing offset n := by
    intro heq
    have hhit := hittingAfter_le_of_mem hat
      (show X t ω ∈ ({targetOffset entry crossing offset n} : Set ℝ) from heq)
    exact (not_lt_of_ge hhit) hnext
  unfold occupied aligned at *
  by_cases hp : phase k (n + offset) = 0
  · simp only [hp, ite_true] at halign ⊢
    have hh' : (t : WithTop ℝ≥0) < hittingAfter X {entry} a ω := by
      simpa only [targetOffset, target, hp, switchPoint_zero] using hnext
    have hne' : X t ω ≠ entry := by
      simpa only [targetOffset, target, hp, switchPoint_zero] using hne
    exact lt_of_le_of_ne (HysteresisPolicy.ge_before_hit (hcont ω) hat halign hh') hne'.symm
  · simp only [hp, ite_false] at halign ⊢
    exact lt_of_le_of_ne (HysteresisPolicy.le_before_hit (hcont ω) hat halign hnext) hne

/-- The actual finite count selects a valid occupied interval at every time. -/
theorem occupied_region_offset (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (offset : ℕ) (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : aligned entry crossing (phase k offset) (X 0 ω)) (t : ℝ≥0) :
    occupied entry crossing (processOffset X entry crossing offset t ω) (X t ω) := by
  have hm : Monotone (fun n => timesOffset X entry crossing offset (n + 1) ω) :=
    fun _ _ hnm => timesOffset_mono entry crossing offset ω (Nat.add_le_add_right hnm 1)
  have hn := noAccumulation_offset hk entry crossing hentry hcross offset hcont ω
  have hs : timesOffset X entry crossing offset
      (SwitchingCount.count (timesOffset X entry crossing offset) t ω) ω ≤ (t : WithTop ℝ≥0) := by
    by_cases hc : SwitchingCount.count (timesOffset X entry crossing offset) t ω = 0
    · rw [hc, timesOffset_index_zero]
      exact WithTop.coe_le_coe.mpr bot_le
    · have hmem : SwitchingCount.count (timesOffset X entry crossing offset) t ω ∈
          SwitchingCount.indices (timesOffset X entry crossing offset) t ω := by
        rw [SwitchingCount.indices_eq_Ioc hm hn t]
        exact ⟨by omega, le_rfl⟩
      exact hmem.2
  exact holding_region_offset hk entry crossing hentry hcross offset hcont hinit _ t hs
    (SwitchingLabel.next_time_gt hm hn t)

section Measurability
variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem isStoppingTime_offset (entry : ℝ) (crossing : Fin k → ℝ) (offset : ℕ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) (n : ℕ) :
    IsStoppingTime 𝓕 (timesOffset X entry crossing offset n) :=
  ThresholdHittingPolicy.times_isStoppingTime _ hX hcont n

theorem label_measurable_at_offset (entry : ℝ) (crossing : Fin k → ℝ) (offset : ℕ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) (n : ℕ) :
    Measurable[(isStoppingTime_offset entry crossing offset hX hcont n).measurableSpace]
      (fun _ : Ω => phase k (n + offset)) := measurable_const

theorem measurable_count_offset (entry : ℝ) (crossing : Fin k → ℝ) (offset : ℕ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) :
    Measurable (SwitchingCount.count (timesOffset X entry crossing offset) T) :=
  SwitchingCount.measurable_count_of_stoppingTime _ 𝓕
    (fun n _ => isStoppingTime_offset entry crossing offset hX hcont n) T

theorem measurable_uncurry_process_offset (entry : ℝ) (crossing : Fin k → ℝ) (offset : ℕ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) :
    Measurable (Function.uncurry (processOffset X entry crossing offset)) :=
  SwitchingLabel.measurable_uncurry_process _ _
    (fun n _ => (isStoppingTime_offset entry crossing offset hX hcont n).measurable')
    (fun _ => measurable_const)

theorem stronglyAdapted_process_offset (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (offset : ℕ) (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) :
    StronglyAdapted 𝓕 (processOffset X entry crossing offset) :=
  SwitchingLabel.stronglyAdapted_process _ _ 𝓕
    (fun n _ => isStoppingTime_offset entry crossing offset hX hcont n)
    measurable_const (fun _ _ => measurable_const)
    (fun ω _ _ hnm => timesOffset_mono entry crossing offset ω (Nat.add_le_add_right hnm 1))
    (noAccumulation_offset hk entry crossing hentry hcross offset hcont)

end Measurability

theorem process_cadlag_offset (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (offset : ℕ) (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    IsCadlag (fun t => processOffset X entry crossing offset t ω) :=
  SwitchingLabel.process_cadlag _
    (fun _ _ hnm => timesOffset_mono entry crossing offset ω (Nat.add_le_add_right hnm 1))
    (noAccumulation_offset hk entry crossing hentry hcross offset hcont ω)

/-- Phase `k` is reached by rotating the initial phase once. -/
@[simp] theorem phase_one (k : ℕ) : phase k 1 = Fin.last k := by
  simpa only [Nat.zero_add, phase_zero, destination_zero] using phase_succ k 0

/-- An initial state below entry starts directly in the last upward phase.
This does not assume an entrance hitting time or charge an unrepresented switch. -/
def initialOffset (entry x : ℝ) : ℕ := if entry ≤ x then 0 else 1

theorem initialOffset_phase (entry x : ℝ) :
    phase k (initialOffset entry x) = if entry ≤ x then 0 else Fin.last k := by
  unfold initialOffset
  split_ifs <;> simp

/-- Every real initial state is aligned after the explicit phase choice.
Positivity, when needed for CIR, remains an independent state hypothesis. -/
theorem initialOffset_aligned (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i) (x : ℝ) :
    aligned entry crossing (phase k (initialOffset entry x)) x := by
  by_cases hx : entry ≤ x
  · simp only [initialOffset, hx, ite_true, phase_zero, aligned]
  · have hp : (Fin.last k : Fin (k + 1)) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_last, Fin.val_zero] at hv
      omega
    have hside (i : Fin (k + 1)) : i ≠ 0 → x ≤ switchPoint entry crossing i := by
      refine Fin.cases ?_ (fun j _ => ?_) i
      · exact fun h => (h rfl).elim
      · exact (lt_of_not_ge hx).le.trans (hentry j).le
    simpa only [initialOffset, hx, ite_false, phase_one, aligned, hp] using hside (Fin.last k) hp

theorem occupied_region_initial (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {x : ℝ} {ω : Ω}
    (hinit : X 0 ω = x) (t : ℝ≥0) :
    occupied entry crossing (processOffset X entry crossing (initialOffset entry x) t ω)
      (X t ω) := by
  apply occupied_region_offset hk entry crossing hentry hcross _ hcont
  rw [hinit]
  exact initialOffset_aligned hk entry crossing hentry x

/-- The original zero-offset policy only needs the natural anchor alignment. -/
theorem occupied_region (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : entry ≤ X 0 ω) (t : ℝ≥0) :
    occupied entry crossing (process X entry crossing t ω) (X t ω) := by
  apply occupied_region_offset hk entry crossing hentry hcross 0 hcont
  simpa only [phase_zero, aligned, ite_true] using hinit

/-- Injective physical labels really change at each indexed cycle edge. -/
theorem level_succ_ne (hk : 0 < k) {Label : Type*}
    (level : Fin (k + 1) → Label) (hinj : Function.Injective level) (offset n : ℕ) :
    level (phase k (n + 1 + offset)) ≠ level (phase k (n + offset)) := by
  rw [Nat.add_right_comm n 1 offset]
  exact fun h => phase_succ_ne hk (n + offset) (hinj h)

/-- On the actually occupied open side, the genuine bias generator equals
its actual Green-objective deficit. -/
theorem generator_at_occupied (hk : 0 < k) {F entry x : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (eta cost : ℝ) (level : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) (hx : 0 < x) (hocc : occupied entry crossing i x) :
    Switching.GeneratorIdentity.generator F (PathCyclePoisson.bias hk F eta cost entry crossing level i) x =
      PathCyclePoisson.gain hk F eta cost entry crossing level -
        Switching.GeneratorIdentity.reward eta (level i) x := by
  refine Fin.cases ?_ (fun j => ?_) i hocc
  · intro h
    exact PathCyclePoisson.generator_bias_zero hk crossing hF he
      ((occupied_zero entry x crossing).mp h) eta cost level
  · intro h
    exact PathCyclePoisson.generator_bias_succ hk crossing hF j hx
      ((occupied_succ entry x crossing j).mp h) eta cost level

theorem generator_process_offset (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) (offset : ℕ)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : aligned entry crossing (phase k offset) (X 0 ω))
    (t : ℝ≥0) (hx : 0 < X t ω) :
    Switching.GeneratorIdentity.generator F
        (PathCyclePoisson.bias hk F eta cost entry crossing level
          (processOffset X entry crossing offset t ω)) (X t ω) =
      PathCyclePoisson.gain hk F eta cost entry crossing level -
        Switching.GeneratorIdentity.reward eta (level (processOffset X entry crossing offset t ω))
          (X t ω) :=
  generator_at_occupied hk crossing hF he eta cost level _ hx
    (occupied_region_offset hk entry crossing hentry hcross offset hcont hinit t)

/-- Same-time bias difference at every actual finite hit; no cycle-duration
or expected-return identity is assumed. -/
theorem bias_jump_at_switch_offset (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) (offset : ℕ)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : timesOffset X entry crossing offset (n + 1) ω = (t : WithTop ℝ≥0)) :
    PathCyclePoisson.bias hk F eta cost entry crossing level (phase k (n + 1 + offset)) (X t ω) -
      PathCyclePoisson.bias hk F eta cost entry crossing level (phase k (n + offset)) (X t ω) = cost := by
  rw [state_at_switch_offset entry crossing offset hcont ht,
    Nat.add_right_comm n 1 offset, phase_succ]
  exact PathCyclePoisson.bias_jump hk crossing hF he hentry hcross eta cost level _

/-- The actual telescoping switchJump, at a counted positive index, is exactly
one switching cost, including a first switch at time zero. -/
theorem switchJump_eq_cost_offset (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) (offset : ℕ)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {T : ℝ≥0} {ω : Ω}
    (hn : 1 ≤ n) (ht : timesOffset X entry crossing offset n ω ≤ (T : WithTop ℝ≥0)) :
    SwitchingTelescoping.switchJump (timesOffset X entry crossing offset)
      (fun j _ => phase k (j + offset)) X
      (PathCyclePoisson.bias hk F eta cost entry crossing level) n ω = cost := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hev := SwitchingTelescoping.coe_eventTime_of_le hn ht
  simpa only [SwitchingTelescoping.switchJump, Nat.succ_eq_add_one, Nat.add_sub_cancel] using
    bias_jump_at_switch_offset hk crossing hF he hentry hcross eta cost level offset hcont hev.symm

/-- Actual finite prefix calibration, suitable for index-truncated Itô
identities and subsequent count-integrability estimates. -/
theorem prefixJumpSum_eq_cost_offset (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) (offset : ℕ)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {m : ℕ} {T : ℝ≥0} {ω : Ω}
    (hm : m ≤ SwitchingCount.count (timesOffset X entry crossing offset) T ω) :
    SwitchingTelescoping.prefixJumpSum (timesOffset X entry crossing offset)
      (fun j _ => phase k (j + offset)) X
      (PathCyclePoisson.bias hk F eta cost entry crossing level) m ω = (m : ℝ) * cost := by
  have hmono : Monotone (fun j => timesOffset X entry crossing offset (j + 1) ω) :=
    fun _ _ h => timesOffset_mono entry crossing offset ω (Nat.add_le_add_right h 1)
  have hno := noAccumulation_offset hk entry crossing hentry hcross offset hcont ω
  unfold SwitchingTelescoping.prefixJumpSum
  have heq : ∀ n ∈ Finset.Ioc 0 m,
      SwitchingTelescoping.switchJump (timesOffset X entry crossing offset)
        (fun j _ => phase k (j + offset)) X
        (PathCyclePoisson.bias hk F eta cost entry crossing level) n ω = cost := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have hmem : n ∈ SwitchingCount.indices (timesOffset X entry crossing offset) T ω := by
      rw [SwitchingCount.indices_eq_Ioc hmono hno T]
      exact ⟨hn'.1, hn'.2.trans hm⟩
    exact switchJump_eq_cost_offset hk crossing hF he hentry hcross eta cost level offset hcont
      hmem.1 hmem.2
  rw [Finset.sum_congr rfl heq]
  simp

theorem truncatedJumpSum_eq_cost_offset (hk : 0 < k) {F entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) (offset : ℕ)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (m : ℕ) (T : ℝ≥0) (ω : Ω) :
    SwitchingTelescoping.truncatedJumpSum (timesOffset X entry crossing offset)
      (fun j _ => phase k (j + offset)) X
      (PathCyclePoisson.bias hk F eta cost entry crossing level) m T ω =
      (SwitchingCount.truncatedCount (timesOffset X entry crossing offset) m T ω : ℝ) * cost := by
  have hmono : Monotone (fun j => timesOffset X entry crossing offset (j + 1) ω) :=
    fun _ _ h => timesOffset_mono entry crossing offset ω (Nat.add_le_add_right h 1)
  have hno := noAccumulation_offset hk entry crossing hentry hcross offset hcont ω
  rw [SwitchingTelescoping.truncated_jumpSum_eq_prefix _ _ _ hmono hno,
    SwitchingCount.truncatedCount_eq_min hmono hno]
  exact prefixJumpSum_eq_cost_offset hk crossing hF he hentry hcross eta cost level offset hcont
    (min_le_left _ _)

end ItoPort.PathCyclePolicy
