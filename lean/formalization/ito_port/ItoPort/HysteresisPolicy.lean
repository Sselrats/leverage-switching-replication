import ItoPort.ThresholdHittingPolicy
import ItoPort.SwitchingLabel
import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual two-threshold hysteresis policies

`true` denotes the high label, whose next target is the upper threshold.
`false` denotes the low label, whose next target is the lower threshold.
Positive switch indices are the actual sequential hitting times, and the
post-switch label alternates at every index. The pre-intervention initial
label is specified separately from the label after possible switches at zero.

Continuity, adaptedness and `u < w` imply stopping times, local finiteness,
joint measurability, adaptedness and càdlàg label paths. The occupied-state
inequalities are derived from continuity and the intermediate value theorem.
No almost-sure finite hitting, recurrence or expected-count estimate is assumed.
An initial high label requires `X 0 ≤ w`, and an initial low label requires
`u ≤ X 0`; alignment outside those regions is not constructed in this module.
-/

noncomputable section

namespace ItoPort.HysteresisPolicy

open MeasureTheory Set Filter
open scoped NNReal Topology

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- Indexed labels, including the pre-intervention initial label at index zero. -/
def phase (initialHigh : Bool) : ℕ → Bool
  | 0 => initialHigh
  | n + 1 => !(phase initialHigh n)

@[simp] theorem phase_zero (initialHigh : Bool) : phase initialHigh 0 = initialHigh := rfl

@[simp] theorem phase_succ (initialHigh : Bool) (n : ℕ) :
    phase initialHigh (n + 1) = !(phase initialHigh n) := rfl

theorem phase_succ_ne (initialHigh : Bool) (n : ℕ) :
    phase initialHigh (n + 1) ≠ phase initialHigh n := by
  rw [phase_succ]
  cases phase initialHigh n <;> decide

/-- The next hit is at `w` in the high phase and at `u` in the low phase. -/
def target (u w : ℝ) (initialHigh : Bool) (n : ℕ) : ℝ :=
  if phase initialHigh n then w else u

/-- Actual recursive stopping times; index zero is zero and is not a switch. -/
def times (X : ℝ≥0 → Ω → ℝ) (u w : ℝ) (initialHigh : Bool) :
    ℕ → Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.times X (target u w initialHigh)

/-- The actual post-intervention label, including every switch at the horizon. -/
def process (X : ℝ≥0 → Ω → ℝ) (u w : ℝ) (initialHigh : Bool) :
    ℝ≥0 → Ω → Bool :=
  SwitchingLabel.process (times X u w initialHigh) (fun n _ => phase initialHigh n)

theorem target_separation {u w : ℝ} (huw : u < w) (initialHigh : Bool) (n : ℕ) :
    |target u w initialHigh (n + 1) - target u w initialHigh n| = w - u := by
  have hb (b : Bool) :
      |(if !b then w else u) - (if b then w else u)| = w - u := by
    cases b <;> simp [abs_of_nonneg (sub_nonneg.mpr huw.le),
      abs_of_nonpos (sub_nonpos.mpr huw.le)]
  exact hb (phase initialHigh n)

@[simp] theorem times_zero (u w : ℝ) (initialHigh : Bool) (ω : Ω) :
    times X u w initialHigh 0 ω = (0 : ℝ≥0) := rfl

theorem times_mono (u w : ℝ) (initialHigh : Bool) (ω : Ω) :
    Monotone (fun n => times X u w initialHigh n ω) :=
  ThresholdHittingPolicy.times_mono _ ω

theorem noAccumulation {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    SwitchingCount.NoAccumulation (times X u w initialHigh) ω :=
  ThresholdHittingPolicy.times_noAccumulation _ hcont (sub_pos.mpr huw)
    (fun n => (target_separation huw initialHigh n).ge) ω

theorem finite_indices {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) (T : ℝ≥0) :
    (SwitchingCount.indices (times X u w initialHigh) T ω).Finite :=
  SwitchingCount.finite_indices (noAccumulation huw initialHigh hcont ω) T

/-- Every finite positive-index switch occurs at its prescribed actual threshold. -/
theorem state_at_switch (u w : ℝ) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X u w initialHigh (n + 1) ω = (t : WithTop ℝ≥0)) :
    X t ω = target u w initialHigh n :=
  ThresholdHittingPolicy.finite_times_succ_eq_target _ hcont ht

/-- After any finite first or later switch, the next index is strictly later.
The first switch itself may still occur at zero. -/
theorem next_switch_gt {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X u w initialHigh (n + 1) ω = (t : WithTop ℝ≥0)) :
    (t : WithTop ℝ≥0) < times X u w initialHigh (n + 2) ω := by
  apply lt_of_not_ge
  intro hle
  have heq : times X u w initialHigh (n + 2) ω = (t : WithTop ℝ≥0) := by
    apply le_antisymm hle
    rw [← ht]
    exact times_mono u w initialHigh ω (by omega)
  have hfirst := state_at_switch u w initialHigh hcont ht
  have hsecond := state_at_switch u w initialHigh hcont heq
  have hzero : |target u w initialHigh (n + 1) - target u w initialHigh n| = 0 := by
    rw [← hfirst, ← hsecond, sub_self, abs_zero]
  rw [target_separation huw initialHigh n] at hzero
  linarith

/-- At a finite positive switch the actual count is exactly its index. -/
theorem count_at_switch {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X u w initialHigh (n + 1) ω = (t : WithTop ℝ≥0)) :
    SwitchingCount.count (times X u w initialHigh) t ω = n + 1 := by
  have hm : Monotone (fun k => times X u w initialHigh (k + 1) ω) :=
    fun _ _ h => times_mono u w initialHigh ω (Nat.add_le_add_right h 1)
  have hno := noAccumulation huw initialHigh hcont ω
  have hnmem : n + 1 ∈ SwitchingCount.indices (times X u w initialHigh) t ω :=
    ⟨by omega, ht.le⟩
  rw [SwitchingCount.indices_eq_Ioc hm hno t] at hnmem
  have hupper : SwitchingCount.count (times X u w initialHigh) t ω ≤ n + 1 := by
    by_contra h
    have hnextmem : n + 2 ∈ SwitchingCount.indices (times X u w initialHigh) t ω := by
      rw [SwitchingCount.indices_eq_Ioc hm hno t]
      exact ⟨by omega, by omega⟩
    exact (not_lt_of_ge hnextmem.2) (next_switch_gt huw initialHigh hcont ht)
  exact le_antisymm hupper hnmem.2

/-- Indexed alternation really is the actual post-switch label at the hitting time. -/
theorem process_at_switch {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X u w initialHigh (n + 1) ω = (t : WithTop ℝ≥0)) :
    process X u w initialHigh t ω = phase initialHigh (n + 1) := by
  change phase initialHigh (SwitchingCount.count (times X u w initialHigh) t ω) = _
  rw [count_at_switch huw initialHigh hcont ht]

/-- A switch into the high label is at `u`; a switch into the low label is at `w`. -/
theorem state_at_switch_post_phase {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X u w initialHigh (n + 1) ω = (t : WithTop ℝ≥0)) :
    X t ω = if process X u w initialHigh t ω then u else w := by
  rw [process_at_switch huw initialHigh hcont ht, state_at_switch u w initialHigh hcont ht,
    phase_succ]
  simp only [target]
  cases phase initialHigh n <;> simp

theorem times_eq_top_of_le (u w : ℝ) (initialHigh : Bool)
    {n m : ℕ} {ω : Ω} (hn : times X u w initialHigh n ω = ⊤) (hnm : n ≤ m) :
    times X u w initialHigh m ω = ⊤ :=
  ThresholdHittingPolicy.timesFrom_eq_top_of_le _ _ hn hnm

/-- A first switch at zero is retained when the initial state is its target. -/
theorem first_switch_zero (u w : ℝ) (initialHigh : Bool) {ω : Ω}
    (hx : X 0 ω = target u w initialHigh 0) :
    times X u w initialHigh 1 ω = (0 : ℝ≥0) :=
  ThresholdHittingPolicy.times_one_eq_zero_of_initial _ hx

section Measurability

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem isStoppingTime (u w : ℝ) (initialHigh : Bool)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) (n : ℕ) :
    IsStoppingTime 𝓕 (times X u w initialHigh n) :=
  ThresholdHittingPolicy.times_isStoppingTime _ hX hcont n

/-- Indexed labels are measurable even for each actual stopping-time sigma algebra. -/
theorem label_measurable_at (u w : ℝ) (initialHigh : Bool)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) (n : ℕ) :
    Measurable[(isStoppingTime u w initialHigh hX hcont n).measurableSpace]
      (fun _ : Ω => phase initialHigh n) :=
  measurable_const

theorem measurable_count (u w : ℝ) (initialHigh : Bool)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) :
    Measurable (SwitchingCount.count (times X u w initialHigh) T) :=
  SwitchingCount.measurable_count_of_stoppingTime _ 𝓕
    (fun n _ => isStoppingTime u w initialHigh hX hcont n) T

theorem measurable_uncurry_process (u w : ℝ) (initialHigh : Bool)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) :
    Measurable (Function.uncurry (process X u w initialHigh)) :=
  SwitchingLabel.measurable_uncurry_process _ _
    (fun n _ => (isStoppingTime u w initialHigh hX hcont n).measurable')
    (fun _ => measurable_const)

theorem stronglyAdapted_process {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) :
    StronglyAdapted 𝓕 (process X u w initialHigh) :=
  SwitchingLabel.stronglyAdapted_process _ _ 𝓕
    (fun n _ => isStoppingTime u w initialHigh hX hcont n)
    measurable_const (fun _ _ => measurable_const)
    (fun ω _ _ hnm => times_mono u w initialHigh ω (Nat.add_le_add_right hnm 1))
    (noAccumulation huw initialHigh hcont)

end Measurability

theorem process_cadlag {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    IsCadlag (fun t => process X u w initialHigh t ω) :=
  SwitchingLabel.process_cadlag _
    (fun _ _ hnm => times_mono u w initialHigh ω (Nat.add_le_add_right hnm 1))
    (noAccumulation huw initialHigh hcont ω)

/-- Starting below a target, a continuous path cannot cross above it before
the actual first hit. This is a deterministic intermediate-value argument. -/
theorem le_before_hit {a t : ℝ≥0} {z : ℝ} {ω : Ω}
    (hc : Continuous (fun s => X s ω)) (hat : a ≤ t) (ha : X a ω ≤ z)
    (hbefore : (t : WithTop ℝ≥0) < hittingAfter X {z} a ω) : X t ω ≤ z := by
  by_contra hn
  obtain ⟨s, hs, heq⟩ :=
    intermediate_value_Icc hat hc.continuousOn ⟨ha, (lt_of_not_ge hn).le⟩
  have hhit := hittingAfter_le_of_mem hs.1 (show X s ω ∈ ({z} : Set ℝ) from heq)
  exact (not_lt_of_ge (hhit.trans (WithTop.coe_le_coe.mpr hs.2))) hbefore

/-- The corresponding lower-side preservation for a target approached from above. -/
theorem ge_before_hit {a t : ℝ≥0} {z : ℝ} {ω : Ω}
    (hc : Continuous (fun s => X s ω)) (hat : a ≤ t) (ha : z ≤ X a ω)
    (hbefore : (t : WithTop ℝ≥0) < hittingAfter X {z} a ω) : z ≤ X t ω := by
  by_contra hn
  obtain ⟨s, hs, heq⟩ :=
    intermediate_value_Icc' hat hc.continuousOn ⟨(lt_of_not_ge hn).le, ha⟩
  have hhit := hittingAfter_le_of_mem hs.1 (show X s ω ∈ ({z} : Set ℝ) from heq)
  exact (not_lt_of_ge (hhit.trans (WithTop.coe_le_coe.mpr hs.2))) hbefore

/-- Correct state side throughout each actual holding interval. The initial
alignment is the only extra condition beyond continuity and separated thresholds. -/
theorem holding_region {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : if initialHigh then X 0 ω ≤ w else u ≤ X 0 ω)
    (n : ℕ) (t : ℝ≥0)
    (hstart : times X u w initialHigh n ω ≤ (t : WithTop ℝ≥0))
    (hnext : (t : WithTop ℝ≥0) < times X u w initialHigh (n + 1) ω) :
    if phase initialHigh n then X t ω ≤ w else u ≤ X t ω := by
  have hfinite : times X u w initialHigh n ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hstart
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hat : a ≤ t := WithTop.coe_le_coe.mp (ha ▸ hstart)
  have halign : if phase initialHigh n then X a ω ≤ w else u ≤ X a ω := by
    cases n with
    | zero =>
      have ha0 : a = 0 := WithTop.coe_injective (ha.trans (times_zero _ _ _ _))
      simpa only [ha0, phase_zero] using hinit
    | succ n =>
      have hx := state_at_switch u w initialHigh hcont ha.symm
      rw [hx, phase_succ]
      simp only [target]
      cases phase initialHigh n <;> simp [huw.le]
  have hh : times X u w initialHigh (n + 1) ω =
      hittingAfter X {target u w initialHigh n} a ω := by
    exact ThresholdHittingPolicy.hitAfterStopping_of_coe _ ha.symm
  rw [hh] at hnext
  cases hp : phase initialHigh n with
  | false =>
    simp only [hp, Bool.false_eq_true, ite_false] at halign ⊢
    apply ge_before_hit (hcont ω) hat halign
    simpa only [target, hp, Bool.false_eq_true, ite_false] using hnext
  | true =>
    simp only [hp, ite_true] at halign ⊢
    apply le_before_hit (hcont ω) hat halign
    simpa only [target, hp, ite_true] using hnext

/-- The actual count, rather than an assumed phase index, selects a holding
interval satisfying the state-side condition at every finite time. -/
theorem occupied_region {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : if initialHigh then X 0 ω ≤ w else u ≤ X 0 ω) (t : ℝ≥0) :
    if process X u w initialHigh t ω then X t ω ≤ w else u ≤ X t ω := by
  have hm : Monotone (fun n => times X u w initialHigh (n + 1) ω) :=
    fun _ _ hnm => times_mono u w initialHigh ω (Nat.add_le_add_right hnm 1)
  have hn := noAccumulation huw initialHigh hcont ω
  have hs : times X u w initialHigh
      (SwitchingCount.count (times X u w initialHigh) t ω) ω ≤ (t : WithTop ℝ≥0) := by
    by_cases hc : SwitchingCount.count (times X u w initialHigh) t ω = 0
    · rw [hc, times_zero]
      exact WithTop.coe_le_coe.mpr bot_le
    · have hmem : SwitchingCount.count (times X u w initialHigh) t ω ∈
          SwitchingCount.indices (times X u w initialHigh) t ω := by
        rw [SwitchingCount.indices_eq_Ioc hm hn t]
        exact ⟨by omega, le_rfl⟩
      exact hmem.2
  exact holding_region huw initialHigh hcont hinit _ t hs
    (SwitchingLabel.next_time_gt hm hn t)

theorem high_occupied_le {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : if initialHigh then X 0 ω ≤ w else u ≤ X 0 ω)
    {t : ℝ≥0} (hp : process X u w initialHigh t ω = true) : X t ω ≤ w := by
  simpa only [hp, ite_true] using occupied_region huw initialHigh hcont hinit t

theorem low_occupied_ge {u w : ℝ} (huw : u < w) (initialHigh : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : if initialHigh then X 0 ω ≤ w else u ≤ X 0 ω)
    {t : ℝ≥0} (hp : process X u w initialHigh t ω = false) : u ≤ X t ω := by
  simpa only [hp, Bool.false_eq_true, ite_false] using
    occupied_region huw initialHigh hcont hinit t

end ItoPort.HysteresisPolicy
