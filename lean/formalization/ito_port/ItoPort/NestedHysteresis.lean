import ItoPort.HysteresisPolicy

/-!
# Pathwise nesting of actual ordered hysteresis indicators

The two indicators are the existing recursive first-hit processes. Comparing
their current holding intervals proves nesting from strict lower-endpoint
and upper-endpoint order, allowing overlapping bands. No ordering of the
opposite endpoints, recurrence, or probabilistic premise is used.
-/

noncomputable section
namespace ItoPort.NestedHysteresis
open MeasureTheory Set
open scoped NNReal

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

private theorem current_start {u w : ℝ} (huw : u < w)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) (ω : Ω) :
    ∃ a : ℝ≥0, a ≤ T ∧ HysteresisPolicy.times X u w true
      (SwitchingCount.count (HysteresisPolicy.times X u w true) T ω) ω =
        (a : WithTop ℝ≥0) := by
  let n := SwitchingCount.count (HysteresisPolicy.times X u w true) T ω
  have hm : Monotone (fun k => HysteresisPolicy.times X u w true (k + 1) ω) :=
    fun _ _ hij => HysteresisPolicy.times_mono u w true ω (Nat.add_le_add_right hij 1)
  have hn := HysteresisPolicy.noAccumulation huw true hcont ω
  have hs : HysteresisPolicy.times X u w true n ω ≤ (T : WithTop ℝ≥0) := by
    by_cases hz : n = 0
    · rw [hz, HysteresisPolicy.times_zero]
      exact WithTop.coe_le_coe.mpr bot_le
    · have he : n ∈ SwitchingCount.indices (HysteresisPolicy.times X u w true) T ω := by
        rw [SwitchingCount.indices_eq_Ioc hm hn T]
        exact ⟨by omega, le_rfl⟩
      exact he.2
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hs)
  refine ⟨a, ?_, ha.symm⟩
  exact WithTop.coe_le_coe.mp (ha ▸ hs)

private theorem current_holding {u w : ℝ} (huw : u < w)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : X 0 ω ≤ w) {T s : ℝ≥0}
    (hstart : HysteresisPolicy.times X u w true
      (SwitchingCount.count (HysteresisPolicy.times X u w true) T ω) ω ≤
        (s : WithTop ℝ≥0)) (hsT : s ≤ T) :
    if HysteresisPolicy.process X u w true T ω then X s ω ≤ w else u ≤ X s ω := by
  have hm : Monotone (fun k => HysteresisPolicy.times X u w true (k + 1) ω) :=
    fun _ _ hij => HysteresisPolicy.times_mono u w true ω (Nat.add_le_add_right hij 1)
  have hn := HysteresisPolicy.noAccumulation huw true hcont ω
  exact HysteresisPolicy.holding_region huw true hcont hinit _ s hstart
    ((WithTop.coe_le_coe.mpr hsT).trans_lt (SwitchingLabel.next_time_gt hm hn T))

private theorem state_at_finite {u w : ℝ}
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} (hn : 0 < n)
    {a : ℝ≥0} {ω : Ω}
    (ht : HysteresisPolicy.times X u w true n ω = (a : WithTop ℝ≥0)) :
    X a ω = if HysteresisPolicy.phase true n then u else w := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [HysteresisPolicy.state_at_switch u w true hcont ht,
    HysteresisPolicy.target, HysteresisPolicy.phase_succ]
  cases HysteresisPolicy.phase true n <;> rfl

/-- Lower and upper endpoint order preserves the actual indicators' nesting.
Both start high; their initial states need only lie below their upper exits. -/
theorem high_implies_high {u₀ w₀ u₁ w₁ : ℝ}
    (hband₀ : u₀ < w₀) (hband₁ : u₁ < w₁)
    (hu : u₁ < u₀) (hw : w₁ < w₀)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit₀ : X 0 ω ≤ w₀) (hinit₁ : X 0 ω ≤ w₁)
    (T : ℝ≥0) (hhigh : HysteresisPolicy.process X u₁ w₁ true T ω = true) :
    HysteresisPolicy.process X u₀ w₀ true T ω = true := by
  cases hp : HysteresisPolicy.process X u₀ w₀ true T ω with
  | true => rfl
  | false =>
    let n₀ := SwitchingCount.count (HysteresisPolicy.times X u₀ w₀ true) T ω
    let n₁ := SwitchingCount.count (HysteresisPolicy.times X u₁ w₁ true) T ω
    have hp₀ : HysteresisPolicy.phase true n₀ = false := hp
    have hp₁ : HysteresisPolicy.phase true n₁ = true := hhigh
    have hn₀ : 0 < n₀ := by
      by_contra hn
      have hz : n₀ = 0 := by omega
      simp [hz] at hp₀
    obtain ⟨a₀, ha₀, ht₀⟩ := current_start hband₀ hcont T ω
    obtain ⟨a₁, ha₁, ht₁⟩ := current_start hband₁ hcont T ω
    have hx₀ : X a₀ ω = w₀ := by
      simpa only [hp₀, Bool.false_eq_true, ite_false] using
        state_at_finite hcont hn₀ ht₀
    by_cases horder : a₁ ≤ a₀
    · have hside := current_holding hband₁ hcont hinit₁
        (T := T) (s := a₀) (by rw [ht₁]; exact WithTop.coe_le_coe.mpr horder) ha₀
      simp only [hhigh, ite_true, hx₀] at hside
      exact (not_le_of_gt hw) hside |>.elim
    · have horder' : a₀ < a₁ := lt_of_not_ge horder
      have hn₁ : 0 < n₁ := by
        by_contra hn
        have hz : n₁ = 0 := by omega
        change HysteresisPolicy.times X u₁ w₁ true n₁ ω = _ at ht₁
        rw [hz, HysteresisPolicy.times_zero] at ht₁
        have ha : a₁ = 0 := (WithTop.coe_injective ht₁).symm
        rw [ha] at horder'
        exact (not_lt_of_ge (bot_le : (0 : ℝ≥0) ≤ a₀)) horder'
      have hx₁ : X a₁ ω = u₁ := by
        simpa only [hp₁, ite_true] using state_at_finite hcont hn₁ ht₁
      have hside := current_holding hband₀ hcont hinit₀
        (T := T) (s := a₁) (by rw [ht₀]; exact WithTop.coe_le_coe.mpr horder'.le) ha₁
      simp only [hp, Bool.false_eq_true, ite_false, hx₁] at hside
      exact (not_le_of_gt hu) hside |>.elim

end ItoPort.NestedHysteresis
