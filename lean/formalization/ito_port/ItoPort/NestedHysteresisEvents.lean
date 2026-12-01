import ItoPort.NestedHysteresisEncoding

/-!
# Distinct actual switching events of ordered hysteresis pairs

All indicators start high below their bands. Strict order of both endpoint
families prevents simultaneous events, including the case where an upper
endpoint of one band equals a lower endpoint of another. That mixed case
uses actual nesting before and after the prospective common event.
-/

noncomputable section
namespace ItoPort.NestedHysteresisEvents
open MeasureTheory Set
open scoped NNReal BigOperators

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

theorem count_eq_on_interval {u w : ℝ} (hband : u < w)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {n : ℕ} {s : ℝ≥0}
    (hstart : HysteresisPolicy.times X u w true n ω ≤ (s : WithTop ℝ≥0))
    (hnext : (s : WithTop ℝ≥0) < HysteresisPolicy.times X u w true (n + 1) ω) :
    SwitchingCount.count (HysteresisPolicy.times X u w true) s ω = n := by
  have hm : Monotone (fun k => HysteresisPolicy.times X u w true (k + 1) ω) :=
    fun _ _ hij => HysteresisPolicy.times_mono u w true ω (Nat.add_le_add_right hij 1)
  have hn := HysteresisPolicy.noAccumulation hband true hcont ω
  apply le_antisymm
  · by_contra hle
    have hmem : n + 1 ∈ SwitchingCount.indices (HysteresisPolicy.times X u w true) s ω := by
      rw [SwitchingCount.indices_eq_Ioc hm hn s]
      exact ⟨by omega, by omega⟩
    exact (not_lt_of_ge hmem.2) hnext
  · by_cases hz : n = 0
    · omega
    · have hmem : n ∈ SwitchingCount.indices (HysteresisPolicy.times X u w true) s ω :=
        ⟨by omega, hstart⟩
      rw [SwitchingCount.indices_eq_Ioc hm hn s] at hmem
      exact hmem.2

theorem process_on_interval {u w : ℝ} (hband : u < w)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {n : ℕ} {s : ℝ≥0}
    (hstart : HysteresisPolicy.times X u w true n ω ≤ (s : WithTop ℝ≥0))
    (hnext : (s : WithTop ℝ≥0) < HysteresisPolicy.times X u w true (n + 1) ω) :
    HysteresisPolicy.process X u w true s ω = HysteresisPolicy.phase true n := by
  change HysteresisPolicy.phase true
    (SwitchingCount.count (HysteresisPolicy.times X u w true) s ω) = _
  rw [count_eq_on_interval hband hcont hstart hnext]

/-- Even the first event is strictly after zero for the aligned below-band
initialization used in the manuscript's binary construction. -/
theorem previous_time_lt {u w : ℝ} (hband : u < w)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : X 0 ω ≤ u) {n : ℕ} {t : ℝ≥0}
    (ht : HysteresisPolicy.times X u w true (n + 1) ω = (t : WithTop ℝ≥0)) :
    ∃ a : ℝ≥0, HysteresisPolicy.times X u w true n ω = (a : WithTop ℝ≥0) ∧ a < t := by
  cases n with
  | zero =>
    refine ⟨0, rfl, ?_⟩
    by_contra hpos
    have hz : t = 0 := le_antisymm (le_of_not_gt hpos) bot_le
    have he := HysteresisPolicy.state_at_switch u w true hcont ht
    simp only [hz, HysteresisPolicy.target, HysteresisPolicy.phase_zero, ite_true] at he
    linarith
  | succ n =>
    have hle : HysteresisPolicy.times X u w true (n + 1) ω ≤ (t : WithTop ℝ≥0) := by
      rw [← ht]
      exact HysteresisPolicy.times_mono u w true ω (by omega)
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    refine ⟨a, ha.symm, ?_⟩
    have hh := HysteresisPolicy.next_switch_gt hband true hcont ha.symm
    rw [ht] at hh
    exact WithTop.coe_lt_coe.mp hh

/-- Distinct ordered pairs never switch simultaneously. No separation of
their bands is assumed; cross-endpoint equality is explicitly allowed. -/
theorem not_simultaneous {u₀ w₀ u₁ w₁ : ℝ}
    (hband₀ : u₀ < w₀) (hband₁ : u₁ < w₁)
    (hu : u₁ < u₀) (hw : w₁ < w₀)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit₀ : X 0 ω ≤ u₀) (hinit₁ : X 0 ω ≤ u₁)
    {n m : ℕ} {t : ℝ≥0}
    (ht₀ : HysteresisPolicy.times X u₀ w₀ true (n + 1) ω = (t : WithTop ℝ≥0))
    (ht₁ : HysteresisPolicy.times X u₁ w₁ true (m + 1) ω = (t : WithTop ℝ≥0)) : False := by
  have hx₀ := HysteresisPolicy.state_at_switch u₀ w₀ true hcont ht₀
  have hx₁ := HysteresisPolicy.state_at_switch u₁ w₁ true hcont ht₁
  have hp₀ := HysteresisPolicy.process_at_switch hband₀ true hcont ht₀
  have hp₁ := HysteresisPolicy.process_at_switch hband₁ true hcont ht₁
  cases hb₀ : HysteresisPolicy.phase true n <;>
    cases hb₁ : HysteresisPolicy.phase true m
  · simp only [HysteresisPolicy.target, hb₀, Bool.false_eq_true, ite_false] at hx₀
    simp only [HysteresisPolicy.target, hb₁, Bool.false_eq_true, ite_false] at hx₁
    linarith
  · obtain ⟨a₀, ha₀, hat₀⟩ := previous_time_lt hband₀ hcont hinit₀ ht₀
    obtain ⟨a₁, ha₁, hat₁⟩ := previous_time_lt hband₁ hcont hinit₁ ht₁
    let s := max a₀ a₁
    have hst : s < t := max_lt hat₀ hat₁
    have hbefore₀ := process_on_interval hband₀ hcont
      (s := s) (by rw [ha₀]; exact WithTop.coe_le_coe.mpr (le_max_left _ _))
      (by rw [ht₀]; exact WithTop.coe_lt_coe.mpr hst)
    have hbefore₁ := process_on_interval hband₁ hcont
      (s := s) (by rw [ha₁]; exact WithTop.coe_le_coe.mpr (le_max_right _ _))
      (by rw [ht₁]; exact WithTop.coe_lt_coe.mpr hst)
    have hh := NestedHysteresis.high_implies_high hband₀ hband₁ hu hw hcont
      (hinit₀.trans hband₀.le) (hinit₁.trans hband₁.le) s (hbefore₁.trans hb₁)
    rw [hbefore₀, hb₀] at hh
    contradiction
  · have hpost₁ : HysteresisPolicy.process X u₁ w₁ true t ω = true := by
      simpa only [HysteresisPolicy.phase_succ, hb₁, Bool.not_false] using hp₁
    have hh := NestedHysteresis.high_implies_high hband₀ hband₁ hu hw hcont
      (hinit₀.trans hband₀.le) (hinit₁.trans hband₁.le) t hpost₁
    rw [hp₀, HysteresisPolicy.phase_succ, hb₀] at hh
    contradiction
  · simp only [HysteresisPolicy.target, hb₀, ite_true] at hx₀
    simp only [HysteresisPolicy.target, hb₁, ite_true] at hx₁
    linarith

end ItoPort.NestedHysteresisEvents
