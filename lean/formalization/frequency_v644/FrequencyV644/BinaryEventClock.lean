import ItoPort.HysteresisPolicy

/-! # The indexed clock of a binary hysteresis policy

Each hit of the active target bounds the next switch time from above.
The current count is determined by the two switch times bracketing the
horizon, including when the first switch is charged at time zero.
-/

noncomputable section
namespace ItoPort.BinaryEventClock

open MeasureTheory Set
open scoped NNReal

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

theorem next_le_of_hit (u w : ℝ) (b : Bool) {n : ℕ} {s : ℝ≥0} {ω : Ω}
    (hstart : HysteresisPolicy.times X u w b n ω ≤ (s : WithTop ℝ≥0))
    (hhit : X s ω = HysteresisPolicy.target u w b n) :
    HysteresisPolicy.times X u w b (n + 1) ω ≤ (s : WithTop ℝ≥0) := by
  change ThresholdHittingPolicy.hitAfterStopping X {HysteresisPolicy.target u w b n}
    (HysteresisPolicy.times X u w b n) ω ≤ _
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hstart)
  rw [ThresholdHittingPolicy.hitAfterStopping_of_coe _ ha.symm]
  exact hittingAfter_le_of_mem (WithTop.coe_le_coe.mp (ha.le.trans hstart)) hhit

theorem count_eq_of_between {u w : ℝ} (hband : u < w) (b : Bool)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (hstart : HysteresisPolicy.times X u w b n ω ≤ (t : WithTop ℝ≥0))
    (hnext : (t : WithTop ℝ≥0) < HysteresisPolicy.times X u w b (n + 1) ω) :
    SwitchingCount.count (HysteresisPolicy.times X u w b) t ω = n := by
  have hm : Monotone (fun k => HysteresisPolicy.times X u w b (k + 1) ω) :=
    fun _ _ h => HysteresisPolicy.times_mono u w b ω (Nat.add_le_add_right h 1)
  have hn := HysteresisPolicy.noAccumulation hband b hcont ω
  apply le_antisymm
  · by_contra hle
    have hmem : n + 1 ∈ SwitchingCount.indices (HysteresisPolicy.times X u w b) t ω := by
      rw [SwitchingCount.indices_eq_Ioc hm hn t]
      exact ⟨by omega, by omega⟩
    exact (not_lt_of_ge hmem.2) hnext
  · by_cases hz : n = 0
    · omega
    · have hmem : n ∈ SwitchingCount.indices (HysteresisPolicy.times X u w b) t ω :=
        ⟨by omega, hstart⟩
      rw [SwitchingCount.indices_eq_Ioc hm hn t] at hmem
      exact hmem.2

end ItoPort.BinaryEventClock
