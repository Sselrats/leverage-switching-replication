import ItoPort.FourThresholdPolicy
import ItoPort.ThresholdCycleShift

/-! # Restarting the actual four-threshold history

Literal first-hit translation gives the shifted intervention history.
Its actual finite count and counted label process are then identified.
Infinity is absorbing for times. Label comparisons are deliberately restricted
to finite intervention times, because `stoppedValue` at infinity uses an
arbitrary representative that has no finite-time policy meaning.
-/
noncomputable section
namespace ItoPort.FourThresholdHistoryShift
open MeasureTheory Set Filter
open scoped NNReal Topology

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

theorem hitAfterStopping_shift (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) {A : Set ℝ} (hA : IsClosed A)
    {S T : Ω → WithTop ℝ≥0} {ω : Ω}
    (hST : S ω = (s ω : WithTop ℝ≥0) + T ω) :
    ThresholdHittingPolicy.hitAfterStopping X A S ω = (s ω : WithTop ℝ≥0) +
      ThresholdHittingPolicy.hitAfterStopping (ThresholdCycleShift.shift X s) A T ω := by
  cases hT : T ω with
  | top =>
    have hS : S ω = ⊤ := by simpa only [hT, add_top] using hST
    rw [ThresholdHittingPolicy.hitAfterStopping_of_top A hS,
      ThresholdHittingPolicy.hitAfterStopping_of_top A hT, add_top]
  | coe t =>
    have hS : S ω = ((s ω+t : ℝ≥0) : WithTop ℝ≥0) := by
      simpa only [hT, ← WithTop.coe_add] using hST
    rw [ThresholdHittingPolicy.hitAfterStopping_of_coe A hS,
      ThresholdHittingPolicy.hitAfterStopping_of_coe A hT]
    exact ThresholdCycleShift.hittingAfter_shift hX s hA t ω

variable (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
local notation "τ" => FourThresholdPolicy.times X gamma a zeta beta L₀
local notation "ι" => FourThresholdPolicy.labels X gamma a zeta beta L₀

/-- Actual times translate at every index, and actual labels agree whenever
the translated index is finite. -/
theorem history_shift (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) (k : ℕ) {ω : Ω} (hk : τ k ω = (s ω : WithTop ℝ≥0)) (n : ℕ) :
    let Y := ThresholdCycleShift.shift X s
    let τ' := FourThresholdPolicy.times Y gamma a zeta beta (ι k)
    let ι' := FourThresholdPolicy.labels Y gamma a zeta beta (ι k)
    τ (k+n) ω = (s ω : WithTop ℝ≥0) + τ' n ω ∧
      (τ' n ω ≠ ⊤ → ι (k+n) ω = ι' n ω) := by
  let Y := ThresholdCycleShift.shift X s
  let τ' := FourThresholdPolicy.times Y gamma a zeta beta (ι k)
  let ι' := FourThresholdPolicy.labels Y gamma a zeta beta (ι k)
  change τ (k+n) ω = (s ω : WithTop ℝ≥0) + τ' n ω ∧
    (τ' n ω ≠ ⊤ → ι (k+n) ω = ι' n ω)
  induction n with
  | zero =>
    change τ k ω = (s ω : WithTop ℝ≥0) + 0 ∧
      ((0 : WithTop ℝ≥0) ≠ ⊤ → ι k ω = ι k ω)
    exact ⟨by simpa only [add_zero] using hk, fun _ => rfl⟩
  | succ n ih =>
    by_cases hn : τ' n ω = ⊤
    · have houter : τ (k+n) ω = ⊤ := by simpa only [hn, add_top] using ih.1
      have hnext : τ' (n+1) ω = ⊤ := by
        change ThresholdHittingPolicy.hitAfterStopping Y
          (FourThresholdPolicy.exitSet gamma a zeta beta (ι' n ω)) (τ' n) ω = ⊤
        exact ThresholdHittingPolicy.hitAfterStopping_of_top _ hn
      have hxnext : τ (k+(n+1)) ω = ⊤ := by
        change ThresholdHittingPolicy.hitAfterStopping X
          (FourThresholdPolicy.exitSet gamma a zeta beta (ι (k+n) ω)) (τ (k+n)) ω = ⊤
        exact ThresholdHittingPolicy.hitAfterStopping_of_top _ houter
      exact ⟨by rw [hxnext, hnext, add_top], fun h => False.elim (h hnext)⟩
    · have hl := ih.2 hn
      have htime : τ (k+(n+1)) ω = (s ω : WithTop ℝ≥0) + τ' (n+1) ω := by
        change ThresholdHittingPolicy.hitAfterStopping X
            (FourThresholdPolicy.exitSet gamma a zeta beta (ι (k+n) ω)) (τ (k+n)) ω =
          (s ω : WithTop ℝ≥0) + ThresholdHittingPolicy.hitAfterStopping Y
            (FourThresholdPolicy.exitSet gamma a zeta beta (ι' n ω)) (τ' n) ω
        rw [hl]
        exact hitAfterStopping_shift hX s (FourThresholdPolicy.isClosed_exitSet _ _ _ _ _) ih.1
      refine ⟨htime, fun hfinite => ?_⟩
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite
      have houter : τ (k+(n+1)) ω = ((s ω+t : ℝ≥0) : WithTop ℝ≥0) := by
        rw [htime, ← ht, ← WithTop.coe_add]
      change FourThresholdPolicy.nextLabel X gamma a zeta beta (ι (k+n)) (τ (k+n)) ω =
        FourThresholdPolicy.nextLabel Y gamma a zeta beta (ι' n) (τ' n) ω
      have ho : FourThresholdPolicy.nextTime X gamma a zeta beta
          (ι (k+n)) (τ (k+n)) ω = ((s ω+t : ℝ≥0) : WithTop ℝ≥0) := houter
      have hy : FourThresholdPolicy.nextTime Y gamma a zeta beta
          (ι' n) (τ' n) ω = (t : WithTop ℝ≥0) := ht.symm
      rw [FourThresholdPolicy.nextLabel_of_finite gamma a zeta beta (ι (k+n))
          (S := τ (k+n)) ho,
        FourThresholdPolicy.nextLabel_of_finite gamma a zeta beta (ι' n)
          (S := τ' n) hy, hl]
      rfl

/-- For this actual nonaccumulating history, index and time inequalities are
equivalent, including the uncounted time-zero index. -/
theorem time_le_iff_le_count
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (t : ℝ≥0) (ω : Ω) (n : ℕ) :
    τ n ω ≤ (t : WithTop ℝ≥0) ↔ n ≤ SwitchingCount.count τ t ω := by
  have hm : Monotone (fun n => τ (n+1) ω) := fun _ _ h =>
    FourThresholdPolicy.times_mono gamma a zeta beta L₀ ω (Nat.add_le_add_right h 1)
  have hn := FourThresholdPolicy.noAccumulation gamma a zeta beta L₀ hga haz hzb hX ω
  by_cases h0 : n = 0
  · subst n
    simp only [FourThresholdPolicy.times_zero, WithTop.coe_le_coe, zero_le]
  · have hp : 1 ≤ n := by omega
    have he := Set.ext_iff.mp (SwitchingCount.indices_eq_Ioc hm hn t) n
    change (1 ≤ n ∧ τ n ω ≤ (t : WithTop ℝ≥0)) ↔
      (0 < n ∧ n ≤ SwitchingCount.count τ t ω) at he
    simpa only [hp, Nat.pos_of_ne_zero h0, true_and] using he

/-- The finite count is translated by the actual number of interventions in
the prefix, including time-zero and simultaneous indexed interventions. -/
theorem count_shift
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) (k : ℕ) {ω : Ω} (hk : τ k ω = (s ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    SwitchingCount.count τ (s ω+t) ω = k +
      SwitchingCount.count (FourThresholdPolicy.times (ThresholdCycleShift.shift X s)
        gamma a zeta beta (ι k)) t ω := by
  let Y := ThresholdCycleShift.shift X s
  let τ' := FourThresholdPolicy.times Y gamma a zeta beta (ι k)
  let m := SwitchingCount.count τ' t ω
  have hY := ThresholdCycleShift.shift_continuous hX s
  have he (n : ℕ) : τ (k+n) ω ≤ ((s ω+t : ℝ≥0) : WithTop ℝ≥0) ↔
      τ' n ω ≤ (t : WithTop ℝ≥0) := by
    rw [(history_shift gamma a zeta beta L₀ hX s k hk n).1, WithTop.coe_add]
    exact WithTop.add_le_add_iff_left WithTop.coe_ne_top
  have hlow : k+m ≤ SwitchingCount.count τ (s ω+t) ω := by
    apply (time_le_iff_le_count gamma a zeta beta L₀ hga haz hzb hX (s ω+t) ω (k+m)).mp
    apply (he m).mpr
    exact (time_le_iff_le_count gamma a zeta beta (ι k) hga haz hzb hY t ω m).mpr le_rfl
  have hhigh : ¬k+(m+1) ≤ SwitchingCount.count τ (s ω+t) ω := by
    intro h
    have ht := (time_le_iff_le_count gamma a zeta beta L₀ hga haz hzb hX
      (s ω+t) ω (k+(m+1))).mpr h
    have hm := (time_le_iff_le_count gamma a zeta beta (ι k) hga haz hzb hY t ω (m+1)).mp
      ((he (m+1)).mp ht)
    change m+1 ≤ m at hm
    omega
  change SwitchingCount.count τ (s ω+t) ω = k+m
  omega

/-- The literal counted label process restarts with its actual post-switch
label on the translated state path. -/
theorem process_shift
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) (k : ℕ) {ω : Ω} (hk : τ k ω = (s ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    FourThresholdPolicy.process X gamma a zeta beta L₀ (s ω+t) ω =
      FourThresholdPolicy.process (ThresholdCycleShift.shift X s) gamma a zeta beta (ι k) t ω := by
  let Y := ThresholdCycleShift.shift X s
  let τ' := FourThresholdPolicy.times Y gamma a zeta beta (ι k)
  let m := SwitchingCount.count τ' t ω
  change ι (SwitchingCount.count τ (s ω+t) ω) ω =
    FourThresholdPolicy.labels Y gamma a zeta beta (ι k) m ω
  rw [count_shift gamma a zeta beta L₀ hga haz hzb hX s k hk t]
  apply (history_shift gamma a zeta beta L₀ hX s k hk m).2
  apply ne_top_of_le_ne_top WithTop.coe_ne_top
  exact (time_le_iff_le_count gamma a zeta beta (ι k) hga haz hzb
    (ThresholdCycleShift.shift_continuous hX s) t ω m).mpr le_rfl

end ItoPort.FourThresholdHistoryShift
