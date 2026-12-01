import ItoPort.RelaxedFourThresholdCyclePath
import ItoPort.FourThresholdRewardPath

/-! Weak-order actual-policy translation. Only gamma < zeta, a < zeta < beta
is used; no gamma < a condition is imposed. The actual finite counts retain
all indexed interventions, and reward translation follows the same history. -/
noncomputable section
namespace ItoPort.RelaxedPolicyShift
open MeasureTheory Set
open scoped NNReal Topology
open FourThresholdRewardPath
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
  (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
local notation "τ" => FourThresholdPolicy.times X gamma a zeta beta L₀
local notation "ι" => FourThresholdPolicy.labels X gamma a zeta beta L₀

theorem count_shift
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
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
    rw [(FourThresholdHistoryShift.history_shift gamma a zeta beta L₀ hX s k hk n).1, WithTop.coe_add]
    exact WithTop.add_le_add_iff_left WithTop.coe_ne_top
  have hlow : k+m ≤ SwitchingCount.count τ (s ω+t) ω := by
    apply (RelaxedFourThresholdCyclePath.time_le_iff_le_count gamma a zeta beta L₀ hgz haz hzb hX (s ω+t) ω (k+m)).mp
    apply (he m).mpr
    exact (RelaxedFourThresholdCyclePath.time_le_iff_le_count gamma a zeta beta (ι k) hgz haz hzb hY t ω m).mpr le_rfl
  have hhigh : ¬k+(m+1) ≤ SwitchingCount.count τ (s ω+t) ω := by
    intro h
    have ht := (RelaxedFourThresholdCyclePath.time_le_iff_le_count gamma a zeta beta L₀ hgz haz hzb hX
      (s ω+t) ω (k+(m+1))).mpr h
    have hm := (RelaxedFourThresholdCyclePath.time_le_iff_le_count gamma a zeta beta (ι k) hgz haz hzb hY t ω (m+1)).mp
      ((he (m+1)).mp ht)
    change m+1 ≤ m at hm
    omega
  change SwitchingCount.count τ (s ω+t) ω = k+m
  omega

/-- The literal counted label process restarts with its actual post-switch
label on the translated state path. -/
theorem process_shift
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) (k : ℕ) {ω : Ω} (hk : τ k ω = (s ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    FourThresholdPolicy.process X gamma a zeta beta L₀ (s ω+t) ω =
      FourThresholdPolicy.process (ThresholdCycleShift.shift X s) gamma a zeta beta (ι k) t ω := by
  let Y := ThresholdCycleShift.shift X s
  let τ' := FourThresholdPolicy.times Y gamma a zeta beta (ι k)
  let m := SwitchingCount.count τ' t ω
  change ι (SwitchingCount.count τ (s ω+t) ω) ω =
    FourThresholdPolicy.labels Y gamma a zeta beta (ι k) m ω
  rw [count_shift gamma a zeta beta L₀ hgz haz hzb hX s k hk t]
  apply (FourThresholdHistoryShift.history_shift gamma a zeta beta L₀ hX s k hk m).2
  apply ne_top_of_le_ne_top WithTop.coe_ne_top
  exact (RelaxedFourThresholdCyclePath.time_le_iff_le_count gamma a zeta beta (ι k) hgz haz hzb
    (ThresholdCycleShift.shift_continuous hX s) t ω m).mpr le_rfl

variable (f : Fin 3 → ℝ → ℝ)

theorem primitive_shift
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (hf : ∀ i, Continuous (f i))
    (s : Ω → ℝ≥0) (k : ℕ) {ω : Ω}
    (hk : FourThresholdPolicy.times X gamma a zeta beta L₀ k ω = (s ω : WithTop ℝ≥0))
    (t : ℝ≥0) :
    primitive X gamma a zeta beta L₀ f (s ω+t) ω =
      primitive X gamma a zeta beta L₀ f (s ω) ω +
        primitive (ThresholdCycleShift.shift X s) gamma a zeta beta
          (FourThresholdPolicy.labels X gamma a zeta beta L₀ k) f t ω := by
  let fR : ℝ → ℝ := fun r => rate X gamma a zeta beta L₀ f r.toNNReal ω
  have he := intervalIntegral.integral_add_adjacent_intervals
    (FourThresholdRewardPath.rate_intervalIntegrable gamma a zeta beta L₀ f hX hf ω 0 (s ω))
    (FourThresholdRewardPath.rate_intervalIntegrable gamma a zeta beta L₀ f hX hf ω (s ω) ((s ω : ℝ)+t))
  change (∫ r in 0..((s ω : ℝ)+t), fR r) = (∫ r in 0..(s ω : ℝ), fR r) + _
  rw [← he]
  congr 1
  rw [← show (∫ r in 0..(t : ℝ), fR ((s ω : ℝ)+r)) =
      ∫ r in (s ω : ℝ)..(s ω : ℝ)+t, fR r by
    simpa only [add_zero] using intervalIntegral.integral_comp_add_left
      (a := 0) (b := (t : ℝ)) fR (s ω : ℝ)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.coe_nonneg] at hr
  dsimp only [fR]
  rw [Real.toNNReal_add (s ω).coe_nonneg hr.1, Real.toNNReal_coe]
  unfold rate
  rw [process_shift gamma a zeta beta L₀ hgz haz hzb hX s k hk]
  rfl

end ItoPort.RelaxedPolicyShift
