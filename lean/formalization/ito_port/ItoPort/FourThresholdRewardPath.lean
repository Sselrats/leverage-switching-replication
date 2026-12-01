import ItoPort.FourThresholdRegenerationPath
import ItoPort.SequentialHoldingReward

/-! # Actual finite four-policy reward under path translation

Continuous reward functions are selected by the actual counted policy label.
The resulting time integrals need not have continuous integrands. Their local
integrability follows from finite selection, and their restart identity follows
from the proved history translation of the same original policy.
-/
noncomputable section
namespace ItoPort.FourThresholdRewardPath
open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal Topology

variable {Ω Λ : Type*} {X : ℝ≥0 → Ω → ℝ}
  (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3) (f : Fin 3 → ℝ → ℝ)

def rate (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ)
    (L₀ : Ω → Fin 3) (f : Fin 3 → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  f (FourThresholdPolicy.process X gamma a zeta beta L₀ t ω) (X t ω)

def primitive (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ)
    (L₀ : Ω → Fin 3) (f : Fin 3 → ℝ → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t in 0..(T : ℝ), rate X gamma a zeta beta L₀ f t.toNNReal ω

@[simp] theorem primitive_zero (ω : Ω) :
    primitive X gamma a zeta beta L₀ f 0 ω = 0 := by simp [primitive]

theorem primitive_eq_timeIntegral (T : ℝ≥0) (ω : Ω) :
    primitive X gamma a zeta beta L₀ f T ω =
      ∫ t, rate X gamma a zeta beta L₀ f t ω ∂timeMeasure_T T :=
  (CIRLampertiFunctional.timeIntegral_eq_interval
    (fun t => rate X gamma a zeta beta L₀ f t ω) T).symm

theorem rate_intervalIntegrable (hX : ∀ ω, Continuous (fun t => X t ω))
    (hf : ∀ i, Continuous (f i)) (ω : Ω) (l u : ℝ) :
    IntervalIntegrable (fun t : ℝ => rate X gamma a zeta beta L₀ f t.toNNReal ω) volume l u := by
  apply intervalIntegrable_iff.mpr
  have hp := (FourThresholdOccupationPath.process_measurable
    (X := X) gamma a zeta beta L₀ ω).comp measurable_real_toNNReal
  exact SequentialHoldingReward.integrable_selector hp fun i =>
    ((hf i).comp ((hX ω).comp (by fun_prop))).intervalIntegrable l u |>.def'

/-- Arbitrary continuous label rewards have the same exact actual-policy
restart identity as the bounded occupation indicators. -/
theorem primitive_shift
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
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
    (rate_intervalIntegrable gamma a zeta beta L₀ f hX hf ω 0 (s ω))
    (rate_intervalIntegrable gamma a zeta beta L₀ f hX hf ω (s ω) ((s ω : ℝ)+t))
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
  rw [FourThresholdHistoryShift.process_shift gamma a zeta beta L₀ hga haz hzb hX s k hk]
  rfl

theorem primitive_path_congr {Y : ℝ≥0 → Λ → ℝ} {K₀ : Λ → Fin 3}
    {ω : Ω} {v : Λ} (hXY : ∀ t, X t ω = Y t v) (hL : L₀ ω = K₀ v) (T : ℝ≥0) :
    primitive X gamma a zeta beta L₀ f T ω = primitive Y gamma a zeta beta K₀ f T v := by
  apply intervalIntegral.integral_congr
  intro t _
  simp only [rate, hXY, FourThresholdOccupationRenewal.process_path_congr
    gamma a zeta beta hXY hL]

section Measurable
variable {mΩ : MeasurableSpace Ω}

theorem rate_joint_measurable (hX : Measurable (Function.uncurry X))
    (hf : ∀ i, Measurable (f i))
    (hτ : ∀ n, 1 ≤ n → Measurable (FourThresholdPolicy.times X gamma a zeta beta L₀ n))
    (hι : ∀ n, Measurable (FourThresholdPolicy.labels X gamma a zeta beta L₀ n)) :
    Measurable (Function.uncurry (rate X gamma a zeta beta L₀ f)) := by
  exact (measurable_from_prod_countable_right (f := fun z : Fin 3 × ℝ => f z.1 z.2) hf).comp
    ((SwitchingLabel.measurable_uncurry_process _ _ hτ hι).prodMk hX)

set_option maxHeartbeats 1000000 in
theorem primitive_measurable {T : Ω → ℝ≥0} (hT : Measurable T)
    (hX : Measurable (Function.uncurry X)) (hf : ∀ i, Measurable (f i))
    (hτ : ∀ n, 1 ≤ n → Measurable (FourThresholdPolicy.times X gamma a zeta beta L₀ n))
    (hι : ∀ n, Measurable (FourThresholdPolicy.labels X gamma a zeta beta L₀ n)) :
    Measurable (fun ω => primitive X gamma a zeta beta L₀ f (T ω) ω) := by
  let A : Set (Ω × ℝ≥0) := {p | (0 : ℝ≥0) < p.2 ∧ p.2 ≤ T p.1}
  let q : Ω × ℝ≥0 → ℝ := fun p => rate X gamma a zeta beta L₀ f p.2 p.1
  have hA : MeasurableSet A := by
    change MeasurableSet ({p : Ω × ℝ≥0 | (0 : ℝ≥0) < p.2} ∩
      {p : Ω × ℝ≥0 | p.2 ≤ T p.1})
    exact (measurableSet_lt (measurable_const :
      Measurable (fun _ : Ω × ℝ≥0 => (0 : ℝ≥0))) measurable_snd).inter
      (measurableSet_le measurable_snd (hT.comp measurable_fst))
  have hq : Measurable q :=
    (rate_joint_measurable gamma a zeta beta L₀ f hX hf hτ hι).comp measurable_swap
  have hi : StronglyMeasurable (fun ω => ∫ t, A.indicator q (ω,t) ∂timeMeasure) :=
    (hq.indicator hA).stronglyMeasurable.integral_prod_right'
  convert hi.measurable using 1
  funext ω
  rw [primitive_eq_timeIntegral]
  change _ = ∫ t, (Ioc 0 (T ω)).indicator
    (fun r => rate X gamma a zeta beta L₀ f r ω) t ∂timeMeasure
  rw [integral_indicator measurableSet_Ioc]
  rfl

end Measurable
end ItoPort.FourThresholdRewardPath
