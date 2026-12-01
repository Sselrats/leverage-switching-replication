import ItoPort.FourThresholdHistoryShift
import ItoPort.CIRTimeBridge
import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual high-label occupation and finite-switch renewal

The integrand is the actual counted four-threshold label indicator. Its
measurability and genuine finite-interval integrability are proved first.
History translation gives exact additive occupation at every finite indexed
switch. In particular, a first high-mode leg contributes its literal duration,
whereas a first middle-mode leg contributes zero. These are pathwise renewal
identities, not assumed expected-reward or cycle laws.
-/
noncomputable section
namespace ItoPort.FourThresholdOccupationPath
open MeasureTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal Topology

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
  (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
local notation "τ" => FourThresholdPolicy.times X gamma a zeta beta L₀
local notation "ι" => FourThresholdPolicy.labels X gamma a zeta beta L₀

def rate (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if FourThresholdPolicy.process X gamma a zeta beta L₀ t ω = 2 then 1 else 0

def occupation (X : ℝ≥0 → Ω → ℝ) (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t in 0..(T : ℝ), rate X gamma a zeta beta L₀ t.toNNReal ω

theorem rate_bounds (t : ℝ≥0) (ω : Ω) :
    0 ≤ rate X gamma a zeta beta L₀ t ω ∧ rate X gamma a zeta beta L₀ t ω ≤ 1 := by
  unfold rate
  split_ifs <;> norm_num

/-- Pathwise time measurability needs no sample-space structure. -/
theorem process_measurable (ω : Ω) :
    Measurable (fun t => FourThresholdPolicy.process X gamma a zeta beta L₀ t ω) := by
  let : MeasurableSpace Unit := ⊤
  let times : ℕ → Unit → WithTop ℝ≥0 := fun n _ => τ n ω
  let labels : ℕ → Unit → Fin 3 := fun n _ => ι n ω
  have hm := SwitchingLabel.measurable_uncurry_process (mΩ := (⊤ : MeasurableSpace Unit)) times labels
    (fun _ _ => measurable_const) (fun _ => measurable_const)
  have ht := hm.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ≥0 => ())))
  exact ht

theorem rate_measurable (ω : Ω) : Measurable (fun t => rate X gamma a zeta beta L₀ t ω) := by
  have hs : MeasurableSet {t | FourThresholdPolicy.process X gamma a zeta beta L₀ t ω = 2} :=
    process_measurable (X := X) gamma a zeta beta L₀ ω (measurableSet_singleton 2)
  exact Measurable.ite hs measurable_const measurable_const

theorem rate_intervalIntegrable (ω : Ω) (l u : ℝ) :
    IntervalIntegrable (fun t : ℝ => rate X gamma a zeta beta L₀ t.toNNReal ω) volume l u := by
  apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume l u).mono_fun'
  · exact ((rate_measurable (X := X) gamma a zeta beta L₀ ω).comp
      measurable_real_toNNReal).aestronglyMeasurable
  · exact ae_of_all _ fun t => by
      change ‖rate X gamma a zeta beta L₀ t.toNNReal ω‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (rate_bounds (X := X) gamma a zeta beta L₀ _ ω).1]
      exact (rate_bounds (X := X) gamma a zeta beta L₀ _ ω).2

theorem occupation_bounds (T : ℝ≥0) (ω : Ω) :
    0 ≤ occupation X gamma a zeta beta L₀ T ω ∧
      occupation X gamma a zeta beta L₀ T ω ≤ (T : ℝ) := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall T.coe_nonneg
    (fun _ => (rate_bounds (X := X) gamma a zeta beta L₀ _ ω).1), ?_⟩
  have h := intervalIntegral.integral_mono_on T.coe_nonneg
    (rate_intervalIntegrable (X := X) gamma a zeta beta L₀ ω 0 T) intervalIntegrable_const
    (fun t _ => (rate_bounds (X := X) gamma a zeta beta L₀ t.toNNReal ω).2)
  simpa only [occupation, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using h

theorem occupation_eq_timeIntegral (T : ℝ≥0) (ω : Ω) :
    occupation X gamma a zeta beta L₀ T ω =
      ∫ t, rate X gamma a zeta beta L₀ t ω ∂timeMeasure_T T := by
  simpa only [occupation, Real.toNNReal_coe] using
    CIRTimeBridge.intervalIntegral_eq T (fun t => rate X gamma a zeta beta L₀ t.toNNReal ω)

@[simp] theorem occupation_zero (ω : Ω) : occupation X gamma a zeta beta L₀ 0 ω = 0 := by
  simp [occupation]

theorem process_between
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {n : ℕ} {t : ℝ≥0}
    (hl : τ n ω ≤ (t : WithTop ℝ≥0)) (hr : (t : WithTop ℝ≥0) < τ (n+1) ω) :
    FourThresholdPolicy.process X gamma a zeta beta L₀ t ω = ι n ω := by
  have hlo := (FourThresholdHistoryShift.time_le_iff_le_count gamma a zeta beta L₀
    hga haz hzb hX t ω n).mp hl
  have hhi : ¬n+1 ≤ SwitchingCount.count τ t ω := fun h =>
    not_lt_of_ge ((FourThresholdHistoryShift.time_le_iff_le_count gamma a zeta beta L₀
      hga haz hzb hX t ω (n+1)).mpr h) hr
  have hc : SwitchingCount.count τ t ω = n := by omega
  change ι (SwitchingCount.count τ t ω) ω = ι n ω
  rw [hc]

/-- The first actual holding interval contributes its full duration exactly
when its initial label is high. The terminal switching instant has zero time
measure, so boundary calibration does not alter the occupation. -/
theorem occupation_first
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} {s : ℝ≥0}
    (hs : τ 1 ω = (s : WithTop ℝ≥0)) :
    occupation X gamma a zeta beta L₀ s ω = if L₀ ω = 2 then (s : ℝ) else 0 := by
  have he : (∫ t in 0..(s : ℝ), rate X gamma a zeta beta L₀ t.toNNReal ω) =
      ∫ _ in 0..(s : ℝ), (if L₀ ω = 2 then (1 : ℝ) else 0) := by
    apply intervalIntegral.integral_congr_Ioo_of_le s.coe_nonneg
    intro t ht
    have hts : t.toNNReal < s := by
      exact_mod_cast (show (t.toNNReal : ℝ) < (s : ℝ) from by
        rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2)
    have hp := process_between gamma a zeta beta L₀ hga haz hzb hX
      (n := 0) (t := t.toNNReal) (by simp only [FourThresholdPolicy.times_zero, WithTop.coe_le_coe, zero_le])
      (by rw [hs]; exact WithTop.coe_lt_coe.mpr hts)
    simp only [rate, hp, FourThresholdPolicy.labels_zero]
  rw [occupation, he, intervalIntegral.integral_const]
  split_ifs <;> simp_all

/-- Exact finite-index occupation restart for the original actual policy. -/
theorem occupation_shift
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) (k : ℕ) {ω : Ω} (hk : τ k ω = (s ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    occupation X gamma a zeta beta L₀ (s ω+t) ω =
      occupation X gamma a zeta beta L₀ (s ω) ω +
        occupation (ThresholdCycleShift.shift X s) gamma a zeta beta (ι k) t ω := by
  let fR : ℝ → ℝ := fun r => rate X gamma a zeta beta L₀ r.toNNReal ω
  have he := intervalIntegral.integral_add_adjacent_intervals
    (rate_intervalIntegrable (X := X) gamma a zeta beta L₀ ω 0 (s ω))
    (rate_intervalIntegrable (X := X) gamma a zeta beta L₀ ω (s ω) ((s ω : ℝ)+t))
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

/-- First-trial renewal with an actual first holding contribution, not an
assumed occupation decomposition. -/
theorem first_switch_split
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω))
    (s : Ω → ℝ≥0) {ω : Ω} (hs : τ 1 ω = (s ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    occupation X gamma a zeta beta L₀ (s ω+t) ω =
      (if L₀ ω = 2 then (s ω : ℝ) else 0) +
        occupation (ThresholdCycleShift.shift X s) gamma a zeta beta (ι 1) t ω := by
  rw [occupation_shift gamma a zeta beta L₀ hga haz hzb hX s 1 hs t,
    occupation_first gamma a zeta beta L₀ hga haz hzb hX hs]


section Measurability
variable {mΩ : MeasurableSpace Ω}

theorem rate_joint_measurable
    (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (hι : ∀ n, Measurable (ι n)) :
    Measurable (Function.uncurry (rate X gamma a zeta beta L₀)) := by
  have hp := SwitchingLabel.measurable_uncurry_process τ ι hτ hι
  have hs : MeasurableSet {z : ℝ≥0 × Ω |
      FourThresholdPolicy.process X gamma a zeta beta L₀ z.1 z.2 = 2} :=
    hp (measurableSet_singleton 2)
  exact Measurable.ite hs measurable_const measurable_const

set_option maxHeartbeats 1000000 in
/-- A measurable random finite horizon gives a measurable actual occupation.
This uses the literal time indicator and parameterized integral, without any
continuity assumption on the label indicator. -/
theorem occupation_measurable {T : Ω → ℝ≥0} (hT : Measurable T)
    (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (hι : ∀ n, Measurable (ι n)) :
    Measurable (fun ω => occupation X gamma a zeta beta L₀ (T ω) ω) := by
  let A : Set (Ω × ℝ≥0) := {p | (0 : ℝ≥0) < p.2 ∧ p.2 ≤ T p.1}
  let f : Ω × ℝ≥0 → ℝ := fun p => rate X gamma a zeta beta L₀ p.2 p.1
  have hA : MeasurableSet A := by
    change MeasurableSet ({p : Ω × ℝ≥0 | (0 : ℝ≥0) < p.2} ∩
      {p : Ω × ℝ≥0 | p.2 ≤ T p.1})
    exact (measurableSet_lt (measurable_const :
      Measurable (fun _ : Ω × ℝ≥0 => (0 : ℝ≥0))) measurable_snd).inter
      (measurableSet_le measurable_snd (hT.comp measurable_fst))
  have hf : Measurable f := (rate_joint_measurable gamma a zeta beta L₀ hτ hι).comp measurable_swap
  have hi : StronglyMeasurable (fun ω => ∫ t, A.indicator f (ω,t) ∂timeMeasure) :=
    (hf.indicator hA).stronglyMeasurable.integral_prod_right'
  have he : (fun ω => ∫ t, A.indicator f (ω,t) ∂timeMeasure) =
      fun ω => occupation X gamma a zeta beta L₀ (T ω) ω := by
    funext ω
    rw [occupation_eq_timeIntegral]
    change (∫ t, (Ioc 0 (T ω)).indicator (fun r => rate X gamma a zeta beta L₀ r ω) t
      ∂timeMeasure) = _
    rw [integral_indicator measurableSet_Ioc]
    rfl
  rw [he] at hi
  exact hi.measurable

end Measurability
end ItoPort.FourThresholdOccupationPath
