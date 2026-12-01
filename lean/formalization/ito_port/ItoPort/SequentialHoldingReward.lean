import ItoPort.FiniteSwitchingIto
import ItoPort.CIRCycleOccupation

/-!
# Literal held-label reward at actual intervention endpoints

Finite selection preserves genuine path integrability. The existing indexed
holding partition is then transferred from the truncated process to the full
actual label process whenever its actual count is the truncation index. At
an actual intervention endpoint this gives the literal sum of primitive
increments, retaining the first intervention at time zero.
-/

noncomputable section
namespace ItoPort.SequentialHoldingReward
open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal BigOperators

/-- Integrability of a finite measurable selection follows from the actual
component integrability, without an assumed bound for the selected process. -/
theorem integrable_selector {A Label : Type*} [MeasurableSpace A]
    [Fintype Label] [DecidableEq Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
    {ν : Measure A} {q : A → Label} (hq : Measurable q) {f : Label → A → ℝ}
    (hf : ∀ i, Integrable (f i) ν) : Integrable (fun t => f (q t) t) ν := by
  have hi (i : Label) : Integrable (fun t => if q t = i then f i t else 0) ν := by
    convert (hf i).indicator ((measurableSet_singleton i).preimage hq) using 1
    funext t
    by_cases ht : q t = i
    · rw [ite_eq_left ht, Set.indicator_of_mem (show t ∈ q ⁻¹' {i} from ht)]
    · rw [ite_eq_right ht, Set.indicator_of_notMem (show t ∉ q ⁻¹' {i} from ht)]
  have he : (fun t => f (q t) t) = fun t => ∑ i : Label, if q t = i then f i t else 0 := by
    funext t
    simp
  rw [he]
  exact integrable_finsetSum _ fun i _ => hi i

variable {Ω Label : Type*} [Fintype Label] [DecidableEq Label]
  [MeasurableSpace Label] [MeasurableSingletonClass Label]
  {τ : ℕ → Ω → WithTop ℝ≥0} (ι : ℕ → Ω → Label)
  (L : Label → ℝ≥0 → Ω → ℝ) {ω : Ω}

/-- The full actual label integral equals its genuine capped holding sum
at every horizon where exactly `N` interventions have been counted. -/
theorem integral_process_of_count
    (hmono : Monotone (fun n => τ (n + 1) ω)) (hnoacc : SwitchingCount.NoAccumulation τ ω)
    (N : ℕ) (T : ℝ≥0) (hcount : SwitchingCount.count τ T ω = N)
    (hp : Measurable (fun t => SwitchingLabel.process τ ι t ω))
    (hL : ∀ i, Integrable (fun t => L i t ω) (timeMeasure_T T)) :
    (∫ t, L (SwitchingLabel.process τ ι t ω) t ω ∂timeMeasure_T T) =
      (∑ j ∈ Finset.range N, ∫ t in Ioc (FiniteHoldingPartition.endpoint τ T j ω)
        (FiniteHoldingPartition.endpoint τ T (j + 1) ω), L (ι j ω) t ω ∂timeMeasure) +
      ∫ t in Ioc (FiniteHoldingPartition.endpoint τ T N ω) T, L (ι N ω) t ω ∂timeMeasure := by
  have he : (fun t => L (SwitchingLabel.process τ ι t ω) t ω) =ᵐ[timeMeasure_T T]
      (fun t => L (SwitchingLabel.truncatedProcess τ ι N t ω) t ω) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hc : SwitchingCount.count τ t ω ≤ N := by
      rw [← hcount]
      exact SwitchingCount.count_monotone hnoacc ht.2
    rw [SwitchingLabel.truncatedProcess_eq_min ι hmono hnoacc, min_eq_left hc]
    rfl
  have hi := (integrable_selector hp hL).congr he
  calc
    _ = ∫ t, L (SwitchingLabel.truncatedProcess τ ι N t ω) t ω ∂timeMeasure_T T := integral_congr_ae he
    _ = _ := FiniteHoldingPartition.integral_truncatedProcess ι L hmono hnoacc N T hi

/-- Capping changes none of the actual first `N` times when the horizon is
the `N`th event. The sentinel time is explicitly zero. -/
theorem endpoint_eq_finiteTime (hzero : τ 0 ω = 0)
    (hmono : Monotone (fun n => τ n ω)) {N j : ℕ} {T : ℝ≥0}
    (hT : τ N ω = (T : WithTop ℝ≥0)) (hj : j ≤ N) :
    FiniteHoldingPartition.endpoint τ T j ω = (τ j ω).untopD 0 := by
  have hle : τ j ω ≤ (T : WithTop ℝ≥0) := by rw [← hT]; exact hmono hj
  have hs : FiniteHoldingPartition.startTime τ j ω = τ j ω := by
    by_cases hj0 : j = 0
    · simp only [hj0, FiniteHoldingPartition.startTime_zero, hzero]
    · exact FiniteHoldingPartition.startTime_pos τ (by omega) ω
  apply WithTop.coe_injective
  rw [FiniteHoldingPartition.endpoint, StoppingApproximation.coe_cap, hs, min_eq_left hle]
  cases ht : τ j ω with
  | top => exact (WithTop.not_top_le_coe T (ht ▸ hle)).elim
  | coe t => rfl

/-- At a genuine intervention endpoint, the full held-label reward is the
literal sum of all completed indexed primitive increments. -/
theorem integral_process_at_event
    (hzero : τ 0 ω = 0) (hmono : Monotone (fun n => τ n ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω)
    (N : ℕ) (T : ℝ≥0) (hT : τ N ω = (T : WithTop ℝ≥0))
    (hcount : SwitchingCount.count τ T ω = N)
    (hp : Measurable (fun t => SwitchingLabel.process τ ι t ω))
    (hL : ∀ i, Integrable (fun t => L i t ω) (timeMeasure_T T)) :
    (∫ t, L (SwitchingLabel.process τ ι t ω) t ω ∂timeMeasure_T T) =
      ∑ j ∈ Finset.range N,
        (CIRCycleOccupation.primitive (L (ι j ω)) ((τ (j + 1) ω).untopD 0) ω -
          CIRCycleOccupation.primitive (L (ι j ω)) ((τ j ω).untopD 0) ω) := by
  have hmon : Monotone (fun n => τ (n + 1) ω) :=
    fun n m hnm => hmono (Nat.add_le_add_right hnm 1)
  rw [integral_process_of_count ι L hmon hnoacc N T hcount hp hL]
  have heN : FiniteHoldingPartition.endpoint τ T N ω = T := by
    rw [endpoint_eq_finiteTime hzero hmono hT le_rfl, hT, WithTop.untopD_coe]
  rw [heN, Ioc_self, setIntegral_empty, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j + 1 ≤ N := Nat.le_of_lt_succ (Nat.succ_lt_succ (Finset.mem_range.mp hj))
  have hs := FiniteSwitchingIto.primitive_sub
    (FiniteHoldingPartition.endpoint_monotone hmon T (Nat.le_succ j))
    (FiniteHoldingPartition.endpoint_le τ T (j + 1) ω) (hL (ι j ω))
  dsimp only at hs
  rw [← hs, endpoint_eq_finiteTime hzero hmono hT (Nat.le_trans (Nat.le_succ j) hjN),
    endpoint_eq_finiteTime hzero hmono hT hjN]
  rfl

end ItoPort.SequentialHoldingReward
