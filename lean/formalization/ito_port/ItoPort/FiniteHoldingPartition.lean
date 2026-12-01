import ItoPort.SwitchingTelescoping
import ItoPort.StoppingApproximation
import MathFin.Foundations.ItoIntegralL2
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual finite-index holding intervals

Index zero starts at time zero independently of the dummy `τ 0`. Positive
indices are capped at the prescribed horizon. The genuine time integral of
the first-`m`-index label process splits over these intervals. Endpoints are
discarded only in the Lebesgue time integral: their indexed jumps are retained
in the separate finite telescope, including simultaneous and time-zero jumps.
-/

noncomputable section
namespace ItoPort.FiniteHoldingPartition

open MeasureTheory Set
open MathFin.ItoIntegralL2
open scoped NNReal

variable {Ω Label : Type*}

def startTime (τ : ℕ → Ω → WithTop ℝ≥0) (j : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  if j = 0 then 0 else τ j ω

def endpoint (τ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (j : ℕ) (ω : Ω) : ℝ≥0 :=
  StoppingApproximation.cap T (startTime τ j) ω

@[simp] theorem startTime_zero (τ : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) :
    startTime τ 0 ω = 0 := by simp [startTime]

theorem startTime_pos (τ : ℕ → Ω → WithTop ℝ≥0) {j : ℕ} (hj : 1 ≤ j) (ω : Ω) :
    startTime τ j ω = τ j ω := by simp [startTime, show j ≠ 0 by omega]

@[simp] theorem endpoint_zero (τ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    endpoint τ T 0 ω = 0 := by
  apply WithTop.coe_injective
  rw [endpoint, StoppingApproximation.coe_cap, startTime_zero,
    min_eq_left (show (0 : WithTop ℝ≥0) ≤ T from zero_le)]
  rfl

theorem endpoint_le (τ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (j : ℕ) (ω : Ω) :
    endpoint τ T j ω ≤ T := StoppingApproximation.cap_le T _ ω

theorem startTime_monotone {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω)) :
    Monotone (fun j => startTime τ j ω) := by
  intro i j hij
  by_cases hi : i = 0
  · simp only [hi, startTime_zero]
    exact bot_le
  · have hi1 : 1 ≤ i := by omega
    have hj1 : 1 ≤ j := by omega
    change startTime τ i ω ≤ startTime τ j ω
    rw [startTime_pos τ hi1, startTime_pos τ hj1]
    have hh := hmono (Nat.sub_le_sub_right hij 1)
    simpa only [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1] using hh

theorem endpoint_monotone {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω)) (T : ℝ≥0) :
    Monotone (fun j => endpoint τ T j ω) := by
  intro i j hij
  apply WithTop.coe_le_coe.mp
  simp only [endpoint, StoppingApproximation.coe_cap]
  exact min_le_min_right _ (startTime_monotone hmono hij)

theorem endpoint_eq_eventTime {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) {T : ℝ≥0} {j : ℕ}
    (hj : j ≤ SwitchingCount.count τ T ω) :
    endpoint τ T j ω = SwitchingTelescoping.eventTime τ j ω := by
  by_cases hj0 : j = 0
  · simp [hj0]
  have hj1 : 1 ≤ j := by omega
  have he := SwitchingTelescoping.coe_eventTime_of_counted hmono hnoacc hj1 hj
  apply WithTop.coe_injective
  rw [endpoint, StoppingApproximation.coe_cap, startTime_pos τ hj1, ← he]
  exact min_eq_left (WithTop.coe_le_coe.mpr
    (SwitchingTelescoping.eventTime_le_horizon hmono hnoacc hj))

theorem endpoint_eq_horizon_of_count_lt {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) {T : ℝ≥0} {j : ℕ}
    (hj : SwitchingCount.count τ T ω < j) : endpoint τ T j ω = T := by
  have hj1 : 1 ≤ j := by omega
  have hafter : (T : WithTop ℝ≥0) < τ j ω := by
    apply lt_of_not_ge
    intro hle
    have hh : j ∈ SwitchingCount.indices τ T ω := ⟨hj1, hle⟩
    rw [SwitchingCount.indices_eq_Ioc hmono hnoacc T] at hh
    exact (not_le_of_gt hj) hh.2
  apply WithTop.coe_injective
  rw [endpoint, StoppingApproximation.coe_cap, startTime_pos τ hj1, min_eq_right hafter.le]

private theorem switch_le_of_endpoint_lt {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    {T t : ℝ≥0} {j : ℕ} (hj : 1 ≤ j) (htT : t ≤ T)
    (hjt : endpoint τ T j ω < t) : τ j ω ≤ (t : WithTop ℝ≥0) := by
  have hh := WithTop.coe_lt_coe.mpr hjt
  rw [endpoint, StoppingApproximation.coe_cap, startTime_pos τ hj] at hh
  rcases min_lt_iff.mp hh with hh | hh
  · exact hh.le
  · exact False.elim ((not_lt_of_ge (WithTop.coe_le_coe.mpr htT)) hh)

theorem label_on_open_interval {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω)
    {m j : ℕ} (hj : j < m) {T t : ℝ≥0}
    (ht : t ∈ Ioo (endpoint τ T j ω) (endpoint τ T (j + 1) ω)) :
    SwitchingLabel.truncatedProcess τ ι m t ω = ι j ω := by
  have htT : t ≤ T := ht.2.le.trans (endpoint_le τ T (j + 1) ω)
  have hlow : j ≤ SwitchingCount.count τ t ω := by
    by_cases hj0 : j = 0
    · simp [hj0]
    have hj1 : 1 ≤ j := by omega
    have hh : j ∈ SwitchingCount.indices τ t ω :=
      ⟨hj1, switch_le_of_endpoint_lt hj1 htT ht.1⟩
    rw [SwitchingCount.indices_eq_Ioc hmono hnoacc t] at hh
    exact hh.2
  have hhigh : SwitchingCount.count τ t ω ≤ j := by
    by_contra hn
    have hn' : j + 1 ≤ SwitchingCount.count τ t ω := by omega
    have hh : j + 1 ∈ SwitchingCount.indices τ t ω := by
      rw [SwitchingCount.indices_eq_Ioc hmono hnoacc t]
      exact ⟨by omega, hn'⟩
    have hcap : endpoint τ T (j + 1) ω ≤ t := by
      apply WithTop.coe_le_coe.mp
      rw [endpoint, StoppingApproximation.coe_cap, startTime_pos τ (by omega)]
      exact (min_le_left _ _).trans hh.2
    exact (not_lt_of_ge hcap) ht.2
  rw [SwitchingLabel.truncatedProcess_eq_min ι hmono hnoacc,
    le_antisymm hhigh hlow, min_eq_left hj.le]

theorem label_on_final_interval {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω)
    {m : ℕ} {T t : ℝ≥0} (ht : t ∈ Ioc (endpoint τ T m ω) T) :
    SwitchingLabel.truncatedProcess τ ι m t ω = ι m ω := by
  have hm : m ≤ SwitchingCount.count τ t ω := by
    by_cases hm0 : m = 0
    · simp [hm0]
    have hm1 : 1 ≤ m := by omega
    have hh : m ∈ SwitchingCount.indices τ t ω :=
      ⟨hm1, switch_le_of_endpoint_lt hm1 ht.2 ht.1⟩
    rw [SwitchingCount.indices_eq_Ioc hmono hnoacc t] at hh
    exact hh.2
  rw [SwitchingLabel.truncatedProcess_eq_min ι hmono hnoacc, min_eq_right hm]

private theorem setIntegral_split {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c)
    {f : ℝ≥0 → ℝ} (hf : IntegrableOn f (Ioc a c) timeMeasure) :
    (∫ t in Ioc a c, f t ∂timeMeasure) =
      (∫ t in Ioc a b, f t ∂timeMeasure) + ∫ t in Ioc b c, f t ∂timeMeasure := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union (Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge ha.2) hb.1))
    measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right hbc))
    (hf.mono_set (Ioc_subset_Ioc_left hab))

/-- Genuine additivity over all capped holding intervals, even when adjacent
endpoints coincide. -/
theorem integral_partition (s : ℕ → ℝ≥0) (hs : Monotone s) (hs0 : s 0 = 0)
    (m : ℕ) (T : ℝ≥0) (hmT : s m ≤ T)
    (f : ℝ≥0 → ℝ) (hf : IntegrableOn f (Ioc 0 T) timeMeasure) :
    (∫ t in Ioc 0 T, f t ∂timeMeasure) =
      (∑ j ∈ Finset.range m, ∫ t in Ioc (s j) (s (j + 1)), f t ∂timeMeasure) +
        ∫ t in Ioc (s m) T, f t ∂timeMeasure := by
  induction m with
  | zero => simp [hs0]
  | succ m ih =>
    rw [ih ((hs (Nat.le_succ m)).trans hmT), Finset.sum_range_succ]
    have hh := setIntegral_split (hs (Nat.le_succ m)) hmT
      (hf.mono_set (Ioc_subset_Ioc_left (show 0 ≤ s m from bot_le)))
    rw [hh]
    ring

private theorem ae_ne_right (b : ℝ≥0) : ∀ᵐ t ∂timeMeasure, t ≠ b := by
  rw [ae_iff]
  simpa using timeMeasure_singleton b

/-- Actual truncated-label time integral equals the literal sum of the
indexed mode integrals over capped holding intervals. -/
theorem integral_truncatedProcess {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) (L : Label → ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (m : ℕ) (T : ℝ≥0)
    (hI : IntegrableOn (fun t => L (SwitchingLabel.truncatedProcess τ ι m t ω) t ω)
      (Ioc 0 T) timeMeasure) :
    (∫ t in Ioc 0 T, L (SwitchingLabel.truncatedProcess τ ι m t ω) t ω ∂timeMeasure) =
      (∑ j ∈ Finset.range m,
        ∫ t in Ioc (endpoint τ T j ω) (endpoint τ T (j + 1) ω), L (ι j ω) t ω ∂timeMeasure) +
        ∫ t in Ioc (endpoint τ T m ω) T, L (ι m ω) t ω ∂timeMeasure := by
  rw [integral_partition (fun j => endpoint τ T j ω) (endpoint_monotone hmono T)
    (endpoint_zero τ T ω) m T (endpoint_le τ T m ω) _ hI]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_ne_right (endpoint τ T (j + 1) ω))] with t ht hne
    rw [label_on_open_interval ι hmono hnoacc (Finset.mem_range.mp hj)
      ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [label_on_final_interval ι hmono hnoacc ht]

/-- A fixed number of capped mode increments, with zero-length intervals
retained. This uses a deterministic index bound, suitable for finite optional
sampling sums. -/
def cappedHoldingSum {State : Type*} (τ : ℕ → Ω → WithTop ℝ≥0)
    (ι : ℕ → Ω → Label) (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ)
    (m : ℕ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range m,
    (h (ι j ω) (X (endpoint τ T (j + 1) ω) ω) -
      h (ι j ω) (X (endpoint τ T j ω) ω))) +
    (h (ι m ω) (X T ω) - h (ι m ω) (X (endpoint τ T m ω) ω))

/-- The actual finite-index telescope expressed with exactly `m` capped
holding intervals. Jumps after the horizon do not appear, whereas every
counted index, including coincident and time-zero indices, remains. -/
theorem capped_telescope {State : Type*} {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (m : ℕ) (T : ℝ≥0) :
    h (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) - h (ι 0 ω) (X 0 ω) =
      cappedHoldingSum τ ι X h m T ω +
        SwitchingTelescoping.truncatedJumpSum τ ι X h m T ω := by
  let n := min (SwitchingCount.count τ T ω) m
  have hnM : n ≤ m := min_le_right _ _
  have hnN : n ≤ SwitchingCount.count τ T ω := min_le_left _ _
  have after {j : ℕ} (hj : n < j) (hjm : j ≤ m) :
      endpoint τ T j ω = T := by
    apply endpoint_eq_horizon_of_count_lt hmono hnoacc
    dsimp [n] at hj
    omega
  have ht := SwitchingTelescoping.finite_telescope
    (fun j t => h (ι (min j n) ω) (X t ω)) (fun j => endpoint τ T j ω) m T
  have hsum : (∑ j ∈ Finset.range m,
      (h (ι (min j n) ω) (X (endpoint τ T (j + 1) ω) ω) -
        h (ι (min j n) ω) (X (endpoint τ T j ω) ω))) =
      ∑ j ∈ Finset.range m,
      (h (ι j ω) (X (endpoint τ T (j + 1) ω) ω) -
        h (ι j ω) (X (endpoint τ T j ω) ω)) := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjn : j ≤ n
    · rw [min_eq_left hjn]
    · rw [after (by omega) (Finset.mem_range.mp hj).le,
        after (by omega) (by have := Finset.mem_range.mp hj; omega)]
      simp
  have hlast : h (ι (min m n) ω) (X T ω) -
      h (ι (min m n) ω) (X (endpoint τ T m ω) ω) =
      h (ι m ω) (X T ω) - h (ι m ω) (X (endpoint τ T m ω) ω) := by
    by_cases hmn : m ≤ n
    · rw [min_eq_left hmn]
    · rw [after (by omega) le_rfl]
      simp
  have hjump : (∑ j ∈ Finset.Ioc 0 m,
      (h (ι (min j n) ω) (X (endpoint τ T j ω) ω) -
        h (ι (min (j - 1) n) ω) (X (endpoint τ T j ω) ω))) =
      SwitchingTelescoping.prefixJumpSum τ ι X h n ω := by
    rw [SwitchingTelescoping.prefixJumpSum]
    calc
      _ = ∑ j ∈ Finset.Ioc 0 n,
          (h (ι (min j n) ω) (X (endpoint τ T j ω) ω) -
            h (ι (min (j - 1) n) ω) (X (endpoint τ T j ω) ω)) := by
        symm
        apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right hnM)
        intro j hj hjn
        have hnj : n < j := by
          have hj0 := (Finset.mem_Ioc.mp hj).1
          have := Finset.mem_Ioc.not.mp hjn
          omega
        rw [min_eq_right hnj.le, min_eq_right (by omega : n ≤ j - 1), sub_self]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjn := (Finset.mem_Ioc.mp hj).2
        rw [min_eq_left hjn, min_eq_left (by omega : j - 1 ≤ n),
          endpoint_eq_eventTime hmono hnoacc (hjn.trans hnN)]
        rfl
  rw [hsum, hlast, hjump] at ht
  rw [SwitchingLabel.truncatedProcess_eq_min ι hmono hnoacc,
    SwitchingTelescoping.truncated_jumpSum_eq_prefix ι X h hmono hnoacc]
  simpa only [min_eq_right hnM, Nat.zero_min, endpoint_zero, cappedHoldingSum] using ht.symm

end ItoPort.FiniteHoldingPartition
