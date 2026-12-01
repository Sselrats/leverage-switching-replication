import ItoPort.SwitchingLabel
import Mathlib.Tactic.Ring

/-!
# Finite pathwise telescoping for actual switching indices

The holding terms use label `ι j` between the actual finite times of indices
`j` and `j + 1`, with index zero anchored at time zero independently of `τ 0`.
The final holding term ends at the prescribed horizon. Each intervention term
compares its two indexed labels at the same state and the same switch time.
Thus interventions at zero and simultaneous interventions are all retained;
their intervening holding terms are zero.

The algebra is proved for arbitrary real bias evaluations and state paths.
Separate lemmas verify that every retained switch time is finite, lies before
the horizon, and is ordered. Full and index-truncated identities use the actual
sets from `SwitchingCount` and the actual labels from `SwitchingLabel`.
No stochastic integral, Itô formula, or expectation identity is asserted.
-/

noncomputable section

namespace ItoPort.SwitchingTelescoping

open Set
open scoped NNReal

variable {Ω Label State : Type*}

/-- The finite time of a positive switch index. The fallback at infinity is
irrelevant for counted indices, as `coe_eventTime_of_counted` proves.
Index zero is always the initial time, independently of `τ 0`. -/
def eventTime (τ : ℕ → Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  if n = 0 then 0 else (τ n ω).untopD 0

@[simp] theorem eventTime_zero (τ : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) :
    eventTime τ 0 ω = 0 := by simp [eventTime]

theorem coe_eventTime_of_le {τ : ℕ → Ω → WithTop ℝ≥0} {n : ℕ}
    {ω : Ω} {T : ℝ≥0} (hn : 1 ≤ n)
    (hle : τ n ω ≤ (T : WithTop ℝ≥0)) :
    (eventTime τ n ω : WithTop ℝ≥0) = τ n ω := by
  have hn0 : n ≠ 0 := by omega
  cases he : τ n ω with
  | top => simp only [he, top_le_iff, WithTop.coe_ne_top] at hle
  | coe t =>
    simp only [eventTime, ite_eq_right hn0, he]
    rfl

theorem coe_eventTime_of_counted {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω)
    {T : ℝ≥0} {n : ℕ} (hn : 1 ≤ n) (hnT : n ≤ SwitchingCount.count τ T ω) :
    (eventTime τ n ω : WithTop ℝ≥0) = τ n ω := by
  have hmem : n ∈ SwitchingCount.indices τ T ω := by
    rw [SwitchingCount.indices_eq_Ioc hmono hnoacc T]
    exact ⟨by omega, hnT⟩
  exact coe_eventTime_of_le hn hmem.2

/-- All actual retained times, including the initial time, lie in `[0,T]`. -/
theorem eventTime_le_horizon {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω)
    {T : ℝ≥0} {n : ℕ} (hnT : n ≤ SwitchingCount.count τ T ω) :
    eventTime τ n ω ≤ T := by
  by_cases hn0 : n = 0
  · simp [hn0]
  have hn : 1 ≤ n := by omega
  have hmem : n ∈ SwitchingCount.indices τ T ω := by
    rw [SwitchingCount.indices_eq_Ioc hmono hnoacc T]
    exact ⟨by omega, hnT⟩
  apply WithTop.coe_le_coe.mp
  rw [coe_eventTime_of_counted hmono hnoacc hn hnT]
  exact hmem.2

theorem eventTime_monotoneOn {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (T : ℝ≥0) :
    MonotoneOn (fun n => eventTime τ n ω) (Set.Iic (SwitchingCount.count τ T ω)) := by
  intro n hn m hm hnm
  by_cases hn0 : n = 0
  · simp [hn0]
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  apply WithTop.coe_le_coe.mp
  rw [coe_eventTime_of_counted hmono hnoacc hn1 hn,
    coe_eventTime_of_counted hmono hnoacc hm1 hm]
  have hh := hmono (Nat.sub_le_sub_right hnm 1)
  change τ (n - 1 + 1) ω ≤ τ (m - 1 + 1) ω at hh
  simpa only [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hm1] using hh

/-- Each jump compares the two indexed biases at exactly the same state. -/
def switchJump (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  h (ι n ω) (X (eventTime τ n ω) ω) -
    h (ι (n - 1) ω) (X (eventTime τ n ω) ω)

/-- Holding changes through `m` switches, including the final `τ_m`-to-`T`
segment; when `m = 0` this is the single initial-label holding segment. -/
def holdingSum (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ)
    (m : ℕ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range m,
    (h (ι j ω) (X (eventTime τ (j + 1) ω) ω) -
      h (ι j ω) (X (eventTime τ j ω) ω))) +
    (h (ι m ω) (X T ω) - h (ι m ω) (X (eventTime τ m ω) ω))

def prefixJumpSum (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 m, switchJump τ ι X h n ω

/-- The actual jump sum of the policy retaining only its first `k` indices. -/
def truncatedJumpSum (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ)
    (k : ℕ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ n ∈ SwitchingCount.truncatedEvents τ k T ω, switchJump τ ι X h n ω

private theorem sum_Ioc_eq_sum_range_succ (f : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ Finset.Ioc 0 m, f n) = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), Finset.sum_range_succ, ih]

/-- The finite algebraic identity: holding and same-time jump increments
combine into the endpoint change. There are no differentiability hypotheses. -/
theorem finite_telescope (V : ℕ → ℝ≥0 → ℝ) (s : ℕ → ℝ≥0)
    (m : ℕ) (T : ℝ≥0) :
    ((∑ j ∈ Finset.range m, (V j (s (j + 1)) - V j (s j))) +
      (V m T - V m (s m))) +
      (∑ n ∈ Finset.Ioc 0 m, (V n (s n) - V (n - 1) (s n))) =
        V m T - V 0 (s 0) := by
  rw [sum_Ioc_eq_sum_range_succ]
  simp only [Nat.add_sub_cancel]
  have hsum :
      (∑ j ∈ Finset.range m, (V j (s (j + 1)) - V j (s j))) +
        (∑ j ∈ Finset.range m, (V (j + 1) (s (j + 1)) - V j (s (j + 1)))) =
          V m (s m) - V 0 (s 0) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ j ∈ Finset.range m, (V (j + 1) (s (j + 1)) - V j (s j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = V m (s m) - V 0 (s 0) := Finset.sum_range_sub (fun j => V j (s j)) m
  calc
    _ = ((∑ j ∈ Finset.range m, (V j (s (j + 1)) - V j (s j))) +
        (∑ j ∈ Finset.range m, (V (j + 1) (s (j + 1)) - V j (s (j + 1))))) +
          (V m T - V m (s m)) := by ring
    _ = V m T - V 0 (s 0) := by rw [hsum]; ring

/-- Actual switch-state evaluations specialize the proved finite algebra. -/
theorem prefix_telescope (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ)
    (m : ℕ) (T : ℝ≥0) (ω : Ω) :
    holdingSum τ ι X h m T ω + prefixJumpSum τ ι X h m ω =
      h (ι m ω) (X T ω) - h (ι 0 ω) (X 0 ω) := by
  simpa only [holdingSum, prefixJumpSum, switchJump, eventTime_zero] using
    finite_telescope (fun j t => h (ι j ω) (X t ω)) (fun j => eventTime τ j ω) m T

theorem full_jumpSum_eq_prefix {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (T : ℝ≥0) :
    SwitchingCount.jumpSum τ (switchJump τ ι X h) T ω =
      prefixJumpSum τ ι X h (SwitchingCount.count τ T ω) ω :=
  SwitchingCount.jumpSum_eq_prefix hmono hnoacc (switchJump τ ι X h) T

/-- The terminal bias of the actual full switching-label process decomposes
into its holding changes and every intervention jump, including at zero. -/
theorem full_telescope {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (T : ℝ≥0) :
    h (SwitchingLabel.process τ ι T ω) (X T ω) - h (ι 0 ω) (X 0 ω) =
      holdingSum τ ι X h (SwitchingCount.count τ T ω) T ω +
        SwitchingCount.jumpSum τ (switchJump τ ι X h) T ω := by
  rw [full_jumpSum_eq_prefix ι X h hmono hnoacc T]
  exact (prefix_telescope τ ι X h (SwitchingCount.count τ T ω) T ω).symm

theorem truncated_jumpSum_eq_prefix {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (k : ℕ) (T : ℝ≥0) :
    truncatedJumpSum τ ι X h k T ω =
      prefixJumpSum τ ι X h (min (SwitchingCount.count τ T ω) k) ω := by
  rw [truncatedJumpSum, SwitchingCount.truncatedEvents_eq_Ioc hmono hnoacc]
  rfl

/-- Genuine first-`k`-index truncation uses `m = min N_T k`; it is not a
time-stop at `τ k`, which can retain additional coincident interventions. -/
theorem truncated_telescope {τ : ℕ → Ω → WithTop ℝ≥0}
    (ι : ℕ → Ω → Label) (X : ℝ≥0 → Ω → State) (h : Label → State → ℝ) {ω : Ω}
    (hmono : Monotone (fun n : ℕ => τ (n + 1) ω))
    (hnoacc : SwitchingCount.NoAccumulation τ ω) (k : ℕ) (T : ℝ≥0) :
    h (SwitchingLabel.truncatedProcess τ ι k T ω) (X T ω) - h (ι 0 ω) (X 0 ω) =
      holdingSum τ ι X h (min (SwitchingCount.count τ T ω) k) T ω +
        truncatedJumpSum τ ι X h k T ω := by
  rw [SwitchingLabel.truncatedProcess_eq_min ι hmono hnoacc,
    truncated_jumpSum_eq_prefix ι X h hmono hnoacc]
  exact (prefix_telescope τ ι X h (min (SwitchingCount.count τ T ω) k) T ω).symm

end ItoPort.SwitchingTelescoping
