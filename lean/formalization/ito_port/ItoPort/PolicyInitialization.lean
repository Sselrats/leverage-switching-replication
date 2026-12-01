import ItoPort.CIRSwitchingControl
import ItoPort.FiniteChainHysteresis
import Mathlib.Tactic.Ring

/-!
# Finite time-zero initialization of actual admissible policies

Every positive index in the prepended finite path is a genuine label change
at time zero. All original indices, including original switches at zero, are
retained afterwards. The post-intervention process is unchanged on one common
probability-one event; the actual count increases by the deterministic prefix
length. Thus initialization has its actual finite switching charge.
-/

noncomputable section

namespace ItoPort.PolicyInitialization

open MeasureTheory ProbabilityTheory Set Filter
open CIRSwitchingControl
open scoped NNReal Topology

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [MeasurableSpace Label] {𝓕 : Filtration ℝ≥0 mΩ} {i j : Label}

def prependTimes (m : ℕ) (τ : ℕ → Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) :
    WithTop ℝ≥0 :=
  if n ≤ m then 0 else τ (n - m) ω

def prependLabels (m : ℕ) (v : ℕ → Label) (ι : ℕ → Ω → Label) (n : ℕ) (ω : Ω) :
    Label :=
  if n ≤ m then v n else ι (n - m) ω

theorem prependTimes_stopping (p : Policy (μ := μ) 𝓕 j) (m n : ℕ) (_hn : 1 ≤ n) :
    IsStoppingTime 𝓕 (prependTimes m p.times n) := by
  by_cases hnm : n ≤ m
  · have he : prependTimes m p.times n = fun _ => (0 : WithTop ℝ≥0) := by
      funext ω
      simp only [prependTimes, hnm, ite_true]
    rw [he]
    exact isStoppingTime_const 𝓕 (0 : ℝ≥0)
  · have he : prependTimes m p.times n = p.times (n - m) := by
      funext ω
      simp only [prependTimes, hnm, ite_false]
    rw [he]
    exact p.stopping (n - m) (by omega)

theorem prependLabels_measurable (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (n : ℕ) (hn : 1 ≤ n) :
    Measurable[(prependTimes_stopping p m n hn).measurableSpace]
      (prependLabels m v p.labels n) := by
  by_cases hnm : n ≤ m
  · have he : prependLabels m v p.labels n = fun _ => v n := by
      funext ω
      simp only [prependLabels, hnm, ite_true]
    rw [he]
    exact measurable_const
  · have he : prependTimes m p.times n = p.times (n - m) := by
      funext ω
      simp only [prependTimes, hnm, ite_false]
    have hl := p.label_measurable (n - m) (by omega)
    have hlab : prependLabels m v p.labels n = p.labels (n - m) := by
      funext ω
      simp only [prependLabels, hnm, ite_false]
    rw [hlab]
    exact hl.mono ((p.stopping (n - m) (by omega)).measurableSpace_mono
      (prependTimes_stopping p m n hn) (fun ω => by rw [he])) le_rfl

theorem prependTimes_monotone (p : Policy (μ := μ) 𝓕 j) (m : ℕ) {ω : Ω}
    (hp : Monotone (fun n => p.times (n + 1) ω)) :
    Monotone (fun n => prependTimes m p.times (n + 1) ω) := by
  intro n k hnk
  by_cases hn : n + 1 ≤ m
  · simp only [prependTimes, hn, ite_true]
    exact bot_le
  · have hk : ¬ k + 1 ≤ m := by omega
    simp only [prependTimes, hn, hk, ite_false]
    have h := hp (show n + 1 - m - 1 ≤ k + 1 - m - 1 by omega)
    simpa only [show n + 1 - m - 1 + 1 = n + 1 - m by omega,
      show k + 1 - m - 1 + 1 = k + 1 - m by omega] using h

theorem prependTimes_noAccumulation {τ : ℕ → Ω → WithTop ℝ≥0} (m : ℕ) {ω : Ω}
    (h : SwitchingCount.NoAccumulation τ ω) :
    SwitchingCount.NoAccumulation (prependTimes m τ) ω := by
  intro T
  obtain ⟨K, hK⟩ := h T
  refine ⟨m + K, fun n hn => ?_⟩
  have hnm : ¬ n + 1 ≤ m := by omega
  simp only [prependTimes, hnm, ite_false]
  have heq : n + 1 - m = (n - m) + 1 := by omega
  rw [heq]
  exact hK (n - m) (by omega)

/-- Prepend exactly `m` nontrivial deterministic label changes at zero.
`v 0` is the new prescribed initial label and `v m` is the old initial label. -/
def prepend (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) :
    Policy (μ := μ) 𝓕 i where
  times := prependTimes m p.times
  labels := prependLabels m v p.labels
  initial_time := by intro ω; simp [prependTimes]
  initial_label := by intro ω; simpa only [prependLabels, Nat.zero_le, ite_true] using h0
  stopping := prependTimes_stopping p m
  label_measurable := prependLabels_measurable p m v
  ordered := p.ordered.mono (fun _ hp => prependTimes_monotone p m hp)
  no_accumulation := p.no_accumulation.mono (fun _ hp => prependTimes_noAccumulation m hp)
  changes_label := by
    filter_upwards [p.changes_label] with ω hp n hn
    by_cases hprefix : n + 1 ≤ m
    · simp only [prependLabels, hprefix, show n ≤ m by omega, ite_true]
      exact hstep n (by omega)
    · have hnfinite : p.times (n + 1 - m) ω < ⊤ := by
        simpa only [prependTimes, hprefix, ite_false] using hn
      by_cases hboundary : n = m
      · subst n
        simp only [prependLabels, hprefix, ite_false, le_refl, ite_true,
          Nat.add_sub_cancel_left]
        have hc := hp 0 (by simpa using hnfinite)
        simpa only [zero_add, p.initial_label ω, hm] using hc
      · have hnold : ¬ n ≤ m := by omega
        have heq : n + 1 - m = (n - m) + 1 := by omega
        simp only [prependLabels, hprefix, hnold, ite_false, heq]
        exact hp (n - m) (by simpa only [heq] using hnfinite)

/-- Actual index counting retains the entire prefix, even at horizon zero. -/
theorem count_prependTimes (p : Policy (μ := μ) 𝓕 j) (m : ℕ) {ω : Ω}
    (hmono : Monotone (fun n => p.times (n + 1) ω))
    (hno : SwitchingCount.NoAccumulation p.times ω) (T : ℝ≥0) :
    SwitchingCount.count (prependTimes m p.times) T ω =
      m + SwitchingCount.count p.times T ω := by
  have heq : SwitchingCount.indices (prependTimes m p.times) T ω =
      Set.Ioc 0 (m + SwitchingCount.count p.times T ω) := by
    ext n
    by_cases hn : n ≤ m
    · simp only [SwitchingCount.indices, prependTimes, hn, ite_true, Set.mem_ofPred_eq,
        Set.mem_Ioc]
      have hzero : (0 : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := bot_le
      simp only [hzero, and_true]
      omega
    · have hpos : 1 ≤ n - m := by omega
      have hiff : p.times (n - m) ω ≤ (T : WithTop ℝ≥0) ↔
          n - m ≤ SwitchingCount.count p.times T ω := by
        have hi : n - m ∈ SwitchingCount.indices p.times T ω ↔
            n - m ∈ Set.Ioc 0 (SwitchingCount.count p.times T ω) := by
          rw [SwitchingCount.indices_eq_Ioc hmono hno T]
        simpa only [SwitchingCount.indices, Set.mem_ofPred_eq, Set.mem_Ioc,
          hpos, show 0 < n - m by omega, true_and] using hi
      simp only [SwitchingCount.indices, prependTimes, hn, ite_false, Set.mem_ofPred_eq,
        Set.mem_Ioc, hiff]
      omega
  rw [SwitchingCount.count, heq, ← Finset.coe_Ioc, Set.ncard_coe_finset,
    Nat.card_Ioc, Nat.sub_zero]

theorem prepend_count (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, SwitchingCount.count (prepend p m v h0 hm hstep).times T ω =
      m + SwitchingCount.count p.times T ω := by
  filter_upwards [p.ordered, p.no_accumulation] with ω ho hn T
  exact count_prependTimes p m ho hn T

/-- One common event preserves the full post-intervention process, including
all original switches at zero. Only the pre-intervention initial label changes. -/
theorem prepend_process (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, (prepend p m v h0 hm hstep).process T ω = p.process T ω := by
  filter_upwards [prepend_count p m v h0 hm hstep] with ω hc T
  change prependLabels m v p.labels
      (SwitchingCount.count (prepend p m v h0 hm hstep).times T ω) ω =
    p.labels (SwitchingCount.count p.times T ω) ω
  rw [hc]
  by_cases hcount : SwitchingCount.count p.times T ω = 0
  · simp only [hcount, add_zero, prependLabels, le_refl, ite_true, hm, p.initial_label ω]
  · have hnot : ¬ m + SwitchingCount.count p.times T ω ≤ m := by omega
    simp only [prependLabels, hnot, ite_false, Nat.add_sub_cancel_left]

theorem prepend_charge (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n) (cost : ℝ) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      cost * (SwitchingCount.count (prepend p m v h0 hm hstep).times T ω : ℝ) -
        cost * (SwitchingCount.count p.times T ω : ℝ) = cost * m := by
  filter_upwards [prepend_count p m v h0 hm hstep] with ω hc T
  rw [hc, Nat.cast_add]
  ring

omit [MeasurableSpace Label] in
/-- The prefix's bias contribution is the explicit initial-label defect. -/
theorem prefix_bias_defect (v : ℕ → Label) (m : ℕ) (h : Label → ℝ) :
    (∑ n ∈ Finset.range m, (h (v (n + 1)) - h (v n))) = h (v m) - h (v 0) :=
  Finset.sum_range_sub (fun n => h (v n)) m

theorem prepend_boundary_defect {State : Type*}
    (p : Policy (μ := μ) 𝓕 j) (m : ℕ) (v : ℕ → Label)
    (h0 : v 0 = i) (hm : v m = j) (hstep : ∀ n < m, v (n + 1) ≠ v n)
    (h : Label → State → ℝ) (X : ℝ≥0 → Ω → State) (x : State) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      h ((prepend p m v h0 hm hstep).process T ω) (X T ω) - h i x =
        (h (p.process T ω) (X T ω) - h j x) + (h j x - h i x) := by
  filter_upwards [prepend_process p m v h0 hm hstep] with ω he T
  rw [he]
  ring

/-- A single genuine switch transfers an arbitrary-label policy's initial condition. -/
def prependOne (p : Policy (μ := μ) 𝓕 j) (i : Label) (hij : j ≠ i) :
    Policy (μ := μ) 𝓕 i :=
  prepend p 1 (fun n => if n = 0 then i else j) (by simp) (by simp)
    (by
      intro n hn
      have hn0 : n = 0 := by omega
      simpa [hn0] using hij)

section FiniteChain

variable {N : ℕ} {X : ℝ≥0 → Ω → ℝ}

/-- Every real state belongs to at least one closed continuation region.
Choosing the first available lower inequality supplies the upper inequality. -/
theorem exists_continuation_label (u w : Fin N → ℝ) (hband : ∀ r, u r < w r) (x : ℝ) :
    ∃ k : Fin (N + 1), FiniteChainHysteresis.ContinuationClosed u w k x := by
  classical
  have hex : ∃ n : ℕ, ∀ hn : n < N, u ⟨n, hn⟩ ≤ x :=
    ⟨N, fun hn => (Nat.lt_irrefl N hn).elim⟩
  have hnN : Nat.find hex ≤ N := Nat.find_min' hex (fun hn => (Nat.lt_irrefl N hn).elim)
  let k : Fin (N + 1) := ⟨Nat.find hex, by omega⟩
  refine ⟨k, ?_, ?_⟩
  · intro r hr
    have hv : Nat.find hex = r.val := congrArg (fun q : Fin (N + 1) => q.val) hr
    have hn : Nat.find hex < N := hv.symm ▸ r.isLt
    have he : (⟨Nat.find hex, hn⟩ : Fin N) = r := Fin.ext hv
    simpa only [he] using Nat.find_spec hex hn
  · intro r hr
    have hv : Nat.find hex = r.val + 1 := congrArg (fun q : Fin (N + 1) => q.val) hr
    have hnot := Nat.find_min hex (show r.val < Nat.find hex by omega)
    have hx : ¬ u r ≤ x := by
      intro h
      apply hnot
      intro hrr
      have he : (⟨r.val, hrr⟩ : Fin N) = r := Fin.ext rfl
      simpa only [he] using h
    exact (lt_of_not_ge hx).le.trans (hband r).le

/-- Keep an already aligned prescribed label; otherwise choose a proved
continuation label for the deterministic initial state. -/
def alignedLabel (u w : Fin N → ℝ) (hband : ∀ r, u r < w r)
    (x : ℝ) (initial : Fin (N + 1)) : Fin (N + 1) := by
  classical
  exact if FiniteChainHysteresis.ContinuationClosed u w initial x then initial
    else (exists_continuation_label u w hband x).choose

theorem alignedLabel_spec (u w : Fin N → ℝ) (hband : ∀ r, u r < w r)
    (x : ℝ) (initial : Fin (N + 1)) :
    FiniteChainHysteresis.ContinuationClosed u w (alignedLabel u w hband x initial) x := by
  classical
  by_cases hi : FiniteChainHysteresis.ContinuationClosed u w initial x
  · simp only [alignedLabel, hi, ite_true]
  · simpa only [alignedLabel, hi, ite_false] using
      (exists_continuation_label u w hband x).choose_spec

theorem alignedLabel_of_aligned (u w : Fin N → ℝ) (hband : ∀ r, u r < w r)
    (x : ℝ) (initial : Fin (N + 1))
    (hi : FiniteChainHysteresis.ContinuationClosed u w initial x) :
    alignedLabel u w hband x initial = initial := by
  classical
  simp only [alignedLabel, hi, ite_true]

def stepCount (a b : Fin (N + 1)) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else a.val - b.val

/-- The monotone nearest-neighbor path, clamped at its destination. -/
def walk (a b : Fin (N + 1)) (n : ℕ) : Fin (N + 1) :=
  if a.val ≤ b.val then
    ⟨min (a.val + n) b.val, (min_le_right _ _).trans_lt b.isLt⟩
  else ⟨a.val - min n (a.val - b.val), (Nat.sub_le _ _).trans_lt a.isLt⟩

@[simp] theorem walk_zero (a b : Fin (N + 1)) : walk a b 0 = a := by
  apply Fin.ext
  by_cases hab : a.val ≤ b.val
  · simp [walk, hab]
  · simp [walk, hab]

theorem walk_end (a b : Fin (N + 1)) : walk a b (stepCount a b) = b := by
  apply Fin.ext
  by_cases hab : a.val ≤ b.val
  · simp only [walk, stepCount, hab, ite_true, Fin.val_mk]
    have he : a.val + (b.val - a.val) = b.val := by omega
    simp only [he, min_self]
  · simp only [walk, stepCount, hab, ite_false, Fin.val_mk, min_self]
    omega

theorem walk_adjacent (a b : Fin (N + 1)) {n : ℕ} (hn : n < stepCount a b) :
    (walk a b (n + 1)).val = (walk a b n).val + 1 ∨
      (walk a b n).val = (walk a b (n + 1)).val + 1 := by
  by_cases hab : a.val ≤ b.val
  · simp only [stepCount, hab, ite_true] at hn
    have h1 : a.val + n ≤ b.val := by omega
    have h2 : a.val + (n + 1) ≤ b.val := by omega
    simp only [walk, hab, ite_true, Fin.val_mk, min_eq_left h1, min_eq_left h2]
    exact Or.inl (by omega)
  · simp only [stepCount, hab, ite_false] at hn
    have h1 : n ≤ a.val - b.val := by omega
    have h2 : n + 1 ≤ a.val - b.val := by omega
    simp only [walk, hab, ite_false, Fin.val_mk, min_eq_left h1, min_eq_left h2]
    exact Or.inr (by omega)

theorem walk_changes (a b : Fin (N + 1)) (n : ℕ) (hn : n < stepCount a b) :
    walk a b (n + 1) ≠ walk a b n := by
  intro he
  have hv := congrArg Fin.val he
  rcases walk_adjacent a b hn with h | h <;> omega

theorem stepCount_le (a b : Fin (N + 1)) : stepCount a b ≤ N := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [stepCount]
  split <;> omega

@[simp] theorem stepCount_self (a : Fin (N + 1)) : stepCount a a = 0 := by
  simp [stepCount]

/-- Actual aligned finite-chain policy, packaged in the paper's admissible class.
In particular its no-accumulation and nontrivial-jump fields are proved. -/
def alignedChainPolicy (u w : Fin N → ℝ) (k : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, FiniteChainHysteresis.ContinuationClosed u w k (X 0 ω)) :
    Policy (μ := μ) 𝓕 k where
  times := FiniteChainHysteresis.times X u w (fun _ => k)
  labels := FiniteChainHysteresis.labels X u w (fun _ => k)
  initial_time := FiniteChainHysteresis.times_zero _ _ _
  initial_label := fun _ => rfl
  stopping := fun n _ => FiniteChainHysteresis.times_isStoppingTime u w _ hX hcont
    measurable_const n
  label_measurable := fun n _ => FiniteChainHysteresis.labels_measurable_at u w _ hX hcont
    measurable_const n
  ordered := ae_of_all _ (fun ω _ _ h =>
    FiniteChainHysteresis.times_mono u w _ ω (Nat.add_le_add_right h 1))
  no_accumulation := ae_of_all _ (fun ω =>
    FiniteChainHysteresis.noAccumulation u w _ hsep hband hcont (hinit ω))
  changes_label := by
    filter_upwards with ω n hn
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hn.ne
    rcases FiniteChainHysteresis.switch_adjacent u w (fun _ => k) hsep hband hcont
      (hinit ω) ht.symm with ⟨r, hbefore, _, hafter⟩ | ⟨r, hbefore, _, hafter⟩
    · rw [hbefore, hafter]
      intro he
      have hv := congrArg Fin.val he
      change r.val + 1 = r.val at hv
      omega
    · rw [hbefore, hafter]
      intro he
      have hv := congrArg Fin.val he
      change r.val = r.val + 1 at hv
      omega

/-- The aligned tail policy chosen for the actual deterministic initial state. -/
def alignedTail (u w : Fin N → ℝ) (x : ℝ) (initial : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hx : ∀ ω, X 0 ω = x) :
    Policy (μ := μ) 𝓕 (alignedLabel u w hband x initial) :=
  alignedChainPolicy u w _ hsep hband hX hcont
    (fun ω => by rw [hx ω]; exact alignedLabel_spec u w hband x initial)

/-- An actual admissible policy from any prescribed initial mode, with a
deterministic adjacent initialization of at most `N` switches at zero. -/
def initializedChainPolicy (u w : Fin N → ℝ) (x : ℝ) (initial : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hx : ∀ ω, X 0 ω = x) : Policy (μ := μ) 𝓕 initial :=
  prepend (alignedTail u w x initial hsep hband hX hcont hx)
    (stepCount initial (alignedLabel u w hband x initial))
    (walk initial (alignedLabel u w hband x initial))
    (walk_zero _ _) (walk_end _ _) (walk_changes _ _)

theorem initialized_process_eq_tail (u w : Fin N → ℝ) (x : ℝ) (initial : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hx : ∀ ω, X 0 ω = x) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      (initializedChainPolicy (μ := μ) u w x initial hsep hband hX hcont hx).process T ω =
        (alignedTail (μ := μ) u w x initial hsep hband hX hcont hx).process T ω :=
  prepend_process _ _ _ _ _ _

theorem initialized_count (u w : Fin N → ℝ) (x : ℝ) (initial : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hx : ∀ ω, X 0 ω = x) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      SwitchingCount.count
          (initializedChainPolicy (μ := μ) u w x initial hsep hband hX hcont hx).times T ω =
        stepCount initial (alignedLabel u w hband x initial) +
          SwitchingCount.count
            (alignedTail (μ := μ) u w x initial hsep hband hX hcont hx).times T ω :=
  prepend_count _ _ _ _ _ _

theorem initialized_charge_le (u w : Fin N → ℝ) (x : ℝ) (initial : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hx : ∀ ω, X 0 ω = x) {cost : ℝ} (hcost : 0 ≤ cost) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      cost * (SwitchingCount.count
        (initializedChainPolicy (μ := μ) u w x initial hsep hband hX hcont hx).times T ω : ℝ) -
      cost * (SwitchingCount.count
        (alignedTail (μ := μ) u w x initial hsep hband hX hcont hx).times T ω : ℝ) ≤ cost * N := by
  filter_upwards [initialized_count u w x initial hsep hband hX hcont hx] with ω hc T
  rw [hc, Nat.cast_add]
  have hm : (stepCount initial (alignedLabel u w hband x initial) : ℝ) ≤ N := by
    exact_mod_cast stepCount_le initial (alignedLabel u w hband x initial)
  nlinarith

theorem initialization_empty_of_aligned (u w : Fin N → ℝ) (hband : ∀ r, u r < w r)
    (x : ℝ) (initial : Fin (N + 1))
    (hi : FiniteChainHysteresis.ContinuationClosed u w initial x) :
    stepCount initial (alignedLabel u w hband x initial) = 0 := by
  rw [alignedLabel_of_aligned u w hband x initial hi, stepCount_self]

/-- Initialization is complete before the process is evaluated: its actual
post-intervention label obeys the strict continuation inequalities even at zero. -/
theorem initialized_occupied_region (u w : Fin N → ℝ) (x : ℝ)
    (initial : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hx : ∀ ω, X 0 ω = x) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, FiniteChainHysteresis.ContinuationOpen u w
      ((initializedChainPolicy (μ := μ) u w x initial hsep hband hX hcont hx).process T ω)
      (X T ω) := by
  filter_upwards [initialized_process_eq_tail u w x initial hsep hband hX hcont hx] with ω he T
  rw [he]
  exact FiniteChainHysteresis.occupied_region u w
    (fun _ => alignedLabel u w hband x initial) hsep hband hcont
    (by rw [hx ω]; exact alignedLabel_spec u w hband x initial) T

/-- Direct specialization to the already constructed CIR process. It uses
only the proved continuity, adaptedness and deterministic initial state of `S`;
neither recurrence nor expected switch counts are inputs. -/
def initializedCIRPolicy [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
    (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (u w : Fin N → ℝ) (initial : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s < u r) (hband : ∀ r, u r < w r) :
    Policy (μ := μ)
      (MathFin.ItoIntegralProcessLocalMartingaleGeneral.augFiltration (μ := μ) hBmeas)
      initial :=
  initializedChainPolicy u w x initial hsep hband S.adapted S.continuous S.initial

end FiniteChain

end ItoPort.PolicyInitialization
