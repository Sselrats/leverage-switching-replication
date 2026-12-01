import ItoPort.CIRExitTimes
import ItoPort.SwitchingCount
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Actual sequential threshold hitting policies

The first hit of a closed target after a possibly infinite stopping time is
constructed from `MeasureTheory.hittingAfter`. Its stopping-time property is
proved for continuous adapted real paths using a closed relation over a
compact time window. No right-continuity or completion of the filtration is
needed, and no finite hitting or recurrence property is assumed.

Sequential singleton targets produce actual nondecreasing stopping times.
When consecutive targets have a fixed positive separation, continuity rules
out bounded infinite sequences of hits. Thus the resulting positive-index
intervention count is pathwise finite on every finite horizon. A first hit
at zero is allowed, and a hit that never occurs is assigned infinity.
-/

noncomputable section

namespace ItoPort.ThresholdHittingPolicy

open MeasureTheory Set Filter
open scoped NNReal Topology

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- First hit at or after a random start; infinity remains absorbing. -/
def hitAfterStopping (X : ℝ≥0 → Ω → ℝ) (A : Set ℝ)
    (S : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  if S ω = ⊤ then ⊤ else hittingAfter X A ((S ω).untopD 0) ω

theorem hitAfterStopping_of_top (A : Set ℝ) {S : Ω → WithTop ℝ≥0}
    {ω : Ω} (hS : S ω = ⊤) : hitAfterStopping X A S ω = ⊤ := by
  simp [hitAfterStopping, hS]

theorem hitAfterStopping_of_coe (A : Set ℝ) {S : Ω → WithTop ℝ≥0}
    {ω : Ω} {a : ℝ≥0} (hS : S ω = (a : WithTop ℝ≥0)) :
    hitAfterStopping X A S ω = hittingAfter X A a ω := by
  simp only [hitAfterStopping, hS, WithTop.coe_ne_top, ite_false]
  rfl

theorem start_le_hitAfterStopping (A : Set ℝ) (S : Ω → WithTop ℝ≥0) (ω : Ω) :
    S ω ≤ hitAfterStopping X A S ω := by
  cases hS : S ω with
  | top => simp [hitAfterStopping, hS]
  | coe a =>
    rw [hitAfterStopping_of_coe A hS]
    exact le_hittingAfter ω

/-- Continuity and closedness make a finite infimum hit attained, also when
the initial time already belongs to the target. -/
theorem finite_hittingAfter_mem {A : Set ℝ} (hA : IsClosed A)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {a t : ℝ≥0} {ω : Ω} (hhit : hittingAfter X A a ω = (t : WithTop ℝ≥0)) :
    X t ω ∈ A := by
  classical
  have hex : ∃ s : ℝ≥0, a ≤ s ∧ X s ω ∈ A := by
    by_contra hn
    simp only [hittingAfter, ite_eq_right hn] at hhit
    exact WithTop.top_ne_coe hhit
  have hclosed : IsClosed {s : ℝ≥0 | a ≤ s ∧ X s ω ∈ A} :=
    isClosed_Ici.inter (hA.preimage (hcont ω))
  have hinf := hclosed.csInf_mem hex
    (show BddBelow {s : ℝ≥0 | a ≤ s ∧ X s ω ∈ A} from ⟨a, fun _ hs => hs.1⟩)
  have heq : sInf {s : ℝ≥0 | a ≤ s ∧ X s ω ∈ A} = t := by
    apply WithTop.coe_injective
    simpa only [hittingAfter, ite_eq_left hex] using hhit
  exact heq ▸ hinf.2

theorem finite_hitAfterStopping_mem {A : Set ℝ} (hA : IsClosed A)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (hhit : hitAfterStopping X A S ω = (t : WithTop ℝ≥0)) : X t ω ∈ A := by
  cases hS : S ω with
  | top =>
    rw [hitAfterStopping_of_top A hS] at hhit
    exact (WithTop.top_ne_coe hhit).elim
  | coe a =>
    rw [hitAfterStopping_of_coe A hS] at hhit
    exact finite_hittingAfter_mem hA hcont hhit

/-- Closed-horizon hitting is equivalent to a real hit between the random
start and the prescribed horizon. -/
theorem hitAfterStopping_le_iff {A : Set ℝ} (hA : IsClosed A)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (S : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    hitAfterStopping X A S ω ≤ (T : WithTop ℝ≥0) ↔
      ∃ t : ℝ≥0, S ω ≤ (t : WithTop ℝ≥0) ∧ t ≤ T ∧ X t ω ∈ A := by
  constructor
  · intro hle
    have hne : hitAfterStopping X A S ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hle
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    refine ⟨t, ?_, ?_, finite_hitAfterStopping_mem hA hcont ht.symm⟩
    · rw [ht]
      exact start_le_hitAfterStopping A S ω
    · rw [← ht] at hle
      exact WithTop.coe_le_coe.mp hle
  · rintro ⟨t, hSt, htT, hXt⟩
    cases hS : S ω with
    | top => simp only [hS, top_le_iff, WithTop.coe_ne_top] at hSt
    | coe a =>
      rw [hitAfterStopping_of_coe A hS]
      have hat : a ≤ t := WithTop.coe_le_coe.mp (hS ▸ hSt)
      exact (hittingAfter_le_of_mem hat hXt).trans (WithTop.coe_le_coe.mpr htT)

private theorem closed_window_hit {A : Set ℝ} (hA : IsClosed A) (T : ℝ≥0) :
    IsClosed {p : WithTop ℝ≥0 × C(Icc (0 : ℝ≥0) T, ℝ) |
      ∃ t : Icc (0 : ℝ≥0) T, p.1 ≤ (t.1 : WithTop ℝ≥0) ∧ p.2 t ∈ A} := by
  let C : Set ((WithTop ℝ≥0 × C(Icc (0 : ℝ≥0) T, ℝ)) × Icc (0 : ℝ≥0) T) :=
    {q | q.1.1 ≤ (q.2.1 : WithTop ℝ≥0) ∧ q.1.2 q.2 ∈ A}
  have hC : IsClosed C := by
    change IsClosed
      ({q : (WithTop ℝ≥0 × ContinuousMap (Icc (0 : ℝ≥0) T) ℝ) × Icc (0 : ℝ≥0) T |
        q.1.1 ≤ (q.2.1 : WithTop ℝ≥0)} ∩ {q | q.1.2 q.2 ∈ A})
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · apply hA.preimage
      exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hc := isClosedMap_fst_of_compactSpace C hC
  convert hc using 1
  ext p
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨(p, t), ht, rfl⟩
  · rintro ⟨⟨q, t⟩, ht, hq⟩
    cases hq
    exact ⟨t, ht⟩

section Stopping

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Closed-target hitting after an actual random stopping start is itself a
stopping time. Compact projection proves this without assuming debut. -/
theorem hitAfterStopping_isStoppingTime {A : Set ℝ} (hA : IsClosed A)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime 𝓕 S) :
    IsStoppingTime 𝓕 (hitAfterStopping X A S) := by
  intro T
  have hm : Measurable[𝓕 T] (fun ω => min (S ω) (T : WithTop ℝ≥0)) :=
    (hS.min_const T).measurable.mono
      ((hS.min_const T).measurableSpace_le_of_le_const (fun _ => min_le_right _ _)) le_rfl
  have hpath := CIRExitTimes.windowPath_measurable hX hcont T
  have hhit : MeasurableSet[𝓕 T]
      {ω | ∃ t : Icc (0 : ℝ≥0) T,
        min (S ω) (T : WithTop ℝ≥0) ≤ (t.1 : WithTop ℝ≥0) ∧ X t ω ∈ A} := by
    exact (closed_window_hit hA T).measurableSet.preimage (hm.prodMk hpath)
  have heq : {ω | hitAfterStopping X A S ω ≤ (T : WithTop ℝ≥0)} =
      {ω | S ω ≤ (T : WithTop ℝ≥0)} ∩
        {ω | ∃ t : Icc (0 : ℝ≥0) T,
          min (S ω) (T : WithTop ℝ≥0) ≤ (t.1 : WithTop ℝ≥0) ∧ X t ω ∈ A} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff]
    rw [hitAfterStopping_le_iff hA hcont]
    constructor
    · rintro ⟨t, hSt, htT, hXt⟩
      have hST := hSt.trans (WithTop.coe_le_coe.mpr htT)
      exact ⟨hST, ⟨⟨t, bot_le, htT⟩, by simpa only [min_eq_left hST] using hSt, hXt⟩⟩
    · rintro ⟨hST, t, hSt, hXt⟩
      exact ⟨t, by simpa only [min_eq_left hST] using hSt, t.property.2, hXt⟩
  rw [heq]
  exact (hS.measurableSet_le T).inter hhit

end Stopping

/-- Sequential targets after an arbitrary starting time. The positive index
`n + 1` hits `z n`; index zero is the supplied start and is not an intervention. -/
def timesFrom (X : ℝ≥0 → Ω → ℝ) (z : ℕ → ℝ)
    (S : Ω → WithTop ℝ≥0) : ℕ → Ω → WithTop ℝ≥0
  | 0 => S
  | n + 1 => hitAfterStopping X {z n} (timesFrom X z S n)

/-- Sequential target policy begun at time zero; its first hit may be at zero. -/
def times (X : ℝ≥0 → Ω → ℝ) (z : ℕ → ℝ) : ℕ → Ω → WithTop ℝ≥0 :=
  timesFrom X z (fun _ => (0 : ℝ≥0))

@[simp] theorem timesFrom_zero (z : ℕ → ℝ) (S : Ω → WithTop ℝ≥0) :
    timesFrom X z S 0 = S := rfl

@[simp] theorem times_zero (z : ℕ → ℝ) (ω : Ω) :
    times X z 0 ω = (0 : ℝ≥0) := rfl

theorem timesFrom_mono (z : ℕ → ℝ) (S : Ω → WithTop ℝ≥0) (ω : Ω) :
    Monotone (fun n => timesFrom X z S n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  exact start_le_hitAfterStopping {z n} (timesFrom X z S n) ω

theorem times_mono (z : ℕ → ℝ) (ω : Ω) :
    Monotone (fun n => times X z n ω) :=
  timesFrom_mono z _ ω

theorem timesFrom_eq_top_of_le (z : ℕ → ℝ) (S : Ω → WithTop ℝ≥0)
    {n m : ℕ} {ω : Ω} (hn : timesFrom X z S n ω = ⊤) (hnm : n ≤ m) :
    timesFrom X z S m ω = ⊤ := by
  apply top_le_iff.mp
  rw [← hn]
  exact timesFrom_mono z S ω hnm

theorem finite_timesFrom_succ_eq_target (z : ℕ → ℝ) (S : Ω → WithTop ℝ≥0)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : timesFrom X z S (n + 1) ω = (t : WithTop ℝ≥0)) :
    X t ω = z n := by
  exact finite_hitAfterStopping_mem isClosed_singleton hcont ht

theorem finite_times_succ_eq_target (z : ℕ → ℝ)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X z (n + 1) ω = (t : WithTop ℝ≥0)) :
    X t ω = z n :=
  finite_timesFrom_succ_eq_target z _ hcont ht

/-- A target initially occupied is hit at zero, rather than discarded. -/
theorem times_one_eq_zero_of_initial (z : ℕ → ℝ) {ω : Ω}
    (hinit : X 0 ω = z 0) : times X z 1 ω = (0 : ℝ≥0) := by
  change hitAfterStopping X {z 0} (fun _ => (0 : ℝ≥0)) ω = _
  rw [hitAfterStopping_of_coe (X := X) {z 0}
    (S := fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) (ω := ω) (a := 0) rfl]
  apply le_antisymm
  · exact hittingAfter_le_of_mem le_rfl hinit
  · exact le_hittingAfter ω

section SequentialStopping

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem timesFrom_isStoppingTime (z : ℕ → ℝ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime 𝓕 S) :
    ∀ n, IsStoppingTime 𝓕 (timesFrom X z S n) := by
  intro n
  induction n with
  | zero => exact hS
  | succ n ih => exact hitAfterStopping_isStoppingTime isClosed_singleton hX hcont ih

theorem times_isStoppingTime (z : ℕ → ℝ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (n : ℕ) : IsStoppingTime 𝓕 (times X z n) :=
  timesFrom_isStoppingTime z hX hcont (isStoppingTime_const 𝓕 (0 : ℝ≥0)) n

end SequentialStopping

private theorem coe_untopD_eq_of_le {s : WithTop ℝ≥0} {T : ℝ≥0}
    (hs : s ≤ (T : WithTop ℝ≥0)) :
    ((WithTop.untopD (0 : ℝ≥0) s : ℝ≥0) : WithTop ℝ≥0) = s := by
  cases s with
  | top => exact (WithTop.not_top_le_coe T hs).elim
  | coe t => rfl

/-- Separated consecutive targets cannot accumulate in finite time. If every
positive hit occurred before `T`, the actual finite hit times would be a bounded
monotone sequence. Continuity would force consecutive state differences to
zero, contradicting the supplied deterministic target separation. -/
theorem timesFrom_noAccumulation (z : ℕ → ℝ) (S : Ω → WithTop ℝ≥0)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ n, δ ≤ |z (n + 1) - z n|) (ω : Ω) :
    SwitchingCount.NoAccumulation (timesFrom X z S) ω := by
  intro T
  have hex : ∃ n : ℕ, (T : WithTop ℝ≥0) < timesFrom X z S (n + 1) ω := by
    by_contra hn
    have hbound : ∀ n : ℕ, timesFrom X z S (n + 1) ω ≤ (T : WithTop ℝ≥0) :=
      fun n => le_of_not_gt (fun h => hn ⟨n, h⟩)
    let t : ℕ → ℝ≥0 := fun n => (timesFrom X z S (n + 1) ω).untopD 0
    have hcoe (n : ℕ) : (t n : WithTop ℝ≥0) = timesFrom X z S (n + 1) ω :=
      coe_untopD_eq_of_le (hbound n)
    have hm : Monotone t := by
      intro n m hnm
      apply WithTop.coe_le_coe.mp
      rw [hcoe n, hcoe m]
      exact timesFrom_mono z S ω (Nat.add_le_add_right hnm 1)
    have hb : BddAbove (Set.range t) := by
      refine ⟨T, ?_⟩
      rintro _ ⟨n, rfl⟩
      apply WithTop.coe_le_coe.mp
      rw [hcoe n]
      exact hbound n
    have ht := tendsto_atTop_ciSup hm hb
    have hx : Tendsto (fun n => X (t n) ω) atTop (𝓝 (X (⨆ n, t n) ω)) :=
      (hcont ω).continuousAt.tendsto.comp ht
    have hxnext : Tendsto (fun n => X (t (n + 1)) ω) atTop (𝓝 (X (⨆ n, t n) ω)) :=
      hx.comp (tendsto_add_atTop_nat 1)
    have hd : Tendsto (fun n => |X (t (n + 1)) ω - X (t n) ω|) atTop (𝓝 0) := by
      simpa using (hxnext.sub hx).abs
    have htarget (n : ℕ) : X (t n) ω = z n :=
      finite_timesFrom_succ_eq_target z S hcont (hcoe n).symm
    have hnonpos : δ ≤ 0 := ge_of_tendsto' hd (fun n => by
      rw [htarget (n + 1), htarget n]
      exact hgap n)
    linarith
  obtain ⟨n, hn⟩ := hex
  exact ⟨n, fun m hnm => hn.trans_le (timesFrom_mono z S ω (Nat.add_le_add_right hnm 1))⟩

theorem times_noAccumulation (z : ℕ → ℝ)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ n, δ ≤ |z (n + 1) - z n|) (ω : Ω) :
    SwitchingCount.NoAccumulation (times X z) ω :=
  timesFrom_noAccumulation z _ hcont hδ hgap ω

/-- Actual finite-horizon intervention sets, not a finiteness field of a policy
structure, are derived from continuous paths and separated targets. -/
theorem finite_indices_times (z : ℕ → ℝ)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ n, δ ≤ |z (n + 1) - z n|)
    (ω : Ω) (T : ℝ≥0) : (SwitchingCount.indices (times X z) T ω).Finite :=
  SwitchingCount.finite_indices (times_noAccumulation z hcont hδ hgap ω) T

theorem measurable_count_times {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (z : ℕ → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (T : ℝ≥0) :
    Measurable (SwitchingCount.count (times X z) T) :=
  SwitchingCount.measurable_count_of_stoppingTime (times X z) 𝓕
    (fun n _ => times_isStoppingTime z hX hcont n) T

end ItoPort.ThresholdHittingPolicy
