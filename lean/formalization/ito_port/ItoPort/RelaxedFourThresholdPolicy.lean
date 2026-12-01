import ItoPort.FourThresholdPolicy

/-!
# The actual four-threshold policy under weaker ordering

The existing `FourThresholdPolicy` recursion, hitting times, labels, and process
are reused literally. Only `gamma < zeta`, `a < zeta`, and `zeta < beta` are
required: the relative order of `gamma` and `a` is unrestricted, and no
positivity condition on the thresholds is imposed. Thus `gamma = 0` is allowed.

Admissibility follows from adapted continuous paths and the actual finite
boundary argument. No stopping-time, nonaccumulation, holding, or transition
conclusion is assumed. These statements do not establish gain or necessity.
The order-dependent proofs adapt the internal frozen `FourThresholdPolicy`
proofs, with the original definitions imported rather than duplicated.
-/

noncomputable section
namespace ItoPort.RelaxedFourThresholdPolicy
open MeasureTheory Set Filter FourThresholdPolicy
open scoped NNReal Topology
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

theorem nextMode_transition {gamma a zeta beta y : ℝ} {k : Fin 3}
    (hgb : gamma < beta) (hb : Boundary gamma a zeta beta k y) :
    Transition gamma a zeta beta k (nextMode gamma k y) y := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [Transition, nextMode]
  · simp [Transition, nextMode]
  · simp [Transition, nextMode]
  · simp [Transition, nextMode, not_le.mpr hgb]

theorem transition_continuationOpen {gamma a zeta beta y : ℝ} {k l : Fin 3}
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (h : Transition gamma a zeta beta k l y) :
    ContinuationOpen gamma a zeta beta l y := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · simpa [ContinuationOpen] using haz
  · simpa [ContinuationOpen] using And.intro hgz hzb
  · simpa [ContinuationOpen] using hgz
  · simpa [ContinuationOpen] using haz.trans hzb

theorem switch_transition (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgz : gamma < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X gamma a zeta beta L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    Transition gamma a zeta beta (labels X gamma a zeta beta L₀ n ω)
      (labels X gamma a zeta beta L₀ (n + 1) ω) (X t ω) := by
  rw [labels_succ, nextLabel_of_finite gamma a zeta beta (labels X gamma a zeta beta L₀ n)
    (S := times X gamma a zeta beta L₀ n) ht]
  exact nextMode_transition (hgz.trans hzb) (switch_boundary gamma a zeta beta L₀ hcont ht)

theorem switch_continuationOpen (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : times X gamma a zeta beta L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    ContinuationOpen gamma a zeta beta (labels X gamma a zeta beta L₀ (n + 1) ω) (X t ω) :=
  transition_continuationOpen hgz haz hzb
    (switch_transition gamma a zeta beta L₀ hgz hzb hcont ht)

/-- Consecutive finite boundary hits cannot occur at the same state. -/
theorem consecutive_switch_states_ne (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {n : ℕ} {s t : ℝ≥0} {ω : Ω}
    (hs : times X gamma a zeta beta L₀ (n + 1) ω = (s : WithTop ℝ≥0))
    (ht : times X gamma a zeta beta L₀ (n + 2) ω = (t : WithTop ℝ≥0)) :
    X t ω ≠ X s ω := by
  have hinside := switch_continuationOpen gamma a zeta beta L₀ hgz haz hzb hcont hs
  have hout := switch_boundary gamma a zeta beta L₀ hcont ht
  intro heq
  rw [heq] at hout
  exact hinside.not_mem_exitSet hout

/-- Nonaccumulation follows from continuity and the actual finite boundary
set. It is not an input to the policy construction. -/
theorem noAccumulation (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    SwitchingCount.NoAccumulation (times X gamma a zeta beta L₀) ω := by
  intro T
  have hex : ∃ n : ℕ, (T : WithTop ℝ≥0) < times X gamma a zeta beta L₀ (n + 1) ω := by
    by_contra hn
    have hbound (n : ℕ) : times X gamma a zeta beta L₀ (n + 1) ω ≤ (T : WithTop ℝ≥0) :=
      le_of_not_gt (fun h => hn ⟨n, h⟩)
    let t : ℕ → ℝ≥0 := fun n => (times X gamma a zeta beta L₀ (n + 1) ω).untopD 0
    have hcoe (n : ℕ) : (t n : WithTop ℝ≥0) = times X gamma a zeta beta L₀ (n + 1) ω := by
      cases he : times X gamma a zeta beta L₀ (n + 1) ω with
      | top => exact (WithTop.not_top_le_coe T (he ▸ hbound n)).elim
      | coe a => simp only [t, he]; rfl
    have hm : Monotone t := by
      intro n m hnm
      apply WithTop.coe_le_coe.mp
      rw [hcoe n, hcoe m]
      exact times_mono gamma a zeta beta L₀ ω (Nat.add_le_add_right hnm 1)
    have hb : BddAbove (Set.range t) := by
      refine ⟨T, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact WithTop.coe_le_coe.mp ((hcoe n).le.trans (hbound n))
    have hx : Tendsto (fun n => X (t n) ω) atTop (𝓝 (X (⨆ n, t n) ω)) :=
      (hcont ω).continuousAt.tendsto.comp (tendsto_atTop_ciSup hm hb)
    let A : Set ℝ := {gamma, a, zeta, beta}
    have hA : A.Finite := by simp [A]
    have hmem (n : ℕ) : X (t n) ω ∈ A := by
      rcases switch_boundary gamma a zeta beta L₀ hcont (hcoe n).symm with
        ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩ <;> simp [A, hr]
    have hevent : ∀ᶠ n : ℕ in atTop, X (t n) ω = X (⨆ n, t n) ω := by
      have hclosed : IsClosed (A \ {X (⨆ n, t n) ω}) := hA.sdiff.isClosed
      have hnhds : (A \ {X (⨆ n, t n) ω})ᶜ ∈ 𝓝 (X (⨆ n, t n) ω) :=
        hclosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [hx.eventually hnhds] with n hn
      by_contra hne
      exact hn ⟨hmem n, hne⟩
    have hnxt : ∀ᶠ n : ℕ in atTop, X (t (n + 1)) ω = X (⨆ n, t n) ω :=
      (tendsto_add_atTop_nat 1).eventually hevent
    obtain ⟨n, hn, hnext⟩ := (hevent.and hnxt).exists
    exact consecutive_switch_states_ne gamma a zeta beta L₀ hgz haz hzb hcont
      (hcoe n).symm (hcoe (n + 1)).symm (hnext.trans hn.symm)
  obtain ⟨n, hn⟩ := hex
  exact ⟨n, fun m hnm => hn.trans_le
    (times_mono gamma a zeta beta L₀ ω (Nat.add_le_add_right hnm 1))⟩

theorem aligned_at_finite (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed gamma a zeta beta (L₀ ω) (X 0 ω))
    (n : ℕ) {t : ℝ≥0} (ht : times X gamma a zeta beta L₀ n ω = (t : WithTop ℝ≥0)) :
    ContinuationClosed gamma a zeta beta (labels X gamma a zeta beta L₀ n ω) (X t ω) := by
  cases n with
  | zero =>
    have ht0 : t = 0 := WithTop.coe_injective ht.symm
    simpa only [ht0, labels_zero] using hinit
  | succ n => exact (switch_continuationOpen gamma a zeta beta L₀ hgz haz hzb hcont ht).closed

/-- The actual post-intervention label is always in its strict holding region,
including a first switch at time zero. -/
theorem occupied_region (gamma a zeta beta : ℝ) (L₀ : Ω → Fin 3)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed gamma a zeta beta (L₀ ω) (X 0 ω)) (t : ℝ≥0) :
    ContinuationOpen gamma a zeta beta (process X gamma a zeta beta L₀ t ω) (X t ω) := by
  have hm : Monotone (fun n => times X gamma a zeta beta L₀ (n + 1) ω) :=
    fun _ _ hnm => times_mono gamma a zeta beta L₀ ω (Nat.add_le_add_right hnm 1)
  have hn := noAccumulation gamma a zeta beta L₀ hgz haz hzb hcont ω
  have hs : times X gamma a zeta beta L₀
      (SwitchingCount.count (times X gamma a zeta beta L₀) t ω) ω ≤ (t : WithTop ℝ≥0) := by
    by_cases hc : SwitchingCount.count (times X gamma a zeta beta L₀) t ω = 0
    · rw [hc, times_zero]
      exact WithTop.coe_le_coe.mpr bot_le
    · have hmem : SwitchingCount.count (times X gamma a zeta beta L₀) t ω ∈
          SwitchingCount.indices (times X gamma a zeta beta L₀) t ω := by
        rw [SwitchingCount.indices_eq_Ioc hm hn t]
        exact ⟨by omega, le_rfl⟩
      exact hmem.2
  obtain ⟨s, hsEq⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hs)
  have hst : s ≤ t := WithTop.coe_le_coe.mp (hsEq.le.trans hs)
  exact continuation_before_nextTime gamma a zeta beta _ hcont hsEq.symm
    (aligned_at_finite gamma a zeta beta L₀ hgz haz hzb hcont hinit _ hsEq.symm)
    hst (SwitchingLabel.next_time_gt hm hn t)

section ActualPolicy
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The actual admissible four-threshold policy. Its source process can be
any continuous adapted state; positivity and CIR are used by later reward results. -/
def policy (gamma a zeta beta : ℝ) (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 (initialMode a x) where
  times := times X gamma a zeta beta (fun _ => initialMode a x)
  labels := labels X gamma a zeta beta (fun _ => initialMode a x)
  initial_time := times_zero gamma a zeta beta _
  initial_label := fun _ => rfl
  stopping := fun n _ => times_isStoppingTime gamma a zeta beta _ hX hcont measurable_const n
  label_measurable := fun n _ =>
    labels_measurable_at gamma a zeta beta _ hX hcont measurable_const n
  ordered := ae_of_all μ (fun ω _ _ hnm =>
    times_mono gamma a zeta beta _ ω (Nat.add_le_add_right hnm 1))
  no_accumulation := ae_of_all μ (noAccumulation gamma a zeta beta _ hgz haz hzb hcont)
  changes_label := by
    apply ae_of_all
    intro ω n hn
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hn.ne
    exact (switch_transition gamma a zeta beta _ hgz hzb hcont ht.symm).changes

@[simp] theorem policy_times (gamma a zeta beta : ℝ)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    (policy (μ := μ) gamma a zeta beta hgz haz hzb X hX hcont x).times =
      times X gamma a zeta beta (fun _ => initialMode a x) := rfl

@[simp] theorem policy_labels (gamma a zeta beta : ℝ)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    (policy (μ := μ) gamma a zeta beta hgz haz hzb X hX hcont x).labels =
      labels X gamma a zeta beta (fun _ => initialMode a x) := rfl

@[simp] theorem policy_process (gamma a zeta beta : ℝ)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    (policy (μ := μ) gamma a zeta beta hgz haz hzb X hX hcont x).process =
      process X gamma a zeta beta (fun _ => initialMode a x) := rfl

/-- No holding premise is assumed: it follows from the actual recursion and
its deterministic initial state. -/
theorem policy_holding (gamma a zeta beta : ℝ)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ)
    (hinit : ∀ ω, X 0 ω = x) (t : ℝ≥0) (ω : Ω) :
    ContinuationOpen gamma a zeta beta
      ((policy (μ := μ) gamma a zeta beta hgz haz hzb X hX hcont x).process t ω) (X t ω) := by
  apply occupied_region gamma a zeta beta _ hgz haz hzb hcont
  rw [hinit ω]
  exact initialMode_aligned haz

/-- Each actual finite positive-index intervention is one of the four exact
boundary transitions; no jump-calibration premise is used. -/
theorem policy_transition (gamma a zeta beta : ℝ)
    (hgz : gamma < zeta) (haz : a < zeta) (hzb : zeta < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ)
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : (policy (μ := μ) gamma a zeta beta hgz haz hzb X hX hcont x).times (n + 1) ω =
      (t : WithTop ℝ≥0)) :
    Transition gamma a zeta beta
      ((policy (μ := μ) gamma a zeta beta hgz haz hzb X hX hcont x).labels n ω)
      ((policy (μ := μ) gamma a zeta beta hgz haz hzb X hX hcont x).labels (n + 1) ω) (X t ω) :=
  switch_transition gamma a zeta beta _ hgz hzb hcont ht
end ActualPolicy

/-- Exchange the two extreme modes, keeping the middle mode fixed. -/
def swapMode (k : Fin 3) : Fin 3 := Equiv.swap 0 2 k

@[simp] theorem swapMode_zero : swapMode 0 = 2 := by decide
@[simp] theorem swapMode_one : swapMode 1 = 1 := by decide
@[simp] theorem swapMode_two : swapMode 2 = 0 := by decide

theorem swapMode_injective : Function.Injective swapMode := (Equiv.swap 0 2).injective

/-- The opposite-entry continuation regions in the original state coordinate. -/
def MirrorContinuationOpen (gamma z b beta : ℝ) (k : Fin 3) (y : ℝ) : Prop :=
  (k = 0 → z < y) ∧ (k = 1 → gamma < y ∧ y < beta) ∧ (k = 2 → y < b)

/-- The opposite-entry graph: 2→0 at b, 0→1 at z,
1→0 at beta, and 1→2 at gamma. -/
def MirrorTransition (gamma z b beta : ℝ) (before after : Fin 3) (y : ℝ) : Prop :=
  (before = 2 ∧ after = 0 ∧ y = b) ∨
  (before = 0 ∧ after = 1 ∧ y = z) ∨
  (before = 1 ∧ after = 0 ∧ y = beta) ∨
  (before = 1 ∧ after = 2 ∧ y = gamma)

theorem mirror_continuation_of_reflected {gamma z b beta y : ℝ} {k : Fin 3}
    (h : ContinuationOpen (-beta) (-b) (-z) (-gamma) k (-y)) :
    MirrorContinuationOpen gamma z b beta (swapMode k) y := by
  fin_cases k <;> simpa [MirrorContinuationOpen, ContinuationOpen, and_comm] using h

theorem mirror_transition_of_reflected {gamma z b beta y : ℝ} {k l : Fin 3}
    (h : Transition (-beta) (-b) (-z) (-gamma) k l (-y)) :
    MirrorTransition gamma z b beta (swapMode k) (swapMode l) y := by
  rcases h with ⟨rfl, rfl, hy⟩ | ⟨rfl, rfl, hy⟩ | ⟨rfl, rfl, hy⟩ | ⟨rfl, rfl, hy⟩
  all_goals
    simp only [neg_inj] at hy
    simp [MirrorTransition, hy]

section MirrorPolicy
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- A fixed injective relabeling preserves all actual policy obligations. -/
def swapPolicy {i : Fin 3} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 i) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 (swapMode i) where
  times := p.times
  labels := fun n ω => swapMode (p.labels n ω)
  initial_time := p.initial_time
  initial_label := fun ω => congrArg swapMode (p.initial_label ω)
  stopping := p.stopping
  label_measurable := fun n hn => (measurable_of_finite swapMode).comp (p.label_measurable n hn)
  ordered := p.ordered
  no_accumulation := p.no_accumulation
  changes_label := p.changes_label.mono (fun _ h n hn he => h n hn (swapMode_injective he))

@[simp] theorem swapPolicy_times {i : Fin 3}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 i) : (swapPolicy p).times = p.times := rfl

@[simp] theorem swapPolicy_labels {i : Fin 3}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 i) (n : ℕ) (ω : Ω) :
    (swapPolicy p).labels n ω = swapMode (p.labels n ω) := rfl

@[simp] theorem swapPolicy_process {i : Fin 3}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 i) (t : ℝ≥0) (ω : Ω) :
    (swapPolicy p).process t ω = swapMode (p.process t ω) := rfl

/-- The actual opposite-entry policy is the same proven weak-order recursion
on the reflected continuous adapted state, with the extreme labels exchanged.
No relation between b and beta, and no positivity of gamma, is required. -/
def mirrorPolicy (gamma z b beta : ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 (swapMode (initialMode (-b) (-x))) :=
  swapPolicy (policy (-beta) (-b) (-z) (-gamma)
    (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz)
    (fun t ω => -X t ω) (fun t => (hX t).neg) (fun ω => (hcont ω).neg) (-x))

@[simp] theorem mirrorPolicy_times (gamma z b beta : ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ) :
    (mirrorPolicy (μ := μ) gamma z b beta hgz hzb hzbeta X hX hcont x).times =
      times (fun t ω => -X t ω) (-beta) (-b) (-z) (-gamma)
        (fun _ => initialMode (-b) (-x)) := rfl

theorem mirrorPolicy_holding (gamma z b beta : ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ)
    (hinit : ∀ ω, X 0 ω = x) (t : ℝ≥0) (ω : Ω) :
    MirrorContinuationOpen gamma z b beta
      ((mirrorPolicy (μ := μ) gamma z b beta hgz hzb hzbeta X hX hcont x).process t ω) (X t ω) := by
  apply mirror_continuation_of_reflected
  exact policy_holding (-beta) (-b) (-z) (-gamma)
    (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz)
    (fun t ω => -X t ω) (fun t => (hX t).neg) (fun ω => (hcont ω).neg) (-x)
    (fun ω => congrArg Neg.neg (hinit ω)) t ω

theorem mirrorPolicy_transition (gamma z b beta : ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (x : ℝ)
    {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : (mirrorPolicy (μ := μ) gamma z b beta hgz hzb hzbeta X hX hcont x).times (n + 1) ω =
      (t : WithTop ℝ≥0)) :
    MirrorTransition gamma z b beta
      ((mirrorPolicy (μ := μ) gamma z b beta hgz hzb hzbeta X hX hcont x).labels n ω)
      ((mirrorPolicy (μ := μ) gamma z b beta hgz hzb hzbeta X hX hcont x).labels (n + 1) ω) (X t ω) := by
  apply mirror_transition_of_reflected
  exact policy_transition (-beta) (-b) (-z) (-gamma)
    (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz)
    (fun t ω => -X t ω) (fun t => (hX t).neg) (fun ω => (hcont ω).neg) (-x) ht
end MirrorPolicy

end ItoPort.RelaxedFourThresholdPolicy
