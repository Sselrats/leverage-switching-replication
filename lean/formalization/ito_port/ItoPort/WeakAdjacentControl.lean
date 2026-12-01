import ItoPort.WideAdjacentControl

/-!
# Actual adjacent policies with touching bands

This keeps the existing first-hit recursion, times, labels and exit sets.
Only the proof of admissibility is strengthened: each band has positive width,
and cross-band separation may be an equality. A switch still lands strictly
inside its destination continuation region because that band's width is
positive. This yields genuine nonaccumulation, expected-count finiteness and
attainment; none is assumed.
-/

noncomputable section
namespace ItoPort.WeakAdjacentControl
open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology BigOperators

namespace Chain
open FiniteChainHysteresis
variable {Ω : Type*} {N : ℕ} {X : ℝ≥0 → Ω → ℝ}

theorem lower_lt_upper (u w : Fin N → ℝ)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hband : ∀ r, u r < w r) {r s : Fin N} (hk : r.succ = s.castSucc) :
    u s < w r := by
  have hrs : r < s := by
    have hv := congrArg Fin.val hk
    change r.val + 1 = s.val at hv
    change r.val < s.val
    omega
  exact (hband s).trans ((hsep r s hrs).trans_lt (hband r))

/-- At each aligned finite exit, the total transition rule really jumps to
the adjacent label specified by the exact boundary reached. -/
theorem nextMode_at_boundary (u w : Fin N → ℝ)
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    {k : Fin (N + 1)} {x : ℝ}
    (hb : (∃ r, k = r.castSucc ∧ x = u r) ∨ (∃ r, k = r.succ ∧ x = w r)) :
    (∃ r, k = r.castSucc ∧ x = u r ∧ nextMode u k x = r.succ) ∨
      (∃ r, k = r.succ ∧ x = w r ∧ nextMode u k x = r.castSucc) := by
  rcases hb with ⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩
  · exact Or.inl ⟨r, rfl, rfl, nextMode_up u r le_rfl⟩
  · exact Or.inr ⟨r, rfl, rfl, nextMode_down u r
      (fun s hs => lower_lt_upper u w hsep hband hs)⟩

/-- An actual boundary jump lands strictly inside the new label's continuation
region. Thus repeated immediate jumps cannot occur after an aligned exit. -/
theorem nextMode_continuationOpen (u w : Fin N → ℝ)
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    {k : Fin (N + 1)} {x : ℝ}
    (hb : (∃ r, k = r.castSucc ∧ x = u r) ∨ (∃ r, k = r.succ ∧ x = w r)) :
    ContinuationOpen u w (nextMode u k x) x := by
  rcases nextMode_at_boundary u w hsep hband hb with
    ⟨r, _, rfl, he⟩ | ⟨r, _, rfl, he⟩
  · rw [he]
    constructor
    · intro s hs
      have hrs : r < s := by
        have hv := congrArg Fin.val hs
        change r.val + 1 = s.val at hv
        change r.val < s.val
        omega
      exact (hband s).trans_le (hsep r s hrs)
    · intro s hs
      have hrs : r = s := Fin.ext (by
        have hv := congrArg Fin.val hs
        change r.val + 1 = s.val + 1 at hv
        omega)
      simpa only [← hrs] using hband r
  · rw [he]
    constructor
    · intro s hs
      have hrs : r = s := Fin.ext (congrArg (fun q : Fin (N + 1) => q.val) hs)
      simpa only [← hrs] using hband r
    · intro s hs
      have hsr : s < r := by
        have hv := congrArg Fin.val hs
        change r.val = s.val + 1 at hv
        change s.val < r.val
        omega
      exact (hsep s r hsr).trans_lt (hband s)

theorem aligned_at_finite (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    (n : ℕ) {t : ℝ≥0} (ht : times X u w L₀ n ω = (t : WithTop ℝ≥0)) :
    ContinuationClosed u w (labels X u w L₀ n ω) (X t ω) := by
  induction n generalizing t with
  | zero =>
    have ht0 : t = 0 := WithTop.coe_injective ht.symm
    simpa only [ht0, labels_zero] using hinit
  | succ n ih =>
    obtain ⟨a, ha, _⟩ := finite_predecessor u w L₀ ht
    have hb := nextTime_boundary u w (labels X u w L₀ n) hcont ha (ih ha) ht
    have ho := (nextMode_continuationOpen u w hsep hband hb).closed
    rw [labels_succ, nextLabel_of_finite u w (labels X u w L₀ n) (S := times X u w L₀ n) ht]
    exact ho

/-- Every actual positive finite exit reaches a precise adjacent root. -/
theorem switch_boundary (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {t : ℝ≥0} (ht : times X u w L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    (∃ r, labels X u w L₀ n ω = r.castSucc ∧ X t ω = u r) ∨
      (∃ r, labels X u w L₀ n ω = r.succ ∧ X t ω = w r) := by
  obtain ⟨a, ha, _⟩ := finite_predecessor u w L₀ ht
  exact nextTime_boundary u w _ hcont ha
    (aligned_at_finite u w L₀ hsep hband hcont hinit n ha) ht

/-- The actual recursive label jumps to its adjacent neighbor at the exact root. -/
theorem switch_adjacent (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {t : ℝ≥0} (ht : times X u w L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    (∃ r, labels X u w L₀ n ω = r.castSucc ∧ X t ω = u r ∧
      labels X u w L₀ (n + 1) ω = r.succ) ∨
    (∃ r, labels X u w L₀ n ω = r.succ ∧ X t ω = w r ∧
      labels X u w L₀ (n + 1) ω = r.castSucc) := by
  rw [labels_succ, nextLabel_of_finite u w (labels X u w L₀ n) (S := times X u w L₀ n) ht]
  exact nextMode_at_boundary u w hsep hband
    (switch_boundary u w L₀ hsep hband hcont hinit ht)

/-- After every actual finite switch the state is strictly inside its new
continuation region, including when the first switch occurs at zero. -/
theorem switch_continuationOpen (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {t : ℝ≥0} (ht : times X u w L₀ (n + 1) ω = (t : WithTop ℝ≥0)) :
    ContinuationOpen u w (labels X u w L₀ (n + 1) ω) (X t ω) := by
  rw [labels_succ, nextLabel_of_finite u w (labels X u w L₀ n) (S := times X u w L₀ n) ht]
  exact nextMode_continuationOpen u w hsep hband
    (switch_boundary u w L₀ hsep hband hcont hinit ht)

/-- Consecutive actual finite exits have different states: the previous state
is strictly inside the current continuation region and the next is in its exit set. -/
theorem consecutive_switch_states_ne (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω))
    {n : ℕ} {s t : ℝ≥0}
    (hs : times X u w L₀ (n + 1) ω = (s : WithTop ℝ≥0))
    (ht : times X u w L₀ (n + 2) ω = (t : WithTop ℝ≥0)) : X t ω ≠ X s ω := by
  have hinside := switch_continuationOpen u w L₀ hsep hband hcont hinit hs
  have hout := finite_nextTime_mem u w (labels X u w L₀ (n + 1)) hcont
    (S := times X u w L₀ (n + 1)) ht
  intro heq
  rw [heq] at hout
  exact hinside.not_mem_exitSet hout

/-- Local finiteness is proved from the actual recursion. If infinitely many
hits lay before a finite horizon, their monotone times would converge. Their
states lie in the finite root set, so continuity would make them eventually
constant, contradicting the actual strict-interior/next-exit distinction. -/
theorem noAccumulation (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω)) :
    SwitchingCount.NoAccumulation (times X u w L₀) ω := by
  intro T
  have hex : ∃ n : ℕ, (T : WithTop ℝ≥0) < times X u w L₀ (n + 1) ω := by
    by_contra hn
    have hbound (n : ℕ) : times X u w L₀ (n + 1) ω ≤ (T : WithTop ℝ≥0) :=
      le_of_not_gt (fun h => hn ⟨n, h⟩)
    let t : ℕ → ℝ≥0 := fun n => (times X u w L₀ (n + 1) ω).untopD 0
    have hcoe (n : ℕ) : (t n : WithTop ℝ≥0) = times X u w L₀ (n + 1) ω := by
      cases he : times X u w L₀ (n + 1) ω with
      | top => exact (WithTop.not_top_le_coe T (he ▸ hbound n)).elim
      | coe a => simp only [t, he]; rfl
    have hm : Monotone t := by
      intro n m hnm
      apply WithTop.coe_le_coe.mp
      rw [hcoe n, hcoe m]
      exact times_mono u w L₀ ω (Nat.add_le_add_right hnm 1)
    have hb : BddAbove (Set.range t) := by
      refine ⟨T, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact WithTop.coe_le_coe.mp ((hcoe n).le.trans (hbound n))
    have hx : Tendsto (fun n => X (t n) ω) atTop (𝓝 (X (⨆ n, t n) ω)) :=
      (hcont ω).continuousAt.tendsto.comp (tendsto_atTop_ciSup hm hb)
    let A : Set ℝ := Set.range u ∪ Set.range w
    have hA : A.Finite := (Set.finite_range u).union (Set.finite_range w)
    have hmem (n : ℕ) : X (t n) ω ∈ A := by
      rcases switch_boundary u w L₀ hsep hband hcont hinit (hcoe n).symm with
        ⟨r, _, hr⟩ | ⟨r, _, hr⟩
      · exact Or.inl ⟨r, hr.symm⟩
      · exact Or.inr ⟨r, hr.symm⟩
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
    exact consecutive_switch_states_ne u w L₀ hsep hband hcont hinit
      (hcoe n).symm (hcoe (n + 1)).symm (hnext.trans hn.symm)
  obtain ⟨n, hn⟩ := hex
  exact ⟨n, fun m hnm =>
    hn.trans_le (times_mono u w L₀ ω (Nat.add_le_add_right hnm 1))⟩

theorem occupied_region (u w : Fin N → ℝ) (L₀ : Ω → Fin (N + 1))
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hinit : ContinuationClosed u w (L₀ ω) (X 0 ω)) (t : ℝ≥0) :
    ContinuationOpen u w (process X u w L₀ t ω) (X t ω) := by
  have hm : Monotone (fun n => times X u w L₀ (n + 1) ω) :=
    fun _ _ hnm => times_mono u w L₀ ω (Nat.add_le_add_right hnm 1)
  have hn := noAccumulation u w L₀ hsep hband hcont hinit
  have hs : times X u w L₀ (SwitchingCount.count (times X u w L₀) t ω) ω ≤
      (t : WithTop ℝ≥0) := by
    by_cases hc : SwitchingCount.count (times X u w L₀) t ω = 0
    · rw [hc, times_zero]
      exact WithTop.coe_le_coe.mpr bot_le
    · have hmem : SwitchingCount.count (times X u w L₀) t ω ∈
          SwitchingCount.indices (times X u w L₀) t ω := by
        rw [SwitchingCount.indices_eq_Ioc hm hn t]
        exact ⟨by omega, le_rfl⟩
      exact hmem.2
  exact continuation_before_nextTime u w _ hcont hs
    (SwitchingLabel.next_time_gt hm hn t)


variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

def alignedChainPolicy (u w : Fin N → ℝ) (k : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, FiniteChainHysteresis.ContinuationClosed u w k (X 0 ω)) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 k where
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
    noAccumulation u w _ hsep hband hcont (hinit ω))
  changes_label := by
    filter_upwards with ω n hn
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hn.ne
    rcases switch_adjacent u w (fun _ => k) hsep hband hcont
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


end Chain

variable {N : ℕ} {F eta cost : ℝ}
variable {level : Fin (N + 1) → ℝ} {g u w : Fin N → ℝ}

/-- Nearest-neighbor continuation inequalities imply all the active
primitive branches in the finite-sum bias. -/
theorem activeAt_of_continuation {k : Fin (N + 1)} {x : ℝ}
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hx : FiniteChainHysteresis.ContinuationOpen u w k x) :
    AdjacentBias.ActiveAt u w k x := by
  constructor
  · intro r hr
    have hk : k ≠ 0 := by intro he; subst k; simp at hr
    obtain ⟨s, hs⟩ := Fin.exists_succ_eq_of_ne_zero hk
    have hxs : x < w s := hx.2 s hs.symm
    by_cases hrs : r = s
    · simpa only [hrs] using hxs
    · have hlt : r < s := by
        have hv := congrArg Fin.val hs
        have hn := Fin.val_ne_of_ne hrs
        simp only [Fin.val_succ] at hv
        change r.val < s.val
        omega
      exact hxs.trans ((hsep r s hlt).trans_lt (hband r))
  · intro r hr
    let s : Fin N := ⟨k.val, lt_of_le_of_lt hr r.isLt⟩
    have hs : k = s.castSucc := Fin.ext rfl
    have hsx : u s < x := hx.1 s hs
    by_cases hrs : r = s
    · simpa only [hrs] using hsx
    · have hlt : s < r := by
        have hn := Fin.val_ne_of_ne hrs
        change k.val < r.val
        dsimp [s] at hn
        omega
      exact ((hband r).trans_le (hsep s r hlt)).trans hsx

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- Every finite positive-index intervention of the actual aligned policy
has exactly its switching cost as the actual adjacent-bias jump. -/
theorem switchJump_eq_cost
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (i : Fin (N + 1)) {ω : Ω}
    (hinit : FiniteChainHysteresis.ContinuationClosed u w i (X 0 ω))
    {n : ℕ} (hn : 1 ≤ n)
    (hfinite : FiniteChainHysteresis.times X u w (fun _ => i) n ω < ⊤) :
    SwitchingTelescoping.switchJump
      (FiniteChainHysteresis.times X u w (fun _ => i))
      (FiniteChainHysteresis.labels X u w (fun _ => i)) X
      (AdjacentBias.barBias F eta cost level g u w) n ω = cost := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hevent : SwitchingTelescoping.eventTime
      (FiniteChainHysteresis.times X u w (fun _ => i)) (m + 1) ω = t := by
    simp only [SwitchingTelescoping.eventTime, Nat.add_one_ne_zero, ite_false, ← ht]
    rfl
  rcases Chain.switch_adjacent u w (fun _ => i) hsep
    (fun r => (hb r).ordered) hcont hinit ht.symm with
    ⟨r, hbefore, hstate, hafter⟩ | ⟨r, hbefore, hstate, hafter⟩
  · simpa only [SwitchingTelescoping.switchJump, hevent, Nat.succ_sub_one,
      hbefore, hafter, hstate] using AdjacentBiasGrowth.lower_contact_jump hb r
  · simpa only [SwitchingTelescoping.switchJump, hevent, Nat.succ_sub_one,
      hbefore, hafter, hstate] using AdjacentBiasGrowth.upper_contact_jump hb r

/-- Holding calibration is an actual pathwise consequence of the recursive
policy's occupied region, including its endpoint-label conventions. -/
theorem holding_generator_eq (hF : 1 < F)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (i : Fin (N + 1)) {ω : Ω}
    (hinit : FiniteChainHysteresis.ContinuationClosed u w i (X 0 ω))
    (t : ℝ≥0) (hx : 0 < X t ω) :
    GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w
      (FiniteChainHysteresis.process X u w (fun _ => i) t ω)) (X t ω) +
      GeneratorIdentity.reward eta
        (level (FiniteChainHysteresis.process X u w (fun _ => i) t ω)) (X t ω) =
      AdjacentBias.gain eta level g :=
  AdjacentBiasGrowth.continuation_generator_eq hF hb.roots hx
    (activeAt_of_continuation hsep (fun r => (hb r).ordered)
      (Chain.occupied_region u w (fun _ => i) hsep
        (fun r => (hb r).ordered) hcont hinit t))

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {x₀ : ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Use the actual finite-chain admissibility proof for any constructed
CIR solution adapted to the supplied filtration. -/
def alignedPolicy (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x₀)
    (hS : StronglyAdapted 𝓕 S.process) (u w : Fin N → ℝ) (i : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hinit : FiniteChainHysteresis.ContinuationClosed u w i x₀) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 i :=
  Chain.alignedChainPolicy u w i hsep hband hS S.continuous
    (fun ω => by simpa only [S.initial] using hinit)

/-- A globally measurable zero-contact representative of the actual
adjacent generator. Values at the contacts do not affect CIR time integrals. -/
theorem generator_measurable (D : Finset ℝ) (f : ℝ → ℝ) :
    Measurable (CIRBiasIto.generator F f D) := by
  classical
  exact Measurable.ite D.measurableSet measurable_const
    (AdjacentHuberGenerator.generator_measurable F f)

/-- Every finite actual intervention changes the label by one adjacent
index. The statement includes any first intervention at time zero. -/
theorem alignedPolicy_adjacent
    (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x₀)
    (hS : StronglyAdapted 𝓕 S.process) (i : Fin (N + 1))
    (hsep : ∀ r s, r < s → w s ≤ u r) (hband : ∀ r, u r < w r)
    (hinit : FiniteChainHysteresis.ContinuationClosed u w i x₀) :
    let q := alignedPolicy S hS u w i hsep hband hinit
    ∀ ω n, 1 ≤ n → q.times n ω < ⊤ →
      (q.labels n ω).val + 1 = (q.labels (n - 1) ω).val ∨
      (q.labels (n - 1) ω).val + 1 = (q.labels n ω).val := by
  intro q ω n hn hfinite
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hin : FiniteChainHysteresis.ContinuationClosed u w i (S.process 0 ω) := by
    simpa only [S.initial] using hinit
  rcases Chain.switch_adjacent (X := S.process) u w (fun _ => i)
    hsep hband S.continuous hin ht.symm with
      ⟨r, hbefore, _, hafter⟩ | ⟨r, hbefore, _, hafter⟩
  · right
    change (FiniteChainHysteresis.labels S.process u w (fun _ => i) (m.succ - 1) ω).val + 1 =
      (FiniteChainHysteresis.labels S.process u w (fun _ => i) (m + 1) ω).val
    simp only [Nat.succ_sub_one, hbefore, hafter, Fin.val_castSucc, Fin.val_succ]
  · left
    change (FiniteChainHysteresis.labels S.process u w (fun _ => i) (m + 1) ω).val + 1 =
      (FiniteChainHysteresis.labels S.process u w (fun _ => i) (m.succ - 1) ω).val
    simp only [Nat.succ_sub_one, hbefore, hafter, Fin.val_castSucc, Fin.val_succ]

/-- The actual aligned adjacent policy attains the assembled calibrated
value. All finite expected counts and the deterministic-time expected-gain
limit are consequences, not inputs. -/
theorem aligned_gain_eq
    (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (hF : 1 < F) (hx₀ : 0 < x₀) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (i : Fin (N + 1))
    (hinit : FiniteChainHysteresis.ContinuationClosed u w i x₀) :
    let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
    let q := alignedPolicy S
      (CIRConstructedProcess.adapted_to_filtered hBF hBm hBc hnull F x₀ hF hx₀)
      u w i hsep (fun r => (hb r).ordered) hinit
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) eta cost hc.le q t.toNNReal /
          (t : EReal)) atTop (𝓝 (AdjacentBias.gain eta level g : EReal)) ∧
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le q =
        (AdjacentBias.gain eta level g : EReal) := by
  classical
  let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
  let hS := CIRConstructedProcess.adapted_to_filtered hBF hBm hBc hnull F x₀ hF hx₀
  let q := alignedPolicy S hS u w i hsep (fun r => (hb r).ordered) hinit
  let f := AdjacentBias.barBias F eta cost level g u w
  let D := (AdjacentBiasGrowth.finite_knots u w).toFinset
  have hD : (D : Set ℝ) = AdjacentBiasGrowth.knots u w := Set.Finite.coe_toFinset _
  have hnot {y : ℝ} (hy : y ∉ D) : y ∉ AdjacentBiasGrowth.knots u w := by
    simpa only [← hD, Finset.mem_coe] using hy
  let L := fun j : Fin (N + 1) => CIRBiasIto.generator F (f j) D
  obtain ⟨K, hK, hk⟩ := AdjacentBiasGrowth.uniform_bounds (cost := cost) hF hb.roots
  let C := AdjacentBiasGrowth.generatorGrowth eta level g
  have hC : 0 ≤ C := AdjacentBiasGrowth.generatorGrowth_nonneg eta level g
  have hf1 (j : Fin (N + 1)) : ContDiffOn ℝ 1 (f j) (Ioi 0) :=
    (AdjacentBias.barBias_C1 hF hb.roots cost j).contDiffOn
  have hf2 (j : Fin (N + 1)) : ContDiffOn ℝ 2 (f j) (Ioi 0 \ (D : Set ℝ)) := by
    intro y hy
    exact (AdjacentBiasGrowth.barBias_C2_away hF hb.roots (hnot hy.2) j).contDiffWithinAt
  have hslope (j : Fin (N + 1)) (y : ℝ) (hy : 0 < y) : |deriv (f j) y| ≤ K :=
    (hk j y hy.le).1
  have hgen (j : Fin (N + 1)) (y : ℝ) (hy : 0 < y) (hyD : y ∉ D) :
      |GeneratorIdentity.generator F (f j) y| ≤ C * (1 + y) :=
    AdjacentBiasGrowth.generator_abs_le hF hb.roots hy (hnot hyD) j
  have hLm (j : Fin (N + 1)) : Measurable (L j) := generator_measurable D (f j)
  have hLb (j : Fin (N + 1)) (y : ℝ) (hy : 0 < y) :
      |L j y| ≤ C * (1 + |y|) := by
    simpa only [abs_of_pos hy] using CIRBiasIto.generator_abs_le hC (hgen j) hy
  have hnoise : ∀ T : ℝ≥0, ∀ j : Fin (N + 1), ∃ M : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous (fun t => M t ω)) ∧ Martingale M 𝓕 μ ∧
        ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → f j (S.process t ω) = f j (S.process 0 ω) +
          (∫ s, L j (S.process s ω) ∂timeMeasure_T t) + M t ω := by
    intro T j
    obtain ⟨M, hMc, hMm, _, _, he⟩ := CIRBiasIto.exists_filtered_formula
      hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
      (hf1 j) hK (hslope j) D (hf2 j) hC (hgen j) T hBF hnull
    refine ⟨M, hMc, hMm, ?_⟩
    simpa only [S, CIRConstructedProcess.construct,
      CIRUnclippedPath.process_zero] using he
  choose M hMc hMm he using hnoise
  have hformula (T : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ j t, t ≤ T →
      f j (S.process t ω) = f j (S.process 0 ω) +
        (∫ s, L j (S.process s ω) ∂timeMeasure_T t) + M T j t ω :=
    ae_all_iff.mpr (he T)
  have hjump : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → q.times n ω < ⊤ →
      SwitchingTelescoping.switchJump q.times q.labels S.process f n ω = cost := by
    apply ae_of_all
    intro ω n hn hfinite
    apply switchJump_eq_cost hb hsep S.continuous i _ hn hfinite
    simpa only [S.initial] using hinit
  have hholding (T : ℝ≥0) : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (q.process z.1 z.2) (S.process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level (fun _ => 0) eta q.process S.process z.1 z.2 =
          AdjacentBias.gain eta level g := by
    have havoid := CIRSingletonOccupation.ae_avoid_countable hBF.toIsPreBrownianReal hBm hBc
      F x₀ hF hx₀ T D.finite_toSet.countable
    filter_upwards [havoid] with z hz
    have hzD : S.process z.1 z.2 ∉ D := hz
    change CIRBiasIto.generator F (f (q.process z.1 z.2)) D (S.process z.1 z.2) + _ = _
    rw [CIRBiasIto.generator_eq hzD]
    have hin : FiniteChainHysteresis.ContinuationClosed u w i (S.process 0 z.2) := by
      simpa only [S.initial] using hinit
    have hh := holding_generator_eq (X := S.process) hF hb hsep S.continuous i hin z.1
      (S.positive z.1 z.2)
    have hqp : q.process = FiniteChainHysteresis.process S.process u w (fun _ => i) := rfl
    rw [hqp]
    dsimp only [f]
    convert hh using 1
    simp only [SwitchingRewardIntegrability.rewardRate, OccupationPremium.reward,
      GeneratorIdentity.reward, id_eq, sub_zero]
    ring
  exact CalibratedPolicyGain.gain_eq_of_modewise_formula S q f L
    (fun j => (AdjacentBias.barBias_C1 hF hb.roots cost j).continuous.measurable)
    (fun j y _ => (AdjacentBias.barBias_C1 hF hb.roots cost j).differentiable one_ne_zero y)
    (fun j => ⟨K, hK, hslope j⟩) hLm hLb M hMm hMc hformula
    level (fun _ => 0) eta (AdjacentBias.gain eta level g) cost hc hjump hholding

/-- Finite adjacent initialization removes the initial-alignment restriction
without changing the actual long-run gain or losing expected-count finiteness. -/
theorem exists_attaining_calibrated
    (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (hF : 1 < F) (hx₀ : 0 < x₀) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (initial : Fin (N + 1)) :
    let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
    ∃ q : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) eta cost hc.le q t.toNNReal /
          (t : EReal)) atTop (𝓝 (AdjacentBias.gain eta level g : EReal)) ∧
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le q =
        (AdjacentBias.gain eta level g : EReal) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → q.times n ω < ⊤ →
        (q.labels n ω).val = (q.labels (n - 1) ω).val + 1 ∨
        (q.labels (n - 1) ω).val = (q.labels n ω).val + 1) := by
  classical
  let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
  let hS := CIRConstructedProcess.adapted_to_filtered hBF hBm hBc hnull F x₀ hF hx₀
  let hband := fun r => (hb r).ordered
  let j := PolicyInitialization.alignedLabel u w hband x₀ initial
  have hj : FiniteChainHysteresis.ContinuationClosed u w j x₀ :=
    PolicyInitialization.alignedLabel_spec u w hband x₀ initial
  let p := alignedPolicy S hS u w j hsep hband hj
  obtain ⟨hcount, htend, hgain⟩ := aligned_gain_eq hBF hBm hBc hnull hF hx₀ hc hb hsep j hj
  let m := PolicyInitialization.stepCount initial j
  let v := PolicyInitialization.walk initial j
  have h0 : v 0 = initial := PolicyInitialization.walk_zero initial j
  have hm : v m = j := PolicyInitialization.walk_end initial j
  have hstep : ∀ n < m, v (n + 1) ≠ v n := PolicyInitialization.walk_changes initial j
  let q := PolicyInitialization.prepend p m v h0 hm hstep
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact fun T => (PolicyInitializationGain.prepend_count_integrable_iff p m v h0 hm hstep T).mpr
      (hcount T)
  · exact PolicyInitializationGain.average_prepend_tendsto S level (fun _ => 0) eta cost hc.le
      p m v h0 hm hstep htend
  · exact (PolicyInitializationGain.gain_prepend S level (fun _ => 0) eta cost hc.le
      p m v h0 hm hstep).trans hgain
  · have hp : ∀ᵐ ω ∂μ, ∀ n, p.times (n + 1) ω < ⊤ →
        (p.labels (n + 1) ω).val = (p.labels n ω).val + 1 ∨
          (p.labels n ω).val = (p.labels (n + 1) ω).val + 1 := by
      apply ae_of_all
      intro ω n hn
      have h := alignedPolicy_adjacent S hS j hsep hband hj ω (n + 1) (by omega) hn
      simp only [Nat.add_sub_cancel] at h
      exact h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
    have hw : ∀ n < m, (v (n + 1)).val = (v n).val + 1 ∨
        (v n).val = (v (n + 1)).val + 1 := by
      intro n hn
      exact PolicyInitialization.walk_adjacent initial j hn
    have hq := PolicyInitializationGain.prepend_adjacent p m v h0 hm hstep hw hp
    filter_upwards [hq] with ω hω n hn hfinite
    have h := hω (n - 1) (by simpa only [Nat.sub_add_cancel hn] using hfinite)
    simpa only [Nat.sub_add_cancel hn] using h


/-- Weakly separated actual bands, including touching, attain the value
certified by the wide quadratic margin. -/
theorem value_eq_gain
    (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (hF : 1 < F) (hx₀ : 0 < x₀) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hm : WideAdjacentHuber.Margin F eta cost level g u w) (initial : Fin (N + 1)) :
    let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
    CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial =
      (AdjacentBias.gain eta level g : EReal) := by
  intro S
  apply le_antisymm (WideAdjacentControl.value_le_gain hBF hBm hBc hnull F x₀ hF hx₀
    hc hb hsep hnonneg hlevel hm initial)
  obtain ⟨p, _, _, hg, _⟩ := exists_attaining_calibrated hBF hBm hBc hnull
    hF hx₀ hc hb hsep initial
  rw [← hg]
  exact CIRSwitchingControl.gain_le_value S level (fun _ => 0) eta cost hc.le p

/-- All policy conclusions are derived for weak separation; no boundary
attainment or expected-count premise is left over at a touching cost. -/
theorem exists_optimal_adjacent
    (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (hF : 1 < F) (hx₀ : 0 < x₀) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hm : WideAdjacentHuber.Margin F eta cost level g u w) (initial : Fin (N + 1)) :
    let S := CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBm hBc F x₀ hF hx₀
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
        CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level (fun _ => 0)
        eta cost hc.le p t.toNNReal / (t : EReal)) atTop
        (𝓝 (AdjacentBias.gain eta level g : EReal)) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
        (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
        (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) := by
  intro S
  obtain ⟨p, hN, hlim, hg, hadj⟩ := exists_attaining_calibrated
    hBF hBm hBc hnull hF hx₀ hc hb hsep initial
  refine ⟨p, ?_, hN, hlim, hadj⟩
  rw [value_eq_gain hBF hBm hBc hnull hF hx₀ hc hb hsep hnonneg hlevel hm initial]
  exact hg

/-- The actual equality on an a.e.-continuous Brownian basis, using the
existing same-filtration driver repair. -/
theorem value_eq_gain_ae_driver
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (hF : 1 < F) (hx₀ : 0 < x₀) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hm : WideAdjacentHuber.Margin F eta cost level g u w) (initial : Fin (N + 1)) :
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x₀ hF hx₀)
      level (fun _ => 0) eta cost hc.le 𝓕 initial = (AdjacentBias.gain eta level g : EReal) :=
  value_eq_gain (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    hF hx₀ hc hb hsep hnonneg hlevel hm initial


/-- Weak-separation attainment on the original a.e.-continuous driver basis. -/
theorem exists_optimal_adjacent_ae_driver
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (hF : 1 < F) (hx₀ : 0 < x₀) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hm : WideAdjacentHuber.Margin F eta cost level g u w) (initial : Fin (N + 1)) :
    let S := ActualCIRControl.solution hBF hcont hnull F x₀ hF hx₀
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
        CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level (fun _ => 0)
        eta cost hc.le p t.toNNReal / (t : EReal)) atTop
        (𝓝 (AdjacentBias.gain eta level g : EReal)) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
        (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
        (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) :=
  exists_optimal_adjacent (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    hF hx₀ hc hb hsep hnonneg hlevel hm initial

end ItoPort.WeakAdjacentControl
