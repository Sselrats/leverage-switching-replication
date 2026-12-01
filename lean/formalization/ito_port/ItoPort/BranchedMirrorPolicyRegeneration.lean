import ItoPort.BranchedMirrorPolicyReward
import ItoPort.CIRBranchedRegeneration
import ItoPort.FourThresholdOccupationRenewal

/-! Repeated endpoint-branched returns are interventions of one original mirror
policy. The reflected path is used only to transfer the deterministic policy
history; all rewards and states are evaluated on the original path. -/
noncomputable section
namespace ItoPort.BranchedMirrorPolicyRegeneration
open MeasureTheory Set
open RelaxedFourThresholdCyclePath ThresholdCycleShift CIRBranchedCycleTimes
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal Classical
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- Number of actual interventions in the next raw mirror cycle. -/
def step (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  if ω ∈ lowerEventFrom X gamma beta (CIRBranchedRegeneration.times X gamma z beta b z n)
    then 3 else 2

/-- Cumulative intervention index of each complete raw return. -/
def index (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ) : ℕ → Ω → ℕ
  | 0 => fun _ => 0
  | n+1 => fun ω => index X gamma z b beta n ω + step X gamma z b beta n ω

@[simp] theorem index_zero (gamma z b beta : ℝ) (ω : Ω) : index X gamma z b beta 0 ω = 0 := rfl
@[simp] theorem index_succ (gamma z b beta : ℝ) (n : ℕ) (ω : Ω) :
    index X gamma z b beta (n+1) ω = index X gamma z b beta n ω + step X gamma z b beta n ω := rfl

theorem step_bounds (gamma z b beta : ℝ) (n : ℕ) (ω : Ω) :
    2 ≤ step X gamma z b beta n ω ∧ step X gamma z b beta n ω ≤ 3 := by
  unfold step
  split_ifs <;> omega

theorem index_bounds (gamma z b beta : ℝ) (n : ℕ) (ω : Ω) :
    2*n ≤ index X gamma z b beta n ω ∧ index X gamma z b beta n ω ≤ 3*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [index_succ]; have := step_bounds (X:=X) gamma z b beta n ω; omega

/-- Restart the same mirror history from an actual middle-label intervention. -/
theorem history_shift (gamma z b beta : ℝ)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0) (k : ℕ)
    {ω : Ω} (hk : mirrorTimes X gamma z b beta k ω = (s ω : WithTop ℝ≥0))
    (hl : mirrorLabels X gamma z b beta k ω = 1) (n : ℕ) :
    mirrorTimes X gamma z b beta (k+n) ω = (s ω : WithTop ℝ≥0) +
      mirrorTimes (shift X s) gamma z b beta n ω ∧
    (mirrorTimes (shift X s) gamma z b beta n ω ≠ ⊤ →
      mirrorLabels X gamma z b beta (k+n) ω = mirrorLabels (shift X s) gamma z b beta n ω) := by
  let Y := fun t ω => -X t ω
  have hl' : FourThresholdPolicy.labels Y (-beta) (-b) (-z) (-gamma) (fun _ => 1) k ω = 1 := by
    apply RelaxedFourThresholdPolicy.swapMode_injective
    exact hl.trans RelaxedFourThresholdPolicy.swapMode_one.symm
  have hh := FourThresholdHistoryShift.history_shift (-beta) (-b) (-z) (-gamma) (fun _ => 1)
    (X:=Y) (fun ω => (hX ω).neg) s k hk n
  have he := FourThresholdOccupationRenewal.history_path_congr (-beta) (-b) (-z) (-gamma)
    (X:=shift Y s) (Y:=fun t ω => -(shift X s t ω))
    (L₀:=FourThresholdPolicy.labels Y (-beta) (-b) (-z) (-gamma) (fun _ => 1) k)
    (K₀:=fun _ => 1) (ω:=ω) (v:=ω) (fun _ => rfl) hl' n
  dsimp only at hh
  refine ⟨hh.1.trans (congrArg (fun t => (s ω : WithTop ℝ≥0)+t) he.1), ?_⟩
  intro hn
  exact congrArg RelaxedFourThresholdPolicy.swapMode ((hh.2 (he.1 ▸ hn)).trans he.2)

/-- The branch event is preserved on a finite complete translated cycle. -/
theorem branch_shift (gamma z b beta : ℝ)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hτ : τ ω = (s ω : WithTop ℝ≥0))
    (hR : returnFrom X gamma z beta b z τ ω ≠ ⊤) :
    ω ∈ lowerEventFrom X gamma beta τ ↔ ω ∈ lowerEvent (shift X s) gamma beta := by
  have hw : waypointFrom X gamma beta b z τ ω ≠ ⊤ :=
    ne_top_of_le_ne_top hR (ThresholdHittingPolicy.start_le_hitAfterStopping {z} _ ω)
  have hew : exitFrom X gamma beta τ ω ≤ waypointFrom X gamma beta b z τ ω := by
    by_cases ha : ω ∈ lowerEventFrom X gamma beta τ
    · rw [waypointFrom, piecewise_eq_of_mem _ _ _ ha]
      exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _
    · rw [waypointFrom, piecewise_eq_of_notMem _ _ _ ha]
      exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _
  have hefin := ne_top_of_le_ne_top hw hew
  have he := CIRBranchedCycleShift.exitFrom_shift hX s gamma beta hτ
  have hyfin : CIRBranchedCycleTimes.exitTime (shift X s) gamma beta ω ≠ ⊤ := by
    intro ht
    exact hefin (by rw [he, ht, add_top])
  change stoppedValue X (exitFrom X gamma beta τ) ω = gamma ↔
    stoppedValue (shift X s) (CIRBranchedCycleTimes.exitTime (shift X s) gamma beta) ω = gamma
  rw [CIRBranchedCycleShift.stoppedValue_shift (X:=X) s he hyfin]

/-- The next raw return advances the one original history by the actual
three/two branch count, with middle label at the endpoint. -/
theorem next_entry (gamma z b beta : ℝ) (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} {k : ℕ} {ω : Ω} {R : ℝ≥0}
    (hτ : τ ω = (s ω : WithTop ℝ≥0))
    (hk : mirrorTimes X gamma z b beta k ω = (s ω : WithTop ℝ≥0))
    (hl : mirrorLabels X gamma z b beta k ω = 1)
    (hR : returnFrom X gamma z beta b z τ ω = (R : WithTop ℝ≥0)) :
    let j := if ω ∈ lowerEventFrom X gamma beta τ then 3 else 2
    mirrorTimes X gamma z b beta (k+j) ω = (R : WithTop ℝ≥0) ∧
      mirrorLabels X gamma z b beta (k+j) ω = 1 ∧
      SwitchingCount.count (mirrorTimes X gamma z b beta) R ω = k+j := by
  let Y := shift X s
  have hr := CIRBranchedCycleShift.returnFrom_shift hX s gamma z beta b z hτ
  have hf : returnTime Y gamma z beta b z ω ≠ ⊤ := by
    intro ht
    rw [hR, ht, add_top] at hr
    exact WithTop.coe_ne_top hr
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
  have hsum : s ω + u = R := by
    apply WithTop.coe_injective
    rw [WithTop.coe_add,hu,←hr,hR]
  have ha := branch_shift gamma z b beta hX s hτ (hR ▸ WithTop.coe_ne_top)
  have hc := BranchedMirrorPolicyPath.return_count gamma z b beta hgz hzb hzbeta
    (shift_continuous hX s) hu.symm
  let j : ℕ := if ω ∈ lowerEventFrom X gamma beta τ then 3 else 2
  have hj : j = BranchedMirrorPolicyPath.cycleIndex Y gamma beta ω := by
    simp only [j,BranchedMirrorPolicyPath.cycleIndex,ha,Y]
  have hh := history_shift gamma z b beta hX s k hk hl j
  have ht : mirrorTimes X gamma z b beta (k+j) ω = (R : WithTop ℝ≥0) := by
    rw [hj,hc.1,←WithTop.coe_add,hsum] at hh
    simpa only [hj] using hh.1
  have hlabel : mirrorLabels X gamma z b beta (k+j) ω = 1 := by
    apply (hh.2 ?_).trans
    · simpa only [hj] using hc.2.1
    · rw [hj,hc.1]
      exact WithTop.coe_ne_top
  have hp : 0 < k+j := by dsimp [j]; split_ifs <;> omega
  obtain ⟨l,heq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨ht,hlabel,?_⟩
  rw [heq] at ht ⊢
  exact RelaxedFourThresholdCyclePath.count_at_intervention (-beta) (-b) (-z) (-gamma)
    (fun _ => 1) (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz)
    (fun ω => (hX ω).neg) ht

/-- Every finite raw cycle endpoint belongs to this same original mirror
policy, with the cumulative branch index and genuine post-switch middle label. -/
theorem all_cycle_entries (gamma z b beta : ℝ) (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hfinite : ∀ n, CIRBranchedRegeneration.times X gamma z beta b z n ω ≠ ⊤) :
    ∀ n, mirrorTimes X gamma z b beta (index X gamma z b beta n ω) ω =
      CIRBranchedRegeneration.times X gamma z beta b z n ω ∧
      mirrorLabels X gamma z b beta (index X gamma z b beta n ω) ω = 1 := by
  intro n
  induction n with
  | zero => exact ⟨rfl,RelaxedFourThresholdPolicy.swapMode_one⟩
  | succ n ih =>
    let s : Ω → ℝ≥0 := fun v => (CIRBranchedRegeneration.times X gamma z beta b z n v).untopD 0
    have hs : CIRBranchedRegeneration.times X gamma z beta b z n ω = (s ω : WithTop ℝ≥0) := by
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (hfinite n)
      simp only [s,←ht,WithTop.untopD_coe]
    obtain ⟨R,hR⟩ := WithTop.ne_top_iff_exists.mp (hfinite (n+1))
    have hn := next_entry gamma z b beta hgz hzb hzbeta hX s hs (ih.1.trans hs) ih.2 hR.symm
    exact ⟨hn.1.trans hR,hn.2.1⟩

/-- No intervention is charged at the actual middle start. -/
theorem count_zero (gamma z b beta : ℝ) (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = z) :
    SwitchingCount.count (mirrorTimes X gamma z b beta) 0 ω = 0 := by
  have hn : ¬1 ≤ SwitchingCount.count (mirrorTimes X gamma z b beta) 0 ω := by
    intro hn
    have ht := (RelaxedFourThresholdCyclePath.time_le_iff_le_count (-beta) (-b) (-z) (-gamma)
      (fun _ => 1) (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz)
      (fun ω => (hX ω).neg) 0 ω 1).mpr hn
    change mirrorTimes X gamma z b beta 1 ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) at ht
    rw [mirror_first_time] at ht
    have he : CIRBranchedCycleTimes.exitTime X gamma beta ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := le_bot_iff.mp ht
    have hm := ThresholdHittingPolicy.finite_hitAfterStopping_mem
      (A:={gamma,beta}) (isClosed_singleton.union isClosed_singleton) hX
      (S:=fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) (t:=0) (ω:=ω) he
    simp only [hinit,mem_insert_iff,mem_singleton_iff] at hm
    exact hm.elim (fun h => hgz.ne h.symm) (fun h => hzbeta.ne h)
  omega

/-- Genuine cumulative counts at every raw endpoint, including time zero. -/
theorem all_cycle_counts (gamma z b beta : ℝ) (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = z)
    (hfinite : ∀ n, CIRBranchedRegeneration.times X gamma z beta b z n ω ≠ ⊤) (n : ℕ) :
    SwitchingCount.count (mirrorTimes X gamma z b beta)
      ((CIRBranchedRegeneration.times X gamma z beta b z n ω).untopD 0) ω =
      index X gamma z b beta n ω := by
  cases n with
  | zero => exact count_zero gamma z b beta hgz hzb hzbeta hX hinit
  | succ n =>
    have he := (all_cycle_entries gamma z b beta hgz hzb hzbeta hX hfinite (n+1)).1
    have hp : 0 < index X gamma z b beta (n+1) ω := by
      have := (index_bounds (X:=X) gamma z b beta (n+1) ω).1
      omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (hfinite (n+1))
    rw [←ht,WithTop.untopD_coe,hk]
    exact RelaxedFourThresholdCyclePath.count_at_intervention (X := fun t ω => -X t ω) (-beta) (-b) (-z) (-gamma)
      (fun _ => 1) (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz)
      (fun ω => (hX ω).neg) (by simpa only [mirrorTimes,hk,←ht,Nat.succ_eq_add_one] using he)

/-- On a positive path the entrance-zero mirror cycle always has two actual
interventions; no lower event is silently assigned positive probability. -/
theorem step_zero (hpos : ∀ t ω, 0 < X t ω) (z b beta : ℝ) (n : ℕ) (ω : Ω) :
    step X 0 z b beta n ω = 2 := by
  have hn : ω ∉ lowerEventFrom X 0 beta (CIRBranchedRegeneration.times X 0 z beta b z n) := by
    exact (hpos _ ω).ne'
  simp only [step,ite_eq_right hn]

theorem index_zero_boundary (hpos : ∀ t ω, 0 < X t ω) (z b beta : ℝ) (n : ℕ) (ω : Ω) :
    index X 0 z b beta n ω = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [index_succ,step_zero hpos,ih]; omega

end ItoPort.BranchedMirrorPolicyRegeneration
