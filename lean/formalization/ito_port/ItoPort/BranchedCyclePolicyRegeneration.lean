import ItoPort.BranchedCyclePolicyReward
import ItoPort.RelaxedPolicyShift
import ItoPort.CIRBranchedRegeneration
import ItoPort.CIRBranchedMarkShift
import ItoPort.FourThresholdOccupationRenewal

/-! Repeated endpoint-branched returns are interventions of one original nonmirror
policy. The actual endpoint branch determines two or three interventions; each
completed return is identified with the same original policy history. -/
noncomputable section
namespace ItoPort.BranchedCyclePolicyRegeneration
open MeasureTheory Set
open RelaxedFourThresholdCyclePath ThresholdCycleShift CIRBranchedCycleTimes
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal Classical
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- Number of actual interventions in the next raw nonmirror cycle. -/
def step (X : ℝ≥0 → Ω → ℝ) (gamma a z beta : ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  if ω ∈ lowerEventFrom X gamma beta (CIRBranchedRegeneration.times X gamma z beta z a n)
    then 2 else 3

/-- Cumulative intervention index of each complete raw return. -/
def index (X : ℝ≥0 → Ω → ℝ) (gamma a z beta : ℝ) : ℕ → Ω → ℕ
  | 0 => fun _ => 0
  | n+1 => fun ω => index X gamma a z beta n ω + step X gamma a z beta n ω

@[simp] theorem index_zero (gamma a z beta : ℝ) (ω : Ω) : index X gamma a z beta 0 ω = 0 := rfl
@[simp] theorem index_succ (gamma a z beta : ℝ) (n : ℕ) (ω : Ω) :
    index X gamma a z beta (n+1) ω = index X gamma a z beta n ω + step X gamma a z beta n ω := rfl

theorem step_bounds (gamma a z beta : ℝ) (n : ℕ) (ω : Ω) :
    2 ≤ step X gamma a z beta n ω ∧ step X gamma a z beta n ω ≤ 3 := by
  unfold step
  split_ifs <;> omega

theorem index_bounds (gamma a z beta : ℝ) (n : ℕ) (ω : Ω) :
    2*n ≤ index X gamma a z beta n ω ∧ index X gamma a z beta n ω ≤ 3*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [index_succ]; have := step_bounds (X:=X) gamma a z beta n ω; omega

/-- Restart the same nonmirror history from an actual middle-label intervention. -/
theorem history_shift (gamma a z beta : ℝ)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0) (k : ℕ)
    {ω : Ω} (hk : FourThresholdPolicy.times X gamma a z beta (fun _ => 1) k ω = (s ω : WithTop ℝ≥0))
    (hl : FourThresholdPolicy.labels X gamma a z beta (fun _ => 1) k ω = 1) (n : ℕ) :
    FourThresholdPolicy.times X gamma a z beta (fun _ => 1) (k+n) ω = (s ω : WithTop ℝ≥0) +
      FourThresholdPolicy.times (shift X s) gamma a z beta (fun _ => 1) n ω ∧
    (FourThresholdPolicy.times (shift X s) gamma a z beta (fun _ => 1) n ω ≠ ⊤ →
      FourThresholdPolicy.labels X gamma a z beta (fun _ => 1) (k+n) ω = FourThresholdPolicy.labels (shift X s) gamma a z beta (fun _ => 1) n ω) := by
  have hh := FourThresholdHistoryShift.history_shift gamma a z beta (fun _ => 1) hX s k hk n
  have he := FourThresholdOccupationRenewal.history_path_congr gamma a z beta
    (X := shift X s) (Y := shift X s)
    (L₀ := FourThresholdPolicy.labels X gamma a z beta (fun _ => 1) k)
    (K₀ := fun _ => 1) (ω := ω) (v := ω) (fun _ => rfl) hl n
  dsimp only at hh
  refine ⟨hh.1.trans (congrArg (fun t => (s ω : WithTop ℝ≥0)+t) he.1), ?_⟩
  intro hn
  exact (hh.2 (he.1 ▸ hn)).trans he.2

/-- The branch event is preserved on a finite complete translated cycle. -/
theorem branch_shift (gamma a z beta : ℝ)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hτ : τ ω = (s ω : WithTop ℝ≥0))
    (hR : returnFrom X gamma z beta z a τ ω ≠ ⊤) :
    ω ∈ lowerEventFrom X gamma beta τ ↔ ω ∈ lowerEvent (shift X s) gamma beta := by
  have hw : waypointFrom X gamma beta z a τ ω ≠ ⊤ :=
    ne_top_of_le_ne_top hR (ThresholdHittingPolicy.start_le_hitAfterStopping {z} _ ω)
  have hew : exitFrom X gamma beta τ ω ≤ waypointFrom X gamma beta z a τ ω := by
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
two/three branch count, with middle label at the endpoint. -/
theorem next_entry (gamma a z beta : ℝ) (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} {k : ℕ} {ω : Ω} {R : ℝ≥0}
    (hτ : τ ω = (s ω : WithTop ℝ≥0))
    (hk : FourThresholdPolicy.times X gamma a z beta (fun _ => 1) k ω = (s ω : WithTop ℝ≥0))
    (hl : FourThresholdPolicy.labels X gamma a z beta (fun _ => 1) k ω = 1)
    (hR : returnFrom X gamma z beta z a τ ω = (R : WithTop ℝ≥0)) :
    let j := if ω ∈ lowerEventFrom X gamma beta τ then 2 else 3
    FourThresholdPolicy.times X gamma a z beta (fun _ => 1) (k+j) ω = (R : WithTop ℝ≥0) ∧
      FourThresholdPolicy.labels X gamma a z beta (fun _ => 1) (k+j) ω = 1 ∧
      SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta (fun _ => 1)) R ω = k+j := by
  let Y := shift X s
  have hr := CIRBranchedCycleShift.returnFrom_shift hX s gamma z beta z a hτ
  have hf : returnTime Y gamma z beta z a ω ≠ ⊤ := by
    intro ht
    rw [hR, ht, add_top] at hr
    exact WithTop.coe_ne_top hr
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
  have hsum : s ω + u = R := by
    apply WithTop.coe_injective
    rw [WithTop.coe_add,hu,←hr,hR]
  have ha := branch_shift gamma a z beta hX s hτ (hR ▸ WithTop.coe_ne_top)
  have hc := BranchedCyclePolicyPath.return_count gamma a z beta hgz haz hzb
    (shift_continuous hX s) hu.symm
  let j : ℕ := if ω ∈ lowerEventFrom X gamma beta τ then 2 else 3
  have hj : j = BranchedCyclePolicyPath.cycleIndex Y gamma beta ω := by
    simp only [j,BranchedCyclePolicyPath.cycleIndex,ha,Y]
  have hh := history_shift gamma a z beta hX s k hk hl j
  have ht : FourThresholdPolicy.times X gamma a z beta (fun _ => 1) (k+j) ω = (R : WithTop ℝ≥0) := by
    rw [hj,hc.1,←WithTop.coe_add,hsum] at hh
    simpa only [hj] using hh.1
  have hlabel : FourThresholdPolicy.labels X gamma a z beta (fun _ => 1) (k+j) ω = 1 := by
    apply (hh.2 ?_).trans
    · simpa only [hj] using hc.2.1
    · rw [hj,hc.1]
      exact WithTop.coe_ne_top
  have hp : 0 < k+j := by dsimp [j]; split_ifs <;> omega
  obtain ⟨l,heq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨ht,hlabel,?_⟩
  rw [heq] at ht ⊢
  exact RelaxedFourThresholdCyclePath.count_at_intervention gamma a z beta
    (fun _ => 1) hgz haz hzb hX ht

/-- Every finite raw cycle endpoint belongs to this same original nonmirror
policy, with the cumulative branch index and genuine post-switch middle label. -/
theorem all_cycle_entries (gamma a z beta : ℝ) (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω}
    (hfinite : ∀ n, CIRBranchedRegeneration.times X gamma z beta z a n ω ≠ ⊤) :
    ∀ n, FourThresholdPolicy.times X gamma a z beta (fun _ => 1) (index X gamma a z beta n ω) ω =
      CIRBranchedRegeneration.times X gamma z beta z a n ω ∧
      FourThresholdPolicy.labels X gamma a z beta (fun _ => 1) (index X gamma a z beta n ω) ω = 1 := by
  intro n
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let s : Ω → ℝ≥0 := fun v => (CIRBranchedRegeneration.times X gamma z beta z a n v).untopD 0
    have hs : CIRBranchedRegeneration.times X gamma z beta z a n ω = (s ω : WithTop ℝ≥0) := by
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (hfinite n)
      simp only [s,←ht,WithTop.untopD_coe]
    obtain ⟨R,hR⟩ := WithTop.ne_top_iff_exists.mp (hfinite (n+1))
    have hn := next_entry gamma a z beta hgz haz hzb hX s hs (ih.1.trans hs) ih.2 hR.symm
    exact ⟨hn.1.trans hR,hn.2.1⟩

/-- No intervention is charged at the actual middle start. -/
theorem count_zero (gamma a z beta : ℝ) (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = z) :
    SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta (fun _ => 1)) 0 ω = 0 := by
  have hn : ¬1 ≤ SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta (fun _ => 1)) 0 ω := by
    intro hn
    have ht := (RelaxedFourThresholdCyclePath.time_le_iff_le_count gamma a z beta
      (fun _ => 1) hgz haz hzb hX 0 ω 1).mpr hn
    change FourThresholdPolicy.times X gamma a z beta (fun _ => 1) 1 ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) at ht
    rw [RelaxedFourThresholdCyclePath.first_time] at ht
    have he : CIRBranchedCycleTimes.exitTime X gamma beta ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := le_bot_iff.mp ht
    have hm := ThresholdHittingPolicy.finite_hitAfterStopping_mem
      (A:={gamma,beta}) (isClosed_singleton.union isClosed_singleton) hX
      (S:=fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) (t:=0) (ω:=ω) he
    simp only [hinit,mem_insert_iff,mem_singleton_iff] at hm
    exact hm.elim (fun h => hgz.ne h.symm) (fun h => hzb.ne h)
  omega

/-- Genuine cumulative counts at every raw endpoint, including time zero. -/
theorem all_cycle_counts (gamma a z beta : ℝ) (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = z)
    (hfinite : ∀ n, CIRBranchedRegeneration.times X gamma z beta z a n ω ≠ ⊤) (n : ℕ) :
    SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta (fun _ => 1))
      ((CIRBranchedRegeneration.times X gamma z beta z a n ω).untopD 0) ω =
      index X gamma a z beta n ω := by
  cases n with
  | zero => exact count_zero gamma a z beta hgz haz hzb hX hinit
  | succ n =>
    have he := (all_cycle_entries gamma a z beta hgz haz hzb hX hfinite (n+1)).1
    have hp : 0 < index X gamma a z beta (n+1) ω := by
      have := (index_bounds (X:=X) gamma a z beta (n+1) ω).1
      omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (hfinite (n+1))
    rw [←ht,WithTop.untopD_coe,hk]
    exact RelaxedFourThresholdCyclePath.count_at_intervention gamma a z beta
      (fun _ => 1) hgz haz hzb hX (by simpa only [hk,←ht] using he)


/-- The five literal holding rates of a nonmirror branch cycle. -/
def sources (f : Fin 3 → ℝ → ℝ) : CIRBranchedCycleMarkedMoments.Sources :=
  ![f 1, f 2, f 0, f 2, f 2]

theorem sources_continuous (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∀ i, Continuous (sources f i) := by
  intro i
  fin_cases i <;> exact hf _

/-- A raw branch reward at any actual middle intervention equals the literal
holding reward increment of the same original policy. -/
theorem fromReward_eq (gamma a z beta : ℝ)
    (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω))
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (s : Ω → ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} {k : ℕ} {ω : Ω} {R : ℝ≥0}
    (hτ : τ ω = (s ω : WithTop ℝ≥0))
    (hk : FourThresholdPolicy.times X gamma a z beta (fun _ => 1) k ω = (s ω : WithTop ℝ≥0))
    (hl : FourThresholdPolicy.labels X gamma a z beta (fun _ => 1) k ω = 1)
    (hR : returnFrom X gamma z beta z a τ ω = (R : WithTop ℝ≥0)) :
    CIRBranchedCycleMarkedMoments.fromReward X gamma z beta z a (sources f) τ ω =
      FourThresholdRewardPath.primitive X gamma a z beta (fun _ => 1) f R ω -
        FourThresholdRewardPath.primitive X gamma a z beta (fun _ => 1) f (s ω) ω := by
  let Y := shift X s
  have hr := CIRBranchedCycleShift.returnFrom_shift hX s gamma z beta z a hτ
  have hfin : returnTime Y gamma z beta z a ω ≠ ⊤ := by
    intro ht
    rw [hR, ht, add_top] at hr
    exact WithTop.coe_ne_top hr
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hsum : s ω + u = R := by
    apply WithTop.coe_injective
    rw [WithTop.coe_add, hu, ←hr, hR]
  have hY := shift_continuous hX s
  have hselected := BranchedCyclePolicyReward.selected_eq_reward gamma a z beta
    hgz haz hzb hY f hu.symm (fun i =>
      ((hf i).comp (hY ω)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [BranchedCyclePolicyReward.atStop_of_coe _ hu.symm] at hselected
  have hreward : CIRBranchedCycleMarkedMoments.fromReward X gamma z beta z a (sources f) τ ω =
      FourThresholdRewardPath.primitive Y gamma a z beta (fun _ => 1) f u ω := by
    calc
      _ = CIRBranchedCycleMarkedMoments.fromReward Y gamma z beta z a (sources f)
          (fun _ => (0 : ℝ≥0)) ω :=
        CIRBranchedMarkShift.fromReward_shift hX s gamma z beta z a (sources f)
          (sources_continuous f hf) hτ (hR ▸ WithTop.coe_ne_top)
      _ = CIRBranchedCycleRewards.reward Y gamma z beta z a
          (f 1) (f 2) (f 0) (f 2) (f 2) ω :=
        congrFun (CIRBranchedCycleMarkedMoments.fromReward_zero Y gamma z beta z a (sources f)) ω
      _ = ∫ t, f (FourThresholdPolicy.process Y gamma a z beta (fun _ => 1) t ω) (Y t ω)
          ∂timeMeasure_T u := hselected.symm
      _ = _ := (FourThresholdRewardPath.primitive_eq_timeIntegral gamma a z beta
        (fun _ => 1) f u ω).symm
  have hshift := RelaxedPolicyShift.primitive_shift gamma a z beta (fun _ => 1) f
    hgz haz hzb hX hf s k hk u
  have hcongr := FourThresholdRewardPath.primitive_path_congr gamma a z beta
    (FourThresholdPolicy.labels X gamma a z beta (fun _ => 1) k) f
    (X := Y) (Y := Y) (K₀ := fun _ => 1) (ω := ω) (v := ω) (fun _ => rfl) hl u
  rw [hcongr, hsum] at hshift
  rw [hreward]
  linarith

/-- The indexed branch count is the genuine increase of cumulative charges. -/
theorem branchCount_eq (gamma a z beta : ℝ) (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω)) {ω : Ω} (hinit : X 0 ω = z)
    (hfinite : ∀ n, CIRBranchedRegeneration.times X gamma z beta z a n ω ≠ ⊤) (n : ℕ) :
    CIRBranchedCycleMarkedMoments.branchCount
      (lowerEventFrom X gamma beta (CIRBranchedRegeneration.times X gamma z beta z a n)) 2 3 ω =
      (SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta (fun _ => 1))
        ((CIRBranchedRegeneration.times X gamma z beta z a (n+1) ω).untopD 0) ω : ℝ) -
      (SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta (fun _ => 1))
        ((CIRBranchedRegeneration.times X gamma z beta z a n ω).untopD 0) ω : ℝ) := by
  rw [all_cycle_counts gamma a z beta hgz haz hzb hX hinit hfinite (n+1),
    all_cycle_counts gamma a z beta hgz haz hzb hX hinit hfinite n, index_succ, Nat.cast_add]
  by_cases he : ω ∈ lowerEventFrom X gamma beta (CIRBranchedRegeneration.times X gamma z beta z a n)
  · simp [CIRBranchedCycleMarkedMoments.branchCount, step, he]
  · simp [CIRBranchedCycleMarkedMoments.branchCount, step, he]

/-- Every raw charged mark is exactly a consecutive difference of the same
original policy's elapsed time, net holding reward, and absolute variation.
No positivity of gamma is used here; finite completion is supplied separately
by the actual positive-entrance or entrance-boundary CIR producer. -/
theorem fromMark_eq (gamma a z beta : ℝ) (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (hX : ∀ ω, Continuous (fun t => X t ω))
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ)
    {ω : Ω} (hinit : X 0 ω = z)
    (hfinite : ∀ n, CIRBranchedRegeneration.times X gamma z beta z a n ω ≠ ⊤) (n : ℕ) :
    let R := fun n => (CIRBranchedRegeneration.times X gamma z beta z a n ω).untopD 0
    let A := fun T => FourThresholdRewardPath.primitive X gamma a z beta (fun _ => 1) f T ω
    let V := fun T => FourThresholdRewardPath.primitive X gamma a z beta (fun _ => 1)
      (fun i y => |f i y|) T ω
    let N := fun T => (SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta
      (fun _ => 1)) T ω : ℝ)
    CIRBranchedCycleMarkedMoments.fromMark X gamma z beta z a (sources f) 2 3 cost
      (CIRBranchedRegeneration.times X gamma z beta z a n) ω =
      ((R (n+1) : ℝ) - R n,
       (A (R (n+1)) - cost * N (R (n+1))) - (A (R n) - cost * N (R n)),
       (V (R (n+1)) + |cost| * N (R (n+1))) - (V (R n) + |cost| * N (R n))) := by
  let s : Ω → ℝ≥0 := fun v => (CIRBranchedRegeneration.times X gamma z beta z a n v).untopD 0
  have hs : CIRBranchedRegeneration.times X gamma z beta z a n ω = (s ω : WithTop ℝ≥0) := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hfinite n)
    simp only [s, ←ht, WithTop.untopD_coe]
  have hr : returnFrom X gamma z beta z a (CIRBranchedRegeneration.times X gamma z beta z a n) ω =
      (((CIRBranchedRegeneration.times X gamma z beta z a (n+1) ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
    change CIRBranchedRegeneration.times X gamma z beta z a (n+1) ω = _
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hfinite (n+1))
    simp only [←ht, WithTop.untopD_coe]
  have he := all_cycle_entries gamma a z beta hgz haz hzb hX hfinite n
  have hy := fromReward_eq gamma a z beta hgz haz hzb hX f hf s hs (he.1.trans hs) he.2 hr
  have hv := fromReward_eq gamma a z beta hgz haz hzb hX (fun i y => |f i y|)
    (fun i => (hf i).abs) s hs (he.1.trans hs) he.2 hr
  have ha : sources (fun i y => |f i y|) = fun i y => |sources f i y| := by
    funext i y
    fin_cases i <;> rfl
  rw [ha] at hv
  have hn := branchCount_eq gamma a z beta hgz haz hzb hX hinit hfinite n
  dsimp only
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change CIRBranchedCycleMarkedMoments.fromReward X gamma z beta z a (sources f)
        (CIRBranchedRegeneration.times X gamma z beta z a n) ω - cost * _ = _
      rw [hy, hn]
      dsimp only [s]
      ring
    · change CIRBranchedCycleMarkedMoments.fromReward X gamma z beta z a (fun i y => |sources f i y|)
        (CIRBranchedRegeneration.times X gamma z beta z a n) ω + |cost| * _ = _
      rw [hv, hn]
      dsimp only [s]
      ring

end ItoPort.BranchedCyclePolicyRegeneration
